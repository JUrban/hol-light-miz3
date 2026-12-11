(* ========================================================================= *)
(* Minkowski's convex body theorem.                                          *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;

(* ------------------------------------------------------------------------- *)
(* An ad hoc lemma.                                                          *)
(* ------------------------------------------------------------------------- *)

let LEMMA = Miz3_inline.prove
 (`!f:real^N->bool t s:real^N->bool.
        FINITE { u | u IN f /\ ~(t u = {})} /\
        measurable s /\ &1 < measure s /\
        (!u. u IN f ==> measurable(t u)) /\
        s SUBSET UNIONS (IMAGE t f) /\
        (!u v. u IN f /\ v IN f /\ ~(u = v) ==> DISJOINT (t u) (t v)) /\
        (!u. u IN f ==> (IMAGE (\x. x - u) (t u)) SUBSET interval[vec 0,vec 1])
        ==> ?u v. u IN f /\ v IN f /\ ~(u = v) /\
                  ~(DISJOINT (IMAGE (\x. x - u) (t u))
                             (IMAGE (\x. x - v) (t v)))`,
  ("@binding:100/minkowski.ml:11:4:LEMMA:0", {miz|!(f:real^N->bool) t s. (FINITE {u | u IN f /\ ~(t u = {})} /\
measurable s /\
&1 < measure s /\
(forall u. u IN f ==> measurable (t u)) /\
s SUBSET UNIONS (IMAGE t f) /\
(forall u v. u IN f /\ v IN f /\ ~(u = v) ==> DISJOINT (t u) (t v)) /\
(forall u.
     u IN f ==> IMAGE (\x. x - u) (t u) SUBSET interval [vec 0,vec 1])
==> (exists u v.
         u IN f /\
         v IN f /\
         ~(u = v) /\
         ~DISJOINT (IMAGE (\x. x - u) (t u)) (IMAGE (\x. x - v) (t v))))
proof
  let f be real^N->bool;
  let t be real^N->real^N->bool;
  let s be real^N->bool;
  assume FINITE {u | u IN f /\ ~(t u = {})} /\
  measurable s /\
  &1 < measure s /\
  (forall u. u IN f ==> measurable (t u)) /\
  s SUBSET UNIONS (IMAGE t f) /\
  (forall u v. u IN f /\ v IN f /\ ~(u = v) ==> DISJOINT (t u) (t v)) /\
  (forall u.
       u IN f ==> IMAGE (\x. x - u) (t u) SUBSET interval [vec 0,vec 1]) [hyp];
  FINITE {u | u IN f /\ ~(t u = {})} [part] by MESON_TAC, hyp;
  measurable s [part2] by MESON_TAC, hyp;
  &1 < measure s [part3] by MESON_TAC, hyp;
  forall u. u IN f ==> measurable (t u) [part4] by MESON_TAC, hyp;
  s SUBSET UNIONS (IMAGE t f) [part5] by MESON_TAC, hyp;
  forall u v. u IN f /\ v IN f /\ ~(u = v) ==> DISJOINT (t u) (t v) [part6] by MESON_TAC, hyp;
  (forall u.
      u IN f ==> IMAGE (\x. x - u) (t u) SUBSET interval [vec 0,vec 1]) [part7] by MESON_TAC, hyp;
  now [sufficient4]
    assume forall u v.
        u IN f /\ v IN f /\ ~(u = v)
        ==> DISJOINT (IMAGE (\x. x - u) (t u)) (IMAGE (\x. x - v) (t v)) [hyp2];
    thus false
    proof
      (forall x. x IN f ==> measurable (IMAGE (\x'. x' - x) (t x))) /\
      ~(UNIONS (IMAGE (\u. IMAGE (\x. x - u) (t u)) f) has_measure
        sum f (\x. measure (IMAGE (\x'. x' - x) (t x)))) [sufficient6]
      proof
        thus forall x. x IN f ==> measurable (IMAGE (\x'. x' - x) (t x)) by (REWRITE_TAC [VECTOR_ARITH `x - u:real^N = --u + x`] THEN ASM_REWRITE_TAC [MEASURABLE_TRANSLATION_EQ]), part, part2, part3, part4, part5, part6, part7, hyp2;
        thus ~(UNIONS (IMAGE (\u. IMAGE (\x. x - u) (t u)) f) has_measure
          sum f (\x. measure (IMAGE (\x'. x' - x) (t x))))
        proof
          exists y.
              measure s <= y /\
              y <= sum f (\x. measure (IMAGE (\x'. x' - x) (t x))) [sufficient13]
          proof
            take measure (UNIONS (IMAGE t f));
            thus measure s <= measure (UNIONS (IMAGE t f))
            proof
              UNIONS (IMAGE t f) = UNIONS (IMAGE t {u | u IN f /\ ~(t u = {})}) [first]
              proof
                forall x.
                    x IN UNIONS (IMAGE t f) <=>
                    x IN UNIONS (IMAGE t {u | u IN f /\ ~(t u = {})}) [sufficient19] by (REWRITE_TAC [IN_UNIONS; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC [NOT_IN_EMPTY]), part, part2, part4, part5, part6, part7, hyp2;
              qed by GEN_REWRITE_TAC I [EXTENSION], part, part2, part4, part5, part6, part7, hyp2, sufficient19;
              measurable (UNIONS (IMAGE t {u | u IN f /\ ~(t u = {})})) [second]
              proof
                FINITE (IMAGE t {u | u IN f /\ ~(t u = {})}) /\
                (forall s. s IN IMAGE t {u | u IN f /\ ~(t u = {})} ==> measurable s) [sufficient20] by (ASM_REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC [FINITE_IMAGE; IN_ELIM_THM]), part, part2, part4, part5, part6, part7, hyp2;
              qed by MATCH_MP_TAC MEASURABLE_UNIONS, sufficient20;
              measurable (UNIONS (IMAGE t f)) [sufficient18] by SUBGOAL_THEN
                `UNIONS (IMAGE (t:real^N->real^N->bool) f) =
                    UNIONS (IMAGE t {u | u IN f /\ ~(t u = {})})`
                SUBST1_TAC, part, part2, part4, part5, part6, part7, hyp2, first, second;
              measurable s /\
              measurable (UNIONS (IMAGE t f)) /\
              s SUBSET UNIONS (IMAGE t f) [sufficient17] by ASM_REWRITE_TAC [], part, part2, part4, part5, part6, part7, hyp2, sufficient18;
            qed by MATCH_MP_TAC MEASURE_SUBSET, sufficient17;
            thus measure (UNIONS (IMAGE t f)) <=
            sum f (\x. measure (IMAGE (\x'. x' - x) (t x)))
            proof
              sum f (\x. measure (t x)) <=
              sum f (\x. measure (IMAGE (\x'. x' - x) (t x))) [sufficient16] by (REWRITE_TAC [VECTOR_ARITH `x - u:real^N = --u + x`] THEN ASM_SIMP_TAC [MEASURE_TRANSLATION; REAL_LE_REFL]), part, part2, part4, part5, part6, part7, hyp2;
              UNIONS (IMAGE t f) has_measure sum f (\x. measure (t x))
              ==> measure (UNIONS (IMAGE t f)) <=
                  sum f (\x. measure (IMAGE (\x'. x' - x) (t x))) [sufficient15] by DISCH_THEN ((o) SUBST1_TAC (MATCH_MP MEASURE_UNIQUE)), part, part2, part4, part5, part6, part7, hyp2, sufficient16;
              (FINITE {x | x IN f /\ ~(t x = {})} /\
               (forall x. x IN f ==> measurable (t x)) /\
               (forall x y. x IN f /\ y IN f /\ ~(x = y) ==> DISJOINT (t x) (t y))
               ==> UNIONS (IMAGE t f) has_measure sum f (\x. measure (t x)))
              ==> measure (UNIONS (IMAGE t f)) <=
                  sum f (\x. measure (IMAGE (\x'. x' - x) (t x))) [sufficient14] by ASM_REWRITE_TAC [IMAGE_EQ_EMPTY; NOT_IMP], part, part2, part4, part5, part6, part7, hyp2, sufficient15;
            qed by MP_TAC
              (ISPECL [`t:real^N->real^N->bool`; `f:real^N->bool`]
                 HAS_MEASURE_DISJOINT_UNIONS_IMAGE_STRONG), part, part2, part4, part5, part6, part7, hyp2, sufficient14;
          end;
          measure s <= sum f (\x. measure (IMAGE (\x'. x' - x) (t x))) [sufficient12] by MATCH_MP_TAC REAL_LE_TRANS, sufficient13;
          &1 < sum f (\x. measure (IMAGE (\x'. x' - x) (t x))) [sufficient11] by FIRST_X_ASSUM
            ((o) MATCH_MP_TAC
               (MATCH_MP (REAL_ARITH `&1 < a ==> a <= b ==> &1 < b`))), part, part2, part3, part4, part5, part6, part7, hyp2, sufficient12;
          (UNIONS (IMAGE (\u. IMAGE (\x. x - u) (t u)) f) SUBSET
           interval [vec 0,vec 1]
           ==> sum f (\x. measure (IMAGE (\x'. x' - x) (t x))) <= &1)
          ==> false [sufficient10] by ASM_REWRITE_TAC [UNIONS_SUBSET; FORALL_IN_IMAGE; REAL_NOT_LE], part, part2, part3, part4, part5, part6, part7, hyp2, sufficient11;
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((has_measure) :(real^N->bool)->real->bool)
                ((UNIONS :((real^N->bool)->bool)->real^N->bool)
                 (((IMAGE :(real^N->real^N->bool)->(real^N->bool)->(real^N->bool)->bool)
                   (\(u :real^N).
                    (((IMAGE :(real^N->real^N)->(real^N->bool)->real^N->bool)
                      (\(x :real^N).
                       (((vector_sub :real^N->real^N->real^N) (x :real^N))
                        (u :real^N)))) ((t :real^N->real^N->bool) (u :real^N)))))
                  (f :real^N->bool))))
               (((sum :(real^N->bool)->(real^N->real)->real) (f :real^N->bool))
                (\(x :real^N).
                 ((measure :(real^N->bool)->real)
                  (((IMAGE :(real^N->real^N)->(real^N->bool)->real^N->bool)
                    (\(x' :real^N).
                     (((vector_sub :real^N->real^N->real^N) (x' :real^N))
                      (x :real^N)))) ((t :real^N->real^N->bool) (x :real^N))))))))
             ((((has_measure) :(real^N->bool)->real->bool)
               ((closed_interval :(real^N#real^N)list->real^N->bool)
                (((CONS :real^N#real^N->(real^N#real^N)list->(real^N#real^N)list)
                  ((((,) :real^N->real^N->real^N#real^N)
                    ((vec :num->real^N) ((NUMERAL :num->num) (_0 :num))))
                   ((vec :num->real^N)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (NIL :(real^N#real^N)list))))
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) (F :bool)) [sufficient9] by DISCH_THEN
            ((o) MP_TAC
               (MATCH_MP
                  (ONCE_REWRITE_RULE
                     [TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`]
                     HAS_MEASURE_SUBSET))), part, part2, part3, part4, part5, part6, part7, hyp2, sufficient10;
          ((((==>) :bool->bool->bool)
            ((((has_measure) :(real^N->bool)->real->bool)
              ((closed_interval :(real^N#real^N)list->real^N->bool)
               (((CONS :real^N#real^N->(real^N#real^N)list->(real^N#real^N)list)
                 ((((,) :real^N->real^N->real^N#real^N)
                   ((vec :num->real^N) ((NUMERAL :num->num) (_0 :num))))
                  ((vec :num->real^N)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (NIL :(real^N#real^N)list))))
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           (((~) :bool->bool)
            ((((has_measure) :(real^N->bool)->real->bool)
              ((UNIONS :((real^N->bool)->bool)->real^N->bool)
               (((IMAGE :(real^N->real^N->bool)->(real^N->bool)->(real^N->bool)->bool)
                 (\(u :real^N).
                  (((IMAGE :(real^N->real^N)->(real^N->bool)->real^N->bool)
                    (\(x :real^N).
                     (((vector_sub :real^N->real^N->real^N) (x :real^N))
                      (u :real^N)))) ((t :real^N->real^N->bool) (u :real^N)))))
                (f :real^N->bool))))
             (((sum :(real^N->bool)->(real^N->real)->real) (f :real^N->bool))
              (\(x :real^N).
               ((measure :(real^N->bool)->real)
                (((IMAGE :(real^N->real^N)->(real^N->bool)->real^N->bool)
                  (\(x' :real^N).
                   (((vector_sub :real^N->real^N->real^N) (x' :real^N))
                    (x :real^N)))) ((t :real^N->real^N->bool) (x :real^N))))))))) [sufficient8] by MATCH_MP_TAC (TAUT `(b /\ a ==> F) ==> a ==> ~b`), sufficient9;
          ((((==>) :bool->bool->bool)
            ((((has_measure) :(real^N->bool)->real->bool)
              ((closed_interval :(real^N#real^N)list->real^N->bool)
               (((CONS :real^N#real^N->(real^N#real^N)list->(real^N#real^N)list)
                 ((((,) :real^N->real^N->real^N#real^N)
                   ((vec :num->real^N) ((NUMERAL :num->num) (_0 :num))))
                  ((vec :num->real^N)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (NIL :(real^N#real^N)list))))
             ((content :(real^N->bool)->real)
              ((closed_interval :(real^N#real^N)list->real^N->bool)
               (((CONS :real^N#real^N->(real^N#real^N)list->(real^N#real^N)list)
                 ((((,) :real^N->real^N->real^N#real^N)
                   ((vec :num->real^N) ((NUMERAL :num->num) (_0 :num))))
                  ((vec :num->real^N)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (NIL :(real^N#real^N)list))))))
           (((~) :bool->bool)
            ((((has_measure) :(real^N->bool)->real->bool)
              ((UNIONS :((real^N->bool)->bool)->real^N->bool)
               (((IMAGE :(real^N->real^N->bool)->(real^N->bool)->(real^N->bool)->bool)
                 (\(u :real^N).
                  (((IMAGE :(real^N->real^N)->(real^N->bool)->real^N->bool)
                    (\(x :real^N).
                     (((vector_sub :real^N->real^N->real^N) (x :real^N))
                      (u :real^N)))) ((t :real^N->real^N->bool) (u :real^N)))))
                (f :real^N->bool))))
             (((sum :(real^N->bool)->(real^N->real)->real) (f :real^N->bool))
              (\(x :real^N).
               ((measure :(real^N->bool)->real)
                (((IMAGE :(real^N->real^N)->(real^N->bool)->real^N->bool)
                  (\(x' :real^N).
                   (((vector_sub :real^N->real^N->real^N) (x' :real^N))
                    (x :real^N)))) ((t :real^N->real^N->bool) (x :real^N))))))))) [sufficient7] by REWRITE_TAC [CONTENT_UNIT], sufficient8;
        qed by MP_TAC
          (ISPECL [`vec 0:real^N`; `vec 1:real^N`]
             (CONJUNCT1 HAS_MEASURE_INTERVAL)), part, part2, part3, part4, part5, part6, part7, hyp2, sufficient7;
      end;
      (FINITE {x | x IN f /\ ~((\u. IMAGE (\x. x - u) (t u)) x = {})} /\
       (forall x. x IN f ==> measurable ((\u. IMAGE (\x. x - u) (t u)) x)) /\
       (forall x y.
            x IN f /\ y IN f /\ ~(x = y)
            ==> DISJOINT ((\u. IMAGE (\x. x - u) (t u)) x)
                ((\u. IMAGE (\x. x - u) (t u)) y))
       ==> UNIONS (IMAGE (\u. IMAGE (\x. x - u) (t u)) f) has_measure
           sum f (\x. measure ((\u. IMAGE (\x. x - u) (t u)) x)))
      ==> false [sufficient5] by ASM_REWRITE_TAC [IMAGE_EQ_EMPTY; NOT_IMP], part, part2, part3, part4, part5, part6, part7, hyp2, sufficient6;
    qed by MP_TAC
      (ISPECL
         [`\u:real^N. IMAGE (\x:real^N. x - u) (t u)`;
         `f:real^N->bool`] HAS_MEASURE_DISJOINT_UNIONS_IMAGE_STRONG), part, part2, part3, part4, part5, part6, part7, hyp2, sufficient5;
  end;
  ~(forall u v.
        u IN f /\ v IN f /\ ~(u = v)
        ==> DISJOINT (IMAGE (\x. x - u) (t u)) (IMAGE (\x. x - v) (t v))) [sufficient3] by DISCH_TAC, part, part2, part3, part4, part5, part6, part7, sufficient4;
  ~(forall u v.
        ~(u IN f /\
          v IN f /\
          ~(u = v) /\
          ~DISJOINT (IMAGE (\x. x - u) (t u)) (IMAGE (\x. x - v) (t v)))) [sufficient2] by REWRITE_TAC
    [TAUT `~(a /\ b /\ ~c /\ ~d) <=> a /\ b /\ ~c ==> d`], sufficient3;
  ~ ~(exists u v.
          u IN f /\
          v IN f /\
          ~(u = v) /\
          ~DISJOINT (IMAGE (\x. x - u) (t u)) (IMAGE (\x. x - v) (t v))) [sufficient] by PURE_REWRITE_TAC [NOT_EXISTS_THM], sufficient2;
qed by GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`], part, part2, part3, part4, part5, part6, part7, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* This is also interesting, and Minkowski follows easily from it.           *)
(* ------------------------------------------------------------------------- *)

let BLICHFELDT = Miz3_inline.prove
 (`!s:real^N->bool.
        measurable s /\ &1 < measure s
        ==> ?x y. x IN s /\ y IN s /\ ~(x = y) /\
                  !i. 1 <= i /\ i <= dimindex(:N) ==> integer(x$i - y$i)`,
  ("@binding:100/minkowski.ml:69:4:BLICHFELDT:0", {miz|!(s:real^N->bool).
    (measurable:(real^N->bool)->bool) (s:real^N->bool) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)1)
    ((measure:(real^N->bool)->real) (s:real^N->bool))
    ==> (?(x:real^N) (y:real^N).
             (x:real^N) IN (s:real^N->bool) /\
             (y:real^N) IN (s:real^N->bool) /\
             ~((x:real^N) = (y:real^N)) /\
             (!(i:num).
                  1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (integer:real->bool)
                      ((real_sub:real->real->real) ((x:real^N)$(i:num))
                      ((y:real^N)$(i:num))))) [1]
proof
  !(s:real^N->bool).
      (real_lt:real->real->bool) ((real_of_num:num->real)1)
      ((measure:(real^N->bool)->real) (s:real^N->bool))
      ==> (measurable:(real^N->bool)->bool) (s:real^N->bool)
      ==> (bounded:(real^N->bool)->bool) (s:real^N->bool)
      ==> (?(x:real^N) (y:real^N).
               (x:real^N) IN (s:real^N->bool) /\
               (y:real^N) IN (s:real^N->bool) /\
               ~((x:real^N) = (y:real^N)) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (integer:real->bool)
                        ((real_sub:real->real->real)
                         ((x:real^N)$(i:num))
                        ((y:real^N)$(i:num))))) [2]
  proof
    let s be real^N->bool;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)1)
           ((measure:(real^N->bool)->real) (s:real^N->bool)) [3];
    assume (measurable:(real^N->bool)->bool) (s:real^N->bool) [4];
    assume (bounded:(real^N->bool)->bool) (s:real^N->bool) [5];
    !(B:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (B:real) /\
    (!(x:real^N).
    (x:real^N) IN (s:real^N->bool)
    ==> (real_le:real->real->bool)
       ((vector_norm:real^N->real) (x:real^N))
       (B:real))
    ==> (?(N:num).
       !(x:real^N) (i:num).
           (x:real^N) IN (s:real^N->bool) /\
           1 <= (i:num) /\
           (i:num) <= (dimindex:(N->bool)->num) (:N)
           ==> (real_lt:real->real->bool)
               ((real_abs:real->real) ((x:real^N)$(i:num)))
               ((real_of_num:num->real)(N:num))) [6]
    proof
      let B be real;
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (B:real) /\
             (!(x:real^N).
                  (x:real^N) IN (s:real^N->bool)
                  ==> (real_le:real->real->bool)
                      ((vector_norm:real^N->real) (x:real^N))
                      (B:real)) [7];
      !(N:num).
          (real_lt:real->real->bool) (B:real)
          ((real_of_num:num->real)(N:num))
          ==> (!(x:real^N) (i:num).
                   (x:real^N) IN (s:real^N->bool) /\
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real) ((x:real^N)$(i:num)))
                       ((real_of_num:num->real)(N:num))) [8]
      proof
        let N be num;
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [COMPONENT_LE_NORM; REAL_LE_TRANS; REAL_LET_TRANS]),5,4,3,7;
      !(n:num).
          (real_lt:real->real->bool) (B:real)
          ((real_of_num:num->real)(n:num))
          ==> (!(x:real^N) (i:num).
                   (x:real^N) IN (s:real^N->bool) /\
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real) ((x:real^N)$(i:num)))
                       ((real_of_num:num->real)(n:num))) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "N:num")),5,4,3,7,8;
      !(n:num).
          (real_lt:real->real->bool) (B:real)
          ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1))
          ==> (!(x:real^N) (i:num).
                   (x:real^N) IN (s:real^N->bool) /\
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real) ((x:real^N)$(i:num)))
                       ((real_of_num:num->real)(n:num))) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RID]),5,4,3,7,9;
      (?(n:num).
           (real_lt:real->real->bool) (B:real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1)))
      ==> (?(N:num).
               !(x:real^N) (i:num).
                   (x:real^N) IN (s:real^N->bool) /\
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real) ((x:real^N)$(i:num)))
                       ((real_of_num:num->real)(N:num))) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,4,3,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "B:real") (MATCH_MP REAL_ARCH REAL_LT_01))),5,4,3,7,11;
    (?(b:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (b:real) /\
    (!(x:real^N).
    (x:real^N) IN (s:real^N->bool)
    ==> (real_le:real->real->bool)
        ((vector_norm:real^N->real) (x:real^N))
        (b:real)))
    ==> (?(N:num).
    !(x:real^N) (i:num).
       (x:real^N) IN (s:real^N->bool) /\
       1 <= (i:num) /\
       (i:num) <= (dimindex:(N->bool)->num) (:N)
       ==> (real_lt:real->real->bool)
           ((real_abs:real->real) ((x:real^N)$(i:num)))
           ((real_of_num:num->real)(N:num))) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "B:real"))),5,4,3,6;
    ?(N:num).
    !(x:real^N) (i:num).
    (x:real^N) IN (s:real^N->bool) /\
    1 <= (i:num) /\
    (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (real_lt:real->real->bool)
      ((real_abs:real->real) ((x:real^N)$(i:num)))
      ((real_of_num:num->real)(N:num)) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [BOUNDED_POS]))),5,4,3,12;
    !(N:num).
    (!(x:real^N) (i:num).
    (x:real^N) IN (s:real^N->bool) /\
    1 <= (i:num) /\
    (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (real_lt:real->real->bool)
       ((real_abs:real->real) ((x:real^N)$(i:num)))
       ((real_of_num:num->real)(N:num)))
    ==> (FINITE:(real^N->bool)->bool)
    {(u:real^N) | (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
                ~({(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                                (!(i:num).
                                     1 <= (i:num) /\
                                     (i:num) <=
                                     (dimindex:(N->bool)->num) (:N)
                                     ==> (real_le:real->real->bool)
                                         ((u:real^N)$(i:num))
                                         ((x:real^N)$(i:num)) /\
                                         (real_lt:real->real->bool)
                                         ((x:real^N)$(i:num))
                                         ((real_add:real->real->real)
                                          ((u:real^N)$(i:num))
                                         ((real_of_num:num->real)1)))} =
                  {})} [14]
    proof
      let N be num;
      assume !(x:real^N) (i:num).
                 (x:real^N) IN (s:real^N->bool) /\
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_lt:real->real->bool)
                     ((real_abs:real->real) ((x:real^N)$(i:num)))
                     ((real_of_num:num->real)(N:num)) [15];
      !(i:num).
          1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
          ==> (FINITE:(real->bool)->bool)
              {(x:real) | (integer:real->bool) (x:real) /\
                          (real_le:real->real->bool)
                          ((real_abs:real->real) (x:real))
                          ((real_of_num:num->real)(N:num))} [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [GSYM REAL_BOUNDS_LE; FINITE_INTSEG]),5,4,3,15;
      (FINITE:(real^N->bool)->bool)
      {(u:real^N) | !(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (integer:real->bool) ((u:real^N)$(i:num)) /\
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((u:real^N)$(i:num)))
                            ((real_of_num:num->real)(N:num))} [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_CART),5,4,3,15,16;
      !(u:real^N).
          (!(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
          ~({(x':real^N) | (x':real^N) IN (s:real^N->bool) /\
                           (!(i:num).
                                1 <= (i:num) /\
                                (i:num) <=
                                (dimindex:(N->bool)->num) (:N)
                                ==> (real_le:real->real->bool)
                                    ((u:real^N)$(i:num))
                                    ((x':real^N)$(i:num)) /\
                                    (real_lt:real->real->bool)
                                    ((x':real^N)$(i:num))
                                    ((real_add:real->real->real)
                                     ((u:real^N)$(i:num))
                                    ((real_of_num:num->real)1)))} =
            {})
          ==> (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (integer:real->bool) ((u:real^N)$(i:num)) /\
                       (real_le:real->real->bool)
                       ((real_abs:real->real) ((u:real^N)$(i:num)))
                       ((real_of_num:num->real)(N:num))) [18]
      proof
        let u be real^N;
        ~({(x':real^N) | (x':real^N) IN (s:real^N->bool) /\
                         (!(i:num).
                              1 <= (i:num) /\
                              (i:num) <= (dimindex:(N->bool)->num) (:N)
                              ==> (real_le:real->real->bool)
                                  ((u:real^N)$(i:num))
                                  ((x':real^N)$(i:num)) /\
                                  (real_lt:real->real->bool)
                                  ((x':real^N)$(i:num))
                                  ((real_add:real->real->real)
                                   ((u:real^N)$(i:num))
                                  ((real_of_num:num->real)1)))} =
          {})
        ==> (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (integer:real->bool) ((u:real^N)$(i:num)))
        ==> (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (integer:real->bool) ((u:real^N)$(i:num)) /\
                     (real_le:real->real->bool)
                     ((real_abs:real->real) ((u:real^N)$(i:num)))
                     ((real_of_num:num->real)(N:num))) [19]
        proof
          assume ~({(x':real^N) | (x':real^N) IN (s:real^N->bool) /\
                                  (!(i:num).
                                       1 <= (i:num) /\
                                       (i:num) <=
                                       (dimindex:(N->bool)->num) (:N)
                                       ==> (real_le:real->real->bool)
                                           ((u:real^N)$(i:num))
                                           ((x':real^N)$(i:num)) /\
                                           (real_lt:real->real->bool)
                                           ((x':real^N)$(i:num))
                                           ((real_add:real->real->real)
                                            ((u:real^N)$(i:num))
                                           ((real_of_num:num->real)1)))} =
                   {}) [20];
          assume !(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (integer:real->bool) ((u:real^N)$(i:num)) [21];
          !(k:num).
              1 <= (k:num) /\ (k:num) <= (dimindex:(N->bool)->num) (:N)
              ==> (integer:real->bool) ((u:real^N)$(k:num)) /\
                  (real_le:real->real->bool)
                  ((real_abs:real->real) ((u:real^N)$(k:num)))
                  ((real_of_num:num->real)(N:num)) [22]
          proof
            let k be num;
            (k:num) <= (dimindex:(N->bool)->num) (:N)
            ==> 1 <= (k:num)
            ==> (integer:real->bool) ((u:real^N)$(k:num)) /\
                (real_le:real->real->bool)
                ((real_abs:real->real) ((u:real^N)$(k:num)))
                ((real_of_num:num->real)(N:num)) [23]
            proof
              assume (k:num) <= (dimindex:(N->bool)->num) (:N) [24];
              assume 1 <= (k:num) [25];
              !(y:real^N).
                  (y:real^N) IN (s:real^N->bool) /\
                  (!(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N)
                       ==> (real_le:real->real->bool)
                           ((u:real^N)$(i:num))
                           ((y:real^N)$(i:num)) /\
                           (real_lt:real->real->bool)
                           ((y:real^N)$(i:num))
                           ((real_add:real->real->real)
                            ((u:real^N)$(i:num))
                           ((real_of_num:num->real)1)))
                  ==> ~(real_le:real->real->bool)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)(N:num))
                       ((real_of_num:num->real)1))
                       ((real_abs:real->real) ((u:real^N)$(k:num))) [26]
              proof
                let y be real^N;
                (y:real^N) IN (s:real^N->bool)
                ==> (1 <= (k:num) /\
                     (k:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_le:real->real->bool)
                         ((u:real^N)$(k:num))
                         ((y:real^N)$(k:num)) /\
                         (real_lt:real->real->bool)
                         ((y:real^N)$(k:num))
                         ((real_add:real->real->real)
                          ((u:real^N)$(k:num))
                         ((real_of_num:num->real)1)))
                ==> ~(real_le:real->real->bool)
                     ((real_add:real->real->real)
                      ((real_of_num:num->real)(N:num))
                     ((real_of_num:num->real)1))
                     ((real_abs:real->real) ((u:real^N)$(k:num))) [27]
                proof
                  assume (y:real^N) IN (s:real^N->bool) [28];
                  (real_lt:real->real->bool)
                  ((real_abs:real->real) ((y:real^N)$(k:num)))
                  ((real_of_num:num->real)(N:num))
                  ==> (real_le:real->real->bool) ((u:real^N)$(k:num))
                      ((y:real^N)$(k:num)) /\
                      (real_lt:real->real->bool) ((y:real^N)$(k:num))
                      ((real_add:real->real->real) ((u:real^N)$(k:num))
                      ((real_of_num:num->real)1))
                  ==> ~(real_le:real->real->bool)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)(N:num))
                       ((real_of_num:num->real)1))
                       ((real_abs:real->real) ((u:real^N)$(k:num))) [29]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,21,25,24,28;
                  ((y:real^N) IN (s:real^N->bool) /\
                   1 <= (k:num) /\
                   (k:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real) ((y:real^N)$(k:num)))
                       ((real_of_num:num->real)(N:num)))
                  ==> (1 <= (k:num) /\
                       (k:num) <= (dimindex:(N->bool)->num) (:N)
                       ==> (real_le:real->real->bool)
                           ((u:real^N)$(k:num))
                           ((y:real^N)$(k:num)) /\
                           (real_lt:real->real->bool)
                           ((y:real^N)$(k:num))
                           ((real_add:real->real->real)
                            ((u:real^N)$(k:num))
                           ((real_of_num:num->real)1)))
                  ==> ~(real_le:real->real->bool)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)(N:num))
                       ((real_of_num:num->real)1))
                       ((real_abs:real->real) ((u:real^N)$(k:num))) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),5,4,3,21,25,24,28,29;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPECL [parse_term "y:real^N"; parse_term "k:num"]))),5,4,3,15,21,25,24,28,30;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC (parse_term "k:num"))))),5,4,3,15,21,25,24,27;
              !(x:real^N).
                  (x:real^N) IN (s:real^N->bool) /\
                  (!(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N)
                       ==> (real_le:real->real->bool)
                           ((u:real^N)$(i:num))
                           ((x:real^N)$(i:num)) /\
                           (real_lt:real->real->bool)
                           ((x:real^N)$(i:num))
                           ((real_add:real->real->real)
                            ((u:real^N)$(i:num))
                           ((real_of_num:num->real)1)))
                  ==> ~(real_le:real->real->bool)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)(N:num))
                       ((real_of_num:num->real)1))
                       ((real_abs:real->real) ((u:real^N)$(k:num))) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:real^N")),5,4,3,15,21,25,24,26;
              (?(x:real^N).
                   (x:real^N) IN
                   {(x':real^N) | (x':real^N) IN (s:real^N->bool) /\
                                  (!(i:num).
                                       1 <= (i:num) /\
                                       (i:num) <=
                                       (dimindex:(N->bool)->num) (:N)
                                       ==> (real_le:real->real->bool)
                                           ((u:real^N)$(i:num))
                                           ((x':real^N)$(i:num)) /\
                                           (real_lt:real->real->bool)
                                           ((x':real^N)$(i:num))
                                           ((real_add:real->real->real)
                                            ((u:real^N)$(i:num))
                                           ((real_of_num:num->real)1)))})
              ==> ~(real_le:real->real->bool)
                   ((real_add:real->real->real)
                    ((real_of_num:num->real)(N:num))
                   ((real_of_num:num->real)1))
                   ((real_abs:real->real) ((u:real^N)$(k:num))) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),5,4,3,15,21,25,24,31;
              ~(real_le:real->real->bool)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(N:num))
               ((real_of_num:num->real)1))
               ((real_abs:real->real) ((u:real^N)$(k:num))) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]))),5,4,3,15,21,20,25,24,32;
              (integer:real->bool)
              ((real_abs:real->real) ((u:real^N)$(k:num))) /\
              (integer:real->bool) ((real_of_num:num->real)(N:num)) /\
              ~(real_le:real->real->bool)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(N:num))
               ((real_of_num:num->real)1))
               ((real_abs:real->real) ((u:real^N)$(k:num))) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),5,4,3,15,21,20,25,24,33;
              (real_le:real->real->bool)
              ((real_abs:real->real) ((u:real^N)$(k:num)))
              ((real_of_num:num->real)(N:num)) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_REVERSE_INTEGERS),5,4,3,15,21,20,25,24,34;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),5,4,3,15,21,20,25,24,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,15,21,20,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),5,4,3,15,21,20,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,15,19;
      !(x:real^N).
          (!(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (integer:real->bool) ((x:real^N)$(i:num))) /\
          ~({(x':real^N) | (x':real^N) IN (s:real^N->bool) /\
                           (!(i:num).
                                1 <= (i:num) /\
                                (i:num) <=
                                (dimindex:(N->bool)->num) (:N)
                                ==> (real_le:real->real->bool)
                                    ((x:real^N)$(i:num))
                                    ((x':real^N)$(i:num)) /\
                                    (real_lt:real->real->bool)
                                    ((x':real^N)$(i:num))
                                    ((real_add:real->real->real)
                                     ((x:real^N)$(i:num))
                                    ((real_of_num:num->real)1)))} =
            {})
          ==> (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (integer:real->bool) ((x:real^N)$(i:num)) /\
                       (real_le:real->real->bool)
                       ((real_abs:real->real) ((x:real^N)$(i:num)))
                       ((real_of_num:num->real)(N:num))) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:real^N")),5,4,3,15,18;
      {(u:real^N) | (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N)
                         ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
                    ~({(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                                    (!(i:num).
                                         1 <= (i:num) /\
                                         (i:num) <=
                                         (dimindex:(N->bool)->num) (:N)
                                         ==> (real_le:real->real->bool)
                                             ((u:real^N)$(i:num))
                                             ((x:real^N)$(i:num)) /\
                                             (real_lt:real->real->bool)
                                             ((x:real^N)$(i:num))
                                             ((real_add:real->real->real)
                                              ((u:real^N)$(i:num))
                                             ((real_of_num:num->real)1)))} =
                      {})} SUBSET
      {(u:real^N) | !(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (integer:real->bool) ((u:real^N)$(i:num)) /\
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((u:real^N)$(i:num)))
                            ((real_of_num:num->real)(N:num))} [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),5,4,3,15,36;
      (FINITE:(real^N->bool)->bool)
      {(u:real^N) | !(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (integer:real->bool) ((u:real^N)$(i:num)) /\
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((u:real^N)$(i:num)))
                            ((real_of_num:num->real)(N:num))} /\
      {(u:real^N) | (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N)
                         ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
                    ~({(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                                    (!(i:num).
                                         1 <= (i:num) /\
                                         (i:num) <=
                                         (dimindex:(N->bool)->num) (:N)
                                         ==> (real_le:real->real->bool)
                                             ((u:real^N)$(i:num))
                                             ((x:real^N)$(i:num)) /\
                                             (real_lt:real->real->bool)
                                             ((x:real^N)$(i:num))
                                             ((real_add:real->real->real)
                                              ((u:real^N)$(i:num))
                                             ((real_of_num:num->real)1)))} =
                      {})} SUBSET
      {(u:real^N) | !(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (integer:real->bool) ((u:real^N)$(i:num)) /\
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((u:real^N)$(i:num)))
                            ((real_of_num:num->real)(N:num))} [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,15,17,37;
      ?(t:real^N->bool).
          (FINITE:(real^N->bool)->bool) (t:real^N->bool) /\
          {(u:real^N) | (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N)
                             ==> (integer:real->bool)
                                 ((u:real^N)$(i:num))) /\
                        ~({(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                                        (!(i:num).
                                             1 <= (i:num) /\
                                             (i:num) <=
                                             (dimindex:(N->bool)->num)
                                             (:N)
                                             ==> (real_le:real->real->bool)
                                                 ((u:real^N)$(i:num))
                                                 ((x:real^N)$(i:num)) /\
                                                 (real_lt:real->real->bool)
                                                 ((x:real^N)$(i:num))
                                                 ((real_add:real->real->real)
                                                  ((u:real^N)$(i:num))
                                                 ((real_of_num:num->real)1)))} =
                          {})} SUBSET
          (t:real^N->bool) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "{u:real^N | !i. 1 <= i /\\ i <= dimindex(:N)\n                      ==> integer (u$i) /\\ abs(u$i) <= &N}")),5,4,3,15,38;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),5,4,3,15,39;
    (FINITE:(real^N->bool)->bool)
    {(u:real^N) | (!(i:num).
             1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
             ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
        ~({(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N)
                             ==> (real_le:real->real->bool)
                                 ((u:real^N)$(i:num))
                                 ((x:real^N)$(i:num)) /\
                                 (real_lt:real->real->bool)
                                 ((x:real^N)$(i:num))
                                 ((real_add:real->real->real)
                                  ((u:real^N)$(i:num))
                                 ((real_of_num:num->real)1)))} =
          {})} [40] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?N. !x:real^N i. x IN s /\\ 1 <= i /\\ i <= dimindex(:N) ==> abs(x$i) < &N")
  STRIP_ASSUME_TAC),5,4,3,13,14;
    !(u:real^N).
    (!(i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (integer:real->bool) ((u:real^N)$(i:num)))
    ==> (measurable:(real^N->bool)->bool)
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_le:real->real->bool)
                         ((u:real^N)$(i:num))
                         ((x:real^N)$(i:num)) /\
                         (real_lt:real->real->bool)
                         ((x:real^N)$(i:num))
                         ((real_add:real->real->real)
                          ((u:real^N)$(i:num))
                         ((real_of_num:num->real)1)))} [41]
    proof
      let u be real^N;
      (!(i:num).
           1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
           ==> (integer:real->bool) ((u:real^N)$(i:num)))
      ==> (measurable:(real^N->bool)->bool)
          {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N)
                             ==> (real_le:real->real->bool)
                                 ((u:real^N)$(i:num))
                                 ((x:real^N)$(i:num)) /\
                                 (real_lt:real->real->bool)
                                 ((x:real^N)$(i:num))
                                 ((real_add:real->real->real)
                                  ((u:real^N)$(i:num))
                                 ((real_of_num:num->real)1)))} [42]
      proof
        assume !(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (integer:real->bool) ((u:real^N)$(i:num)) [43];
        !(x:real^N).
            (x:real^N) IN (s:real^N->bool) /\
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((real_add:real->real->real) ((u:real^N)$(i:num))
                     ((real_of_num:num->real)1)))
            ==> (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_le:real->real->bool)
                         ((u:real^N)$(i:num))
                         ((x:real^N)$(i:num)) /\
                         (real_le:real->real->bool)
                         ((x:real^N)$(i:num))
                         ((vector_add:real^N->real^N->real^N)
                          (u:real^N)
                          ((vec:num->real^N) 1)$
                          (i:num))) [44]
        proof
          let x be real^N;
          (x:real^N) IN (s:real^N->bool)
          ==> (x:real^N) IN (s:real^N->bool) /\
              (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(i:num))
                       ((real_add:real->real->real)
                        ((u:real^N)$(i:num))
                       ((real_of_num:num->real)1)))
          ==> (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_le:real->real->bool) ((x:real^N)$(i:num))
                       ((vector_add:real^N->real^N->real^N) (u:real^N)
                        ((vec:num->real^N) 1)$
                        (i:num))) [45]
          proof
            assume (x:real^N) IN (s:real^N->bool) [46];
            !(i:num).
                (1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((real_add:real->real->real) ((u:real^N)$(i:num))
                     ((real_of_num:num->real)1)))
                ==> 1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                    ((x:real^N)$(i:num)) /\
                    (real_le:real->real->bool) ((x:real^N)$(i:num))
                    ((vector_add:real^N->real^N->real^N) (u:real^N)
                     ((vec:num->real^N) 1)$
                     (i:num)) [47]
            proof
              let i be num;
              (i:num) <= (dimindex:(N->bool)->num) (:N)
              ==> 1 <= (i:num)
              ==> (1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(i:num))
                       ((real_add:real->real->real)
                        ((u:real^N)$(i:num))
                       ((real_of_num:num->real)1)))
              ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                  ((x:real^N)$(i:num)) /\
                  (real_le:real->real->bool) ((x:real^N)$(i:num))
                  ((vector_add:real^N->real^N->real^N) (u:real^N)
                   ((vec:num->real^N) 1)$
                   (i:num)) [48]
              proof
                assume (i:num) <= (dimindex:(N->bool)->num) (:N) [49];
                assume 1 <= (i:num) [50];
                (real_le:real->real->bool) ((u:real^N)$(i:num))
                ((x:real^N)$(i:num)) /\
                (real_lt:real->real->bool) ((x:real^N)$(i:num))
                ((real_add:real->real->real) ((u:real^N)$(i:num))
                ((real_of_num:num->real)1))
                ==> (real_le:real->real->bool) ((x:real^N)$(i:num))
                    ((real_add:real->real->real) ((u:real^N)$(i:num))
                    ((real_of_num:num->real)1)) [51]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,43,46,50,49;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [VECTOR_ADD_COMPONENT; VEC_COMPONENT]),5,4,3,43,46,50,49,51;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),5,4,3,43,46,48;
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((real_add:real->real->real) ((u:real^N)$(i:num))
                     ((real_of_num:num->real)1)))
            ==> (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_le:real->real->bool)
                         ((u:real^N)$(i:num))
                         ((x:real^N)$(i:num)) /\
                         (real_le:real->real->bool)
                         ((x:real^N)$(i:num))
                         ((vector_add:real^N->real^N->real^N)
                          (u:real^N)
                          ((vec:num->real^N) 1)$
                          (i:num))) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),5,4,3,43,46,47;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,43,46,52;
          ~((x:real^N) IN (s:real^N->bool))
          ==> (x:real^N) IN (s:real^N->bool) /\
              (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(i:num))
                       ((real_add:real->real->real)
                        ((u:real^N)$(i:num))
                       ((real_of_num:num->real)1)))
          ==> (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_le:real->real->bool) ((x:real^N)$(i:num))
                       ((vector_add:real^N->real^N->real^N) (u:real^N)
                        ((vec:num->real^N) 1)$
                        (i:num))) [53]
          proof
            assume ~((x:real^N) IN (s:real^N->bool)) [54];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,43,54;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:real^N) IN s")),5,4,3,43,45,53;
        !(x:real^N).
            ((!(i:num).
                  1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                      ((x:real^N)$(i:num)) /\
                      (real_lt:real->real->bool) ((x:real^N)$(i:num))
                      ((vector_add:real^N->real^N->real^N) (u:real^N)
                       ((vec:num->real^N) 1)$
                       (i:num))) /\
             (x:real^N) IN (s:real^N->bool) /\
             (!(i:num).
                  1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                      ((x:real^N)$(i:num)) /\
                      (real_lt:real->real->bool) ((x:real^N)$(i:num))
                      ((real_add:real->real->real) ((u:real^N)$(i:num))
                      ((real_of_num:num->real)1)))) =
            ((!(i:num).
                  1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                      ((x:real^N)$(i:num)) /\
                      (real_lt:real->real->bool) ((x:real^N)$(i:num))
                      ((vector_add:real^N->real^N->real^N) (u:real^N)
                       ((vec:num->real^N) 1)$
                       (i:num))) /\
             (x:real^N) IN (s:real^N->bool)) [55]
        proof
          let x be real^N;
          (x:real^N) IN (s:real^N->bool)
          ==> ((!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                        ((x:real^N)$(i:num)) /\
                        (real_lt:real->real->bool) ((x:real^N)$(i:num))
                        ((vector_add:real^N->real^N->real^N) (u:real^N)
                         ((vec:num->real^N) 1)$
                         (i:num))) /\
               (x:real^N) IN (s:real^N->bool) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                        ((x:real^N)$(i:num)) /\
                        (real_lt:real->real->bool) ((x:real^N)$(i:num))
                        ((real_add:real->real->real)
                         ((u:real^N)$(i:num))
                        ((real_of_num:num->real)1)))) =
              ((!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                        ((x:real^N)$(i:num)) /\
                        (real_lt:real->real->bool) ((x:real^N)$(i:num))
                        ((vector_add:real^N->real^N->real^N) (u:real^N)
                         ((vec:num->real^N) 1)$
                         (i:num))) /\
               (x:real^N) IN (s:real^N->bool)) [56]
          proof
            assume (x:real^N) IN (s:real^N->bool) [57];
            !(i:num).
                (1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> ((real_lt:real->real->bool) ((u:real^N)$(i:num))
                      ((x:real^N)$(i:num)) /\
                      (real_lt:real->real->bool) ((x:real^N)$(i:num))
                      ((vector_add:real^N->real^N->real^N) (u:real^N)
                       ((vec:num->real^N) 1)$
                       (i:num))) /\
                     (real_le:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((real_add:real->real->real) ((u:real^N)$(i:num))
                     ((real_of_num:num->real)1)))
                ==> 1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                    ((x:real^N)$(i:num)) /\
                    (real_lt:real->real->bool) ((x:real^N)$(i:num))
                    ((vector_add:real^N->real^N->real^N) (u:real^N)
                     ((vec:num->real^N) 1)$
                     (i:num)) [58]
            proof
              let i be num;
              (i:num) <= (dimindex:(N->bool)->num) (:N)
              ==> 1 <= (i:num)
              ==> (1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> ((real_lt:real->real->bool) ((u:real^N)$(i:num))
                        ((x:real^N)$(i:num)) /\
                        (real_lt:real->real->bool) ((x:real^N)$(i:num))
                        ((vector_add:real^N->real^N->real^N) (u:real^N)
                         ((vec:num->real^N) 1)$
                         (i:num))) /\
                       (real_le:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(i:num))
                       ((real_add:real->real->real)
                        ((u:real^N)$(i:num))
                       ((real_of_num:num->real)1)))
              ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                  ((x:real^N)$(i:num)) /\
                  (real_lt:real->real->bool) ((x:real^N)$(i:num))
                  ((vector_add:real^N->real^N->real^N) (u:real^N)
                   ((vec:num->real^N) 1)$
                   (i:num)) [59]
              proof
                assume (i:num) <= (dimindex:(N->bool)->num) (:N) [60];
                assume 1 <= (i:num) [61];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [VECTOR_ADD_COMPONENT; VEC_COMPONENT]),5,4,3,43,57,61,60;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),5,4,3,43,57,59;
            !(i:num).
                (1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((vector_add:real^N->real^N->real^N) (u:real^N)
                      ((vec:num->real^N) 1)$
                      (i:num))) /\
                (1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((real_add:real->real->real) ((u:real^N)$(i:num))
                     ((real_of_num:num->real)1)))
                ==> 1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                    ((x:real^N)$(i:num)) /\
                    (real_lt:real->real->bool) ((x:real^N)$(i:num))
                    ((vector_add:real^N->real^N->real^N) (u:real^N)
                     ((vec:num->real^N) 1)$
                     (i:num)) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(a ==> b) /\\ (a ==> c) <=> a ==> b /\\ c")]),5,4,3,43,57,58;
            (!(i:num).
                 (1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                      ((x:real^N)$(i:num)) /\
                      (real_lt:real->real->bool) ((x:real^N)$(i:num))
                      ((vector_add:real^N->real^N->real^N) (u:real^N)
                       ((vec:num->real^N) 1)$
                       (i:num))) /\
                 (1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                      ((x:real^N)$(i:num)) /\
                      (real_lt:real->real->bool) ((x:real^N)$(i:num))
                      ((real_add:real->real->real) ((u:real^N)$(i:num))
                      ((real_of_num:num->real)1))))
            ==> (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_lt:real->real->bool)
                         ((u:real^N)$(i:num))
                         ((x:real^N)$(i:num)) /\
                         (real_lt:real->real->bool)
                         ((x:real^N)$(i:num))
                         ((vector_add:real^N->real^N->real^N)
                          (u:real^N)
                          ((vec:num->real^N) 1)$
                          (i:num))) [63]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),5,4,3,43,57,62;
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((vector_add:real^N->real^N->real^N) (u:real^N)
                      ((vec:num->real^N) 1)$
                      (i:num))) /\
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((real_add:real->real->real) ((u:real^N)$(i:num))
                     ((real_of_num:num->real)1)))
            ==> (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_lt:real->real->bool)
                         ((u:real^N)$(i:num))
                         ((x:real^N)$(i:num)) /\
                         (real_lt:real->real->bool)
                         ((x:real^N)$(i:num))
                         ((vector_add:real^N->real^N->real^N)
                          (u:real^N)
                          ((vec:num->real^N) 1)$
                          (i:num))) [64]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [AND_FORALL_THM]),5,4,3,43,57,63;
            !(i:num).
                (1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((vector_add:real^N->real^N->real^N) (u:real^N)
                      ((vec:num->real^N) 1)$
                      (i:num)))
                ==> 1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                ==> ((real_lt:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((vector_add:real^N->real^N->real^N) (u:real^N)
                      ((vec:num->real^N) 1)$
                      (i:num))) /\
                    (real_le:real->real->bool) ((u:real^N)$(i:num))
                    ((x:real^N)$(i:num)) /\
                    (real_lt:real->real->bool) ((x:real^N)$(i:num))
                    ((real_add:real->real->real) ((u:real^N)$(i:num))
                    ((real_of_num:num->real)1)) [65]
            proof
              let i be num;
              (i:num) <= (dimindex:(N->bool)->num) (:N)
              ==> 1 <= (i:num)
              ==> (1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(i:num))
                       ((vector_add:real^N->real^N->real^N) (u:real^N)
                        ((vec:num->real^N) 1)$
                        (i:num)))
              ==> ((real_lt:real->real->bool) ((u:real^N)$(i:num))
                   ((x:real^N)$(i:num)) /\
                   (real_lt:real->real->bool) ((x:real^N)$(i:num))
                   ((vector_add:real^N->real^N->real^N) (u:real^N)
                    ((vec:num->real^N) 1)$
                    (i:num))) /\
                  (real_le:real->real->bool) ((u:real^N)$(i:num))
                  ((x:real^N)$(i:num)) /\
                  (real_lt:real->real->bool) ((x:real^N)$(i:num))
                  ((real_add:real->real->real) ((u:real^N)$(i:num))
                  ((real_of_num:num->real)1)) [66]
              proof
                assume (i:num) <= (dimindex:(N->bool)->num) (:N) [67];
                assume 1 <= (i:num) [68];
                (real_lt:real->real->bool) ((u:real^N)$(i:num))
                ((x:real^N)$(i:num)) /\
                (real_lt:real->real->bool) ((x:real^N)$(i:num))
                ((real_add:real->real->real) ((u:real^N)$(i:num))
                ((real_of_num:num->real)1))
                ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                    ((x:real^N)$(i:num)) [69]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,43,57,68,67;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [VECTOR_ADD_COMPONENT; VEC_COMPONENT]),5,4,3,43,57,68,67,69;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),5,4,3,43,57,66;
            !(i:num).
                (1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((vector_add:real^N->real^N->real^N) (u:real^N)
                      ((vec:num->real^N) 1)$
                      (i:num)))
                ==> (1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_lt:real->real->bool)
                         ((u:real^N)$(i:num))
                         ((x:real^N)$(i:num)) /\
                         (real_lt:real->real->bool)
                         ((x:real^N)$(i:num))
                         ((vector_add:real^N->real^N->real^N)
                          (u:real^N)
                          ((vec:num->real^N) 1)$
                          (i:num))) /\
                    (1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_le:real->real->bool)
                         ((u:real^N)$(i:num))
                         ((x:real^N)$(i:num)) /\
                         (real_lt:real->real->bool)
                         ((x:real^N)$(i:num))
                         ((real_add:real->real->real)
                          ((u:real^N)$(i:num))
                         ((real_of_num:num->real)1))) [70]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(a ==> b) /\\ (a ==> c) <=> a ==> b /\\ c")]),5,4,3,43,57,65;
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((vector_add:real^N->real^N->real^N) (u:real^N)
                      ((vec:num->real^N) 1)$
                      (i:num)))
            ==> (!(i:num).
                     (1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)
                      ==> (real_lt:real->real->bool)
                          ((u:real^N)$(i:num))
                          ((x:real^N)$(i:num)) /\
                          (real_lt:real->real->bool)
                          ((x:real^N)$(i:num))
                          ((vector_add:real^N->real^N->real^N)
                           (u:real^N)
                           ((vec:num->real^N) 1)$
                           (i:num))) /\
                     (1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)
                      ==> (real_le:real->real->bool)
                          ((u:real^N)$(i:num))
                          ((x:real^N)$(i:num)) /\
                          (real_lt:real->real->bool)
                          ((x:real^N)$(i:num))
                          ((real_add:real->real->real)
                           ((u:real^N)$(i:num))
                          ((real_of_num:num->real)1)))) [71]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),5,4,3,43,57,70;
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((vector_add:real^N->real^N->real^N) (u:real^N)
                      ((vec:num->real^N) 1)$
                      (i:num)))
            ==> (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_lt:real->real->bool)
                         ((u:real^N)$(i:num))
                         ((x:real^N)$(i:num)) /\
                         (real_lt:real->real->bool)
                         ((x:real^N)$(i:num))
                         ((vector_add:real^N->real^N->real^N)
                          (u:real^N)
                          ((vec:num->real^N) 1)$
                          (i:num))) /\
                (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_le:real->real->bool)
                         ((u:real^N)$(i:num))
                         ((x:real^N)$(i:num)) /\
                         (real_lt:real->real->bool)
                         ((x:real^N)$(i:num))
                         ((real_add:real->real->real)
                          ((u:real^N)$(i:num))
                         ((real_of_num:num->real)1))) [72]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [AND_FORALL_THM]),5,4,3,43,57,71;
            ((!(i:num).
                  1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                      ((x:real^N)$(i:num)) /\
                      (real_lt:real->real->bool) ((x:real^N)$(i:num))
                      ((vector_add:real^N->real^N->real^N) (u:real^N)
                       ((vec:num->real^N) 1)$
                       (i:num))) /\
             (!(i:num).
                  1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                      ((x:real^N)$(i:num)) /\
                      (real_lt:real->real->bool) ((x:real^N)$(i:num))
                      ((real_add:real->real->real) ((u:real^N)$(i:num))
                      ((real_of_num:num->real)1)))) =
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((vector_add:real^N->real^N->real^N) (u:real^N)
                      ((vec:num->real^N) 1)$
                      (i:num))) [73]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (TRY EQ_TAC),5,4,3,43,57,64,72;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,43,57,73;
          ~((x:real^N) IN (s:real^N->bool))
          ==> ((!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                        ((x:real^N)$(i:num)) /\
                        (real_lt:real->real->bool) ((x:real^N)$(i:num))
                        ((vector_add:real^N->real^N->real^N) (u:real^N)
                         ((vec:num->real^N) 1)$
                         (i:num))) /\
               (x:real^N) IN (s:real^N->bool) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                        ((x:real^N)$(i:num)) /\
                        (real_lt:real->real->bool) ((x:real^N)$(i:num))
                        ((real_add:real->real->real)
                         ((u:real^N)$(i:num))
                        ((real_of_num:num->real)1)))) =
              ((!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                        ((x:real^N)$(i:num)) /\
                        (real_lt:real->real->bool) ((x:real^N)$(i:num))
                        ((vector_add:real^N->real^N->real^N) (u:real^N)
                         ((vec:num->real^N) 1)$
                         (i:num))) /\
               (x:real^N) IN (s:real^N->bool)) [74]
          proof
            assume ~((x:real^N) IN (s:real^N->bool)) [75];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,43,75;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:real^N) IN s")),5,4,3,43,56,74;
        (!(x:real^N).
             (x:real^N) IN (s:real^N->bool) /\
             (!(i:num).
                  1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                      ((x:real^N)$(i:num)) /\
                      (real_lt:real->real->bool) ((x:real^N)$(i:num))
                      ((real_add:real->real->real) ((u:real^N)$(i:num))
                      ((real_of_num:num->real)1)))
             ==> (!(i:num).
                      1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)
                      ==> (real_le:real->real->bool)
                          ((u:real^N)$(i:num))
                          ((x:real^N)$(i:num)) /\
                          (real_le:real->real->bool)
                          ((x:real^N)$(i:num))
                          ((vector_add:real^N->real^N->real^N)
                           (u:real^N)
                           ((vec:num->real^N) 1)$
                           (i:num)))) /\
        (!(x:real^N).
             ((!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(i:num))
                       ((vector_add:real^N->real^N->real^N) (u:real^N)
                        ((vec:num->real^N) 1)$
                        (i:num))) /\
              (x:real^N) IN (s:real^N->bool) /\
              (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(i:num))
                       ((real_add:real->real->real)
                        ((u:real^N)$(i:num))
                       ((real_of_num:num->real)1)))) =
             ((!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_lt:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(i:num))
                       ((vector_add:real^N->real^N->real^N) (u:real^N)
                        ((vec:num->real^N) 1)$
                        (i:num))) /\
              (x:real^N) IN (s:real^N->bool))) [76]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,43,44,55;
        {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                      (!(i:num).
                           1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N)
                           ==> (real_le:real->real->bool)
                               ((u:real^N)$(i:num))
                               ((x:real^N)$(i:num)) /\
                               (real_lt:real->real->bool)
                               ((x:real^N)$(i:num))
                               ((real_add:real->real->real)
                                ((u:real^N)$(i:num))
                               ((real_of_num:num->real)1)))} SUBSET
        (closed_interval:(real^N#real^N)list->real^N->bool)
        [(u:real^N),
         (vector_add:real^N->real^N->real^N) (u:real^N)
         ((vec:num->real^N) 1)] /\
        (open_interval:real^N#real^N->real^N->bool)
        ((u:real^N),
         (vector_add:real^N->real^N->real^N) (u:real^N)
         ((vec:num->real^N) 1)) INTER
        {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                      (!(i:num).
                           1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N)
                           ==> (real_le:real->real->bool)
                               ((u:real^N)$(i:num))
                               ((x:real^N)$(i:num)) /\
                               (real_lt:real->real->bool)
                               ((x:real^N)$(i:num))
                               ((real_add:real->real->real)
                                ((u:real^N)$(i:num))
                               ((real_of_num:num->real)1)))} =
        (open_interval:real^N#real^N->real^N->bool)
        ((u:real^N),
         (vector_add:real^N->real^N->real^N) (u:real^N)
         ((vec:num->real^N) 1)) INTER
        (s:real^N->bool) [77]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [SUBSET; IN_ELIM_THM; IN_INTERVAL; IN_INTER; EXTENSION; IN_ELIM_THM]),5,4,3,43,76;
        (s:real^N->bool) INTER
        (closed_interval:(real^N#real^N)list->real^N->bool)
        [(u:real^N),
         (vector_add:real^N->real^N->real^N) (u:real^N)
         ((vec:num->real^N) 1)] UNION
        (closed_interval:(real^N#real^N)list->real^N->bool)
        [(u:real^N),
         (vector_add:real^N->real^N->real^N) (u:real^N)
         ((vec:num->real^N) 1)] DIFF
        (open_interval:real^N#real^N->real^N->bool)
        ((u:real^N),
         (vector_add:real^N->real^N->real^N) (u:real^N)
         ((vec:num->real^N) 1)) =
        {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                      (!(i:num).
                           1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N)
                           ==> (real_le:real->real->bool)
                               ((u:real^N)$(i:num))
                               ((x:real^N)$(i:num)) /\
                               (real_lt:real->real->bool)
                               ((x:real^N)$(i:num))
                               ((real_add:real->real->real)
                                ((u:real^N)$(i:num))
                               ((real_of_num:num->real)1)))} UNION
        (closed_interval:(real^N#real^N)list->real^N->bool)
        [(u:real^N),
         (vector_add:real^N->real^N->real^N) (u:real^N)
         ((vec:num->real^N) 1)] DIFF
        (open_interval:real^N#real^N->real^N->bool)
        ((u:real^N),
         (vector_add:real^N->real^N->real^N) (u:real^N)
         ((vec:num->real^N) 1)) [78]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "s' SUBSET i /\\ j INTER s' = j INTER s\n      ==> (s INTER i) UNION (i DIFF j) = s' UNION (i DIFF j)"))),5,4,3,43,77;
        (negligible:(real^N->bool)->bool)
        ((closed_interval:(real^N#real^N)list->real^N->bool)
         [(u:real^N),
          (vector_add:real^N->real^N->real^N) (u:real^N)
          ((vec:num->real^N) 1)] DIFF
         (open_interval:real^N#real^N->real^N->bool)
         ((u:real^N),
          (vector_add:real^N->real^N->real^N) (u:real^N)
          ((vec:num->real^N) 1))) /\
        (s:real^N->bool) INTER
        (closed_interval:(real^N#real^N)list->real^N->bool)
        [(u:real^N),
         (vector_add:real^N->real^N->real^N) (u:real^N)
         ((vec:num->real^N) 1)] UNION
        (closed_interval:(real^N#real^N)list->real^N->bool)
        [(u:real^N),
         (vector_add:real^N->real^N->real^N) (u:real^N)
         ((vec:num->real^N) 1)] DIFF
        (open_interval:real^N#real^N->real^N->bool)
        ((u:real^N),
         (vector_add:real^N->real^N->real^N) (u:real^N)
         ((vec:num->real^N) 1)) =
        {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                      (!(i:num).
                           1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N)
                           ==> (real_le:real->real->bool)
                               ((u:real^N)$(i:num))
                               ((x:real^N)$(i:num)) /\
                               (real_lt:real->real->bool)
                               ((x:real^N)$(i:num))
                               ((real_add:real->real->real)
                                ((u:real^N)$(i:num))
                               ((real_of_num:num->real)1)))} UNION
        (closed_interval:(real^N#real^N)list->real^N->bool)
        [(u:real^N),
         (vector_add:real^N->real^N->real^N) (u:real^N)
         ((vec:num->real^N) 1)] DIFF
        (open_interval:real^N#real^N->real^N->bool)
        ((u:real^N),
         (vector_add:real^N->real^N->real^N) (u:real^N)
         ((vec:num->real^N) 1)) [79]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NEGLIGIBLE_FRONTIER_INTERVAL]),5,4,3,43,78;
        ?(t:real^N->bool).
            (negligible:(real^N->bool)->bool) (t:real^N->bool) /\
            (s:real^N->bool) INTER
            (closed_interval:(real^N#real^N)list->real^N->bool)
            [(u:real^N),
             (vector_add:real^N->real^N->real^N) (u:real^N)
             ((vec:num->real^N) 1)] UNION
            (t:real^N->bool) =
            {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N)
                               ==> (real_le:real->real->bool)
                                   ((u:real^N)$(i:num))
                                   ((x:real^N)$(i:num)) /\
                                   (real_lt:real->real->bool)
                                   ((x:real^N)$(i:num))
                                   ((real_add:real->real->real)
                                    ((u:real^N)$(i:num))
                                   ((real_of_num:num->real)1)))} UNION
            (t:real^N->bool) [80]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "interval[u:real^N,u + vec 1] DIFF interval(u,u + vec 1)")),5,4,3,43,79;
        ?(t:real^N->bool).
            (measurable:(real^N->bool)->bool)
            ((s:real^N->bool) INTER
             (closed_interval:(real^N#real^N)list->real^N->bool)
             [(u:real^N),
              (vector_add:real^N->real^N->real^N) (u:real^N)
              ((vec:num->real^N) 1)]) /\
            (negligible:(real^N->bool)->bool) (t:real^N->bool) /\
            (s:real^N->bool) INTER
            (closed_interval:(real^N#real^N)list->real^N->bool)
            [(u:real^N),
             (vector_add:real^N->real^N->real^N) (u:real^N)
             ((vec:num->real^N) 1)] UNION
            (t:real^N->bool) =
            {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N)
                               ==> (real_le:real->real->bool)
                                   ((u:real^N)$(i:num))
                                   ((x:real^N)$(i:num)) /\
                                   (real_lt:real->real->bool)
                                   ((x:real^N)$(i:num))
                                   ((real_add:real->real->real)
                                    ((u:real^N)$(i:num))
                                   ((real_of_num:num->real)1)))} UNION
            (t:real^N->bool) [81]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [MEASURABLE_INTER_INTERVAL]),5,4,3,43,80;
        ?(s':real^N->bool) (t:real^N->bool).
            (measurable:(real^N->bool)->bool) (s':real^N->bool) /\
            (negligible:(real^N->bool)->bool) (t:real^N->bool) /\
            (s':real^N->bool) UNION (t:real^N->bool) =
            {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N)
                               ==> (real_le:real->real->bool)
                                   ((u:real^N)$(i:num))
                                   ((x:real^N)$(i:num)) /\
                                   (real_lt:real->real->bool)
                                   ((x:real^N)$(i:num))
                                   ((real_add:real->real->real)
                                    ((u:real^N)$(i:num))
                                   ((real_of_num:num->real)1)))} UNION
            (t:real^N->bool) [82]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s INTER interval[u:real^N,u + vec 1]")),5,4,3,43,81;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_ALMOST),5,4,3,43,82;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,4,3,42;
    !(x:real^N).
    (x:real^N) IN (s:real^N->bool)
    ==> (?(x':real^N).
       (!(i:num).
            1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
            ==> (integer:real->bool) ((x':real^N)$(i:num))) /\
       (x:real^N) IN (s:real^N->bool) /\
       (!(i:num).
            1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
            ==> (real_le:real->real->bool) ((x':real^N)$(i:num))
                ((x:real^N)$(i:num)) /\
                (real_lt:real->real->bool) ((x:real^N)$(i:num))
                ((real_add:real->real->real) ((x':real^N)$(i:num))
                ((real_of_num:num->real)1)))) [83]
    proof
      let x be real^N;
      (x:real^N) IN (s:real^N->bool)
      ==> (?(x':real^N).
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (integer:real->bool) ((x':real^N)$(i:num))) /\
               (x:real^N) IN (s:real^N->bool) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (real_le:real->real->bool)
                        ((x':real^N)$(i:num))
                        ((x:real^N)$(i:num)) /\
                        (real_lt:real->real->bool) ((x:real^N)$(i:num))
                        ((real_add:real->real->real)
                         ((x':real^N)$(i:num))
                        ((real_of_num:num->real)1)))) [84]
      proof
        assume (x:real^N) IN (s:real^N->bool) [85];
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(i :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (i :num)))
               ((((<=) :num->num->bool) (i :num))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
             ((integer :real->bool)
              (((($) :real^N->num->real)
                (((lambda) :(num->real)->real^N)
                 (\(i :num).
                  ((floor :real->real)
                   (((($) :real^N->num->real) (x :real^N)) (i :num))))))
               (i :num)))))))
         ((((/\) :bool->bool->bool)
           ((((IN) :real^N->(real^N->bool)->bool) (x :real^N))
            (s :real^N->bool)))
          (((!) :(num->bool)->bool)
           (\(i :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (i :num)))
               ((((<=) :num->num->bool) (i :num))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
             ((((/\) :bool->bool->bool)
               (((real_le :real->real->bool)
                 (((($) :real^N->num->real)
                   (((lambda) :(num->real)->real^N)
                    (\(i :num).
                     ((floor :real->real)
                      (((($) :real^N->num->real) (x :real^N)) (i :num))))))
                  (i :num)))
                (((($) :real^N->num->real) (x :real^N)) (i :num))))
              (((real_lt :real->real->bool)
                (((($) :real^N->num->real) (x :real^N)) (i :num)))
               (((real_add :real->real->real)
                 (((($) :real^N->num->real)
                   (((lambda) :(num->real)->real^N)
                    (\(i :num).
                     ((floor :real->real)
                      (((($) :real^N->num->real) (x :real^N)) (i :num))))))
                  (i :num)))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))) [86]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [LAMBDA_BETA; FLOOR]),5,4,3,85;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(lambda i. floor((x:real^N)$i)):real^N")),5,4,3,85,86;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,4,3,84;
    (s:real^N->bool) SUBSET
    (UNIONS:((real^N->bool)->bool)->real^N->bool)
    ((IMAGE:(real^N->real^N->bool)->(real^N->bool)->(real^N->bool)->bool)
    (\(u:real^N).
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
              (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(i:num))
                       ((real_add:real->real->real)
                        ((u:real^N)$(i:num))
                       ((real_of_num:num->real)1)))})
    {(u:real^N) | !(i:num).
            1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
            ==> (integer:real->bool) ((u:real^N)$(i:num))}) [87]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM]),5,4,3,83;
    !(u:real^N) (v:real^N).
    (!(i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
    (!(i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (integer:real->bool) ((v:real^N)$(i:num))) /\
    ~((u:real^N) = (v:real^N))
    ==> (DISJOINT:(real^N->bool)->(real^N->bool)->bool)
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_le:real->real->bool)
                         ((u:real^N)$(i:num))
                         ((x:real^N)$(i:num)) /\
                         (real_lt:real->real->bool)
                         ((x:real^N)$(i:num))
                         ((real_add:real->real->real)
                          ((u:real^N)$(i:num))
                         ((real_of_num:num->real)1)))}
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_le:real->real->bool)
                         ((v:real^N)$(i:num))
                         ((x:real^N)$(i:num)) /\
                         (real_lt:real->real->bool)
                         ((x:real^N)$(i:num))
                         ((real_add:real->real->real)
                          ((v:real^N)$(i:num))
                         ((real_of_num:num->real)1)))} [88]
    proof
      let u v be real^N;
      (!(i:num).
           1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
           ==> (integer:real->bool) ((v:real^N)$(i:num)))
      ==> (!(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (integer:real->bool) ((u:real^N)$(i:num)))
      ==> ~((u:real^N) = (v:real^N))
      ==> (DISJOINT:(real^N->bool)->(real^N->bool)->bool)
          {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N)
                             ==> (real_le:real->real->bool)
                                 ((u:real^N)$(i:num))
                                 ((x:real^N)$(i:num)) /\
                                 (real_lt:real->real->bool)
                                 ((x:real^N)$(i:num))
                                 ((real_add:real->real->real)
                                  ((u:real^N)$(i:num))
                                 ((real_of_num:num->real)1)))}
          {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N)
                             ==> (real_le:real->real->bool)
                                 ((v:real^N)$(i:num))
                                 ((x:real^N)$(i:num)) /\
                                 (real_lt:real->real->bool)
                                 ((x:real^N)$(i:num))
                                 ((real_add:real->real->real)
                                  ((v:real^N)$(i:num))
                                 ((real_of_num:num->real)1)))} [89]
      proof
        assume !(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (integer:real->bool) ((v:real^N)$(i:num)) [90];
        assume !(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (integer:real->bool) ((u:real^N)$(i:num)) [91];
        !(k:num).
            (1 <= (k:num) /\ (k:num) <= (dimindex:(N->bool)->num) (:N)) /\
            (real_le:real->real->bool) ((real_of_num:num->real)1)
            ((real_abs:real->real)
            ((real_sub:real->real->real) ((u:real^N)$(k:num))
            ((v:real^N)$(k:num))))
            ==> (DISJOINT:(real^N->bool)->(real^N->bool)->bool)
                {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                              (!(i:num).
                                   1 <= (i:num) /\
                                   (i:num) <=
                                   (dimindex:(N->bool)->num) (:N)
                                   ==> (real_le:real->real->bool)
                                       ((u:real^N)$(i:num))
                                       ((x:real^N)$(i:num)) /\
                                       (real_lt:real->real->bool)
                                       ((x:real^N)$(i:num))
                                       ((real_add:real->real->real)
                                        ((u:real^N)$(i:num))
                                       ((real_of_num:num->real)1)))}
                {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                              (!(i:num).
                                   1 <= (i:num) /\
                                   (i:num) <=
                                   (dimindex:(N->bool)->num) (:N)
                                   ==> (real_le:real->real->bool)
                                       ((v:real^N)$(i:num))
                                       ((x:real^N)$(i:num)) /\
                                       (real_lt:real->real->bool)
                                       ((x:real^N)$(i:num))
                                       ((real_add:real->real->real)
                                        ((v:real^N)$(i:num))
                                       ((real_of_num:num->real)1)))} [92]
        proof
          let k be num;
          (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((u:real^N)$(k:num))
          ((v:real^N)$(k:num))))
          ==> (k:num) <= (dimindex:(N->bool)->num) (:N)
          ==> 1 <= (k:num)
          ==> (DISJOINT:(real^N->bool)->(real^N->bool)->bool)
              {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                            (!(i:num).
                                 1 <= (i:num) /\
                                 (i:num) <=
                                 (dimindex:(N->bool)->num) (:N)
                                 ==> (real_le:real->real->bool)
                                     ((u:real^N)$(i:num))
                                     ((x:real^N)$(i:num)) /\
                                     (real_lt:real->real->bool)
                                     ((x:real^N)$(i:num))
                                     ((real_add:real->real->real)
                                      ((u:real^N)$(i:num))
                                     ((real_of_num:num->real)1)))}
              {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                            (!(i:num).
                                 1 <= (i:num) /\
                                 (i:num) <=
                                 (dimindex:(N->bool)->num) (:N)
                                 ==> (real_le:real->real->bool)
                                     ((v:real^N)$(i:num))
                                     ((x:real^N)$(i:num)) /\
                                     (real_lt:real->real->bool)
                                     ((x:real^N)$(i:num))
                                     ((real_add:real->real->real)
                                      ((v:real^N)$(i:num))
                                     ((real_of_num:num->real)1)))} [93]
          proof
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)1)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) ((u:real^N)$(k:num))
                   ((v:real^N)$(k:num)))) [94];
            assume (k:num) <= (dimindex:(N->bool)->num) (:N) [95];
            assume 1 <= (k:num) [96];
            !(x:real^N).
                (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_le:real->real->bool)
                         ((v:real^N)$(i:num))
                         ((x:real^N)$(i:num)) /\
                         (real_lt:real->real->bool)
                         ((x:real^N)$(i:num))
                         ((real_add:real->real->real)
                          ((v:real^N)$(i:num))
                         ((real_of_num:num->real)1)))
                ==> (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N)
                         ==> (real_le:real->real->bool)
                             ((u:real^N)$(i:num))
                             ((x:real^N)$(i:num)) /\
                             (real_lt:real->real->bool)
                             ((x:real^N)$(i:num))
                             ((real_add:real->real->real)
                              ((u:real^N)$(i:num))
                             ((real_of_num:num->real)1)))
                ==> (x:real^N) IN (s:real^N->bool)
                ==> (F:bool) [97]
            proof
              let x be real^N;
              assume !(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N)
                         ==> (real_le:real->real->bool)
                             ((v:real^N)$(i:num))
                             ((x:real^N)$(i:num)) /\
                             (real_lt:real->real->bool)
                             ((x:real^N)$(i:num))
                             ((real_add:real->real->real)
                              ((v:real^N)$(i:num))
                             ((real_of_num:num->real)1)) [98];
              assume !(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N)
                         ==> (real_le:real->real->bool)
                             ((u:real^N)$(i:num))
                             ((x:real^N)$(i:num)) /\
                             (real_lt:real->real->bool)
                             ((x:real^N)$(i:num))
                             ((real_add:real->real->real)
                              ((u:real^N)$(i:num))
                             ((real_of_num:num->real)1)) [99];
              assume (x:real^N) IN (s:real^N->bool) [100];
              (integer:real->bool) ((u:real^N)$(k:num))
              ==> (integer:real->bool) ((v:real^N)$(k:num))
              ==> (real_le:real->real->bool) ((u:real^N)$(k:num))
                  ((x:real^N)$(k:num)) /\
                  (real_lt:real->real->bool) ((x:real^N)$(k:num))
                  ((real_add:real->real->real) ((u:real^N)$(k:num))
                  ((real_of_num:num->real)1))
              ==> ~((real_le:real->real->bool) ((v:real^N)$(k:num))
                    ((x:real^N)$(k:num)) /\
                    (real_lt:real->real->bool) ((x:real^N)$(k:num))
                    ((real_add:real->real->real) ((v:real^N)$(k:num))
                    ((real_of_num:num->real)1))) [101]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,96,95,94,100;
              (1 <= (k:num) /\
               (k:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (integer:real->bool) ((u:real^N)$(k:num)))
              ==> (1 <= (k:num) /\
                   (k:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (integer:real->bool) ((v:real^N)$(k:num)))
              ==> (1 <= (k:num) /\
                   (k:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool) ((u:real^N)$(k:num))
                       ((x:real^N)$(k:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(k:num))
                       ((real_add:real->real->real)
                        ((u:real^N)$(k:num))
                       ((real_of_num:num->real)1)))
              ==> (1 <= (k:num) /\
                   (k:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool) ((v:real^N)$(k:num))
                       ((x:real^N)$(k:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(k:num))
                       ((real_add:real->real->real)
                        ((v:real^N)$(k:num))
                       ((real_of_num:num->real)1)))
              ==> (F:bool) [102]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,96,95,94,100,101;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "k:num"))))),5,4,3,91,90,96,95,94,100,99,98,102;
            !(x:real^N).
                ~(((x:real^N) IN (s:real^N->bool) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (real_le:real->real->bool)
                            ((u:real^N)$(i:num))
                            ((x:real^N)$(i:num)) /\
                            (real_lt:real->real->bool)
                            ((x:real^N)$(i:num))
                            ((real_add:real->real->real)
                             ((u:real^N)$(i:num))
                            ((real_of_num:num->real)1)))) /\
                  (x:real^N) IN (s:real^N->bool) /\
                  (!(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N)
                       ==> (real_le:real->real->bool)
                           ((v:real^N)$(i:num))
                           ((x:real^N)$(i:num)) /\
                           (real_lt:real->real->bool)
                           ((x:real^N)$(i:num))
                           ((real_add:real->real->real)
                            ((v:real^N)$(i:num))
                           ((real_of_num:num->real)1)))) [103]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,91,90,96,95,94,97;
            {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N)
                               ==> (real_le:real->real->bool)
                                   ((u:real^N)$(i:num))
                                   ((x:real^N)$(i:num)) /\
                                   (real_lt:real->real->bool)
                                   ((x:real^N)$(i:num))
                                   ((real_add:real->real->real)
                                    ((u:real^N)$(i:num))
                                   ((real_of_num:num->real)1)))} INTER
            {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N)
                               ==> (real_le:real->real->bool)
                                   ((v:real^N)$(i:num))
                                   ((x:real^N)$(i:num)) /\
                                   (real_lt:real->real->bool)
                                   ((x:real^N)$(i:num))
                                   ((real_add:real->real->real)
                                    ((v:real^N)$(i:num))
                                   ((real_of_num:num->real)1)))} =
            {} [104]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM]),5,4,3,91,90,96,95,94,103;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DISJOINT]),5,4,3,91,90,96,95,94,104;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,91,90,93;
        !(i:num).
            (1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
            (real_le:real->real->bool) ((real_of_num:num->real)1)
            ((real_abs:real->real)
            ((real_sub:real->real->real) ((u:real^N)$(i:num))
            ((v:real^N)$(i:num))))
            ==> (DISJOINT:(real^N->bool)->(real^N->bool)->bool)
                {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                              (!(i:num).
                                   1 <= (i:num) /\
                                   (i:num) <=
                                   (dimindex:(N->bool)->num) (:N)
                                   ==> (real_le:real->real->bool)
                                       ((u:real^N)$(i:num))
                                       ((x:real^N)$(i:num)) /\
                                       (real_lt:real->real->bool)
                                       ((x:real^N)$(i:num))
                                       ((real_add:real->real->real)
                                        ((u:real^N)$(i:num))
                                       ((real_of_num:num->real)1)))}
                {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                              (!(i:num).
                                   1 <= (i:num) /\
                                   (i:num) <=
                                   (dimindex:(N->bool)->num) (:N)
                                   ==> (real_le:real->real->bool)
                                       ((v:real^N)$(i:num))
                                       ((x:real^N)$(i:num)) /\
                                       (real_lt:real->real->bool)
                                       ((x:real^N)$(i:num))
                                       ((real_add:real->real->real)
                                        ((v:real^N)$(i:num))
                                       ((real_of_num:num->real)1)))} [105]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),5,4,3,91,90,92;
        ~(!(i:num).
              1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) ((u:real^N)$(i:num))
                  ((v:real^N)$(i:num))))
                  ((real_of_num:num->real)1))
        ==> (DISJOINT:(real^N->bool)->(real^N->bool)->bool)
            {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N)
                               ==> (real_le:real->real->bool)
                                   ((u:real^N)$(i:num))
                                   ((x:real^N)$(i:num)) /\
                                   (real_lt:real->real->bool)
                                   ((x:real^N)$(i:num))
                                   ((real_add:real->real->real)
                                    ((u:real^N)$(i:num))
                                   ((real_of_num:num->real)1)))}
            {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N)
                               ==> (real_le:real->real->bool)
                                   ((v:real^N)$(i:num))
                                   ((x:real^N)$(i:num)) /\
                                   (real_lt:real->real->bool)
                                   ((x:real^N)$(i:num))
                                   ((real_add:real->real->real)
                                    ((v:real^N)$(i:num))
                                   ((real_of_num:num->real)1)))} [106]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; LEFT_IMP_EXISTS_THM; NOT_IMP; REAL_NOT_LT]),5,4,3,91,90,105;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CART_EQ; REAL_EQ_INTEGERS]),5,4,3,91,90,106;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),5,4,3,89;
    !(u:real^N).
    (!(i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (integer:real->bool) ((u:real^N)$(i:num)))
    ==> (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
    (\(x:real^N).
       (vector_sub:real^N->real^N->real^N) (x:real^N) (u:real^N))
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (real_le:real->real->bool)
                         ((u:real^N)$(i:num))
                         ((x:real^N)$(i:num)) /\
                         (real_lt:real->real->bool)
                         ((x:real^N)$(i:num))
                         ((real_add:real->real->real)
                          ((u:real^N)$(i:num))
                         ((real_of_num:num->real)1)))} SUBSET
    (closed_interval:(real^N#real^N)list->real^N->bool)
    [(vec:num->real^N) 0,(vec:num->real^N) 1] [107]
    proof
      let u be real^N;
      !(x:real^N).
          (x:real^N) IN (s:real^N->bool) /\
          (!(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                   ((x:real^N)$(i:num)) /\
                   (real_lt:real->real->bool) ((x:real^N)$(i:num))
                   ((real_add:real->real->real) ((u:real^N)$(i:num))
                   ((real_of_num:num->real)1)))
          ==> (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool)
                       ((vec:num->real^N) 0$(i:num))
                       ((vector_sub:real^N->real^N->real^N) (x:real^N)
                        (u:real^N)$
                        (i:num)) /\
                       (real_le:real->real->bool)
                       ((vector_sub:real^N->real^N->real^N) (x:real^N)
                        (u:real^N)$
                        (i:num))
                       ((vec:num->real^N) 1$(i:num))) [108]
      proof
        let x be real^N;
        (x:real^N) IN (s:real^N->bool)
        ==> (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                     ((x:real^N)$(i:num)) /\
                     (real_lt:real->real->bool) ((x:real^N)$(i:num))
                     ((real_add:real->real->real) ((u:real^N)$(i:num))
                     ((real_of_num:num->real)1)))
        ==> (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (real_le:real->real->bool)
                     ((vec:num->real^N) 0$(i:num))
                     ((vector_sub:real^N->real^N->real^N) (x:real^N)
                      (u:real^N)$
                      (i:num)) /\
                     (real_le:real->real->bool)
                     ((vector_sub:real^N->real^N->real^N) (x:real^N)
                      (u:real^N)$
                      (i:num))
                     ((vec:num->real^N) 1$(i:num))) [109]
        proof
          assume (x:real^N) IN (s:real^N->bool) [110];
          !(i:num).
              (1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                   ((x:real^N)$(i:num)) /\
                   (real_lt:real->real->bool) ((x:real^N)$(i:num))
                   ((real_add:real->real->real) ((u:real^N)$(i:num))
                   ((real_of_num:num->real)1)))
              ==> 1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
              ==> (real_le:real->real->bool)
                  ((vec:num->real^N) 0$(i:num))
                  ((vector_sub:real^N->real^N->real^N) (x:real^N)
                   (u:real^N)$
                   (i:num)) /\
                  (real_le:real->real->bool)
                  ((vector_sub:real^N->real^N->real^N) (x:real^N)
                   (u:real^N)$
                   (i:num))
                  ((vec:num->real^N) 1$(i:num)) [111]
          proof
            let i be num;
            (real_le:real->real->bool) ((u:real^N)$(i:num))
            ((x:real^N)$(i:num)) /\
            (real_lt:real->real->bool) ((x:real^N)$(i:num))
            ((real_add:real->real->real) ((u:real^N)$(i:num))
            ((real_of_num:num->real)1))
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) ((x:real^N)$(i:num))
                ((u:real^N)$(i:num))) /\
                (real_le:real->real->bool)
                ((real_sub:real->real->real) ((x:real^N)$(i:num))
                ((u:real^N)$(i:num)))
                ((real_of_num:num->real)1) [112]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,110;
            (1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
             ==> 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)) /\
            ((real_le:real->real->bool) ((u:real^N)$(i:num))
             ((x:real^N)$(i:num)) /\
             (real_lt:real->real->bool) ((x:real^N)$(i:num))
             ((real_add:real->real->real) ((u:real^N)$(i:num))
             ((real_of_num:num->real)1))
             ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                 ((real_sub:real->real->real) ((x:real^N)$(i:num))
                 ((u:real^N)$(i:num))) /\
                 (real_le:real->real->bool)
                 ((real_sub:real->real->real) ((x:real^N)$(i:num))
                 ((u:real^N)$(i:num)))
                 ((real_of_num:num->real)1)) [113]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC []),5,4,3,110,112;
            (1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
             ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                 ((x:real^N)$(i:num)) /\
                 (real_lt:real->real->bool) ((x:real^N)$(i:num))
                 ((real_add:real->real->real) ((u:real^N)$(i:num))
                 ((real_of_num:num->real)1)))
            ==> 1 <= (i:num) /\
                (i:num) <= (dimindex:(N->bool)->num) (:N)
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) ((x:real^N)$(i:num))
                ((u:real^N)$(i:num))) /\
                (real_le:real->real->bool)
                ((real_sub:real->real->real) ((x:real^N)$(i:num))
                ((u:real^N)$(i:num)))
                ((real_of_num:num->real)1) [114]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_IMP),5,4,3,110,113;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [VECTOR_SUB_COMPONENT; VEC_COMPONENT]),5,4,3,110,114;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),5,4,3,110,111;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),5,4,3,109;
      (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
      (\(x:real^N).
           (vector_sub:real^N->real^N->real^N) (x:real^N) (u:real^N))
      {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                    (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N)
                         ==> (real_le:real->real->bool)
                             ((u:real^N)$(i:num))
                             ((x:real^N)$(i:num)) /\
                             (real_lt:real->real->bool)
                             ((x:real^N)$(i:num))
                             ((real_add:real->real->real)
                              ((u:real^N)$(i:num))
                             ((real_of_num:num->real)1)))} SUBSET
      (closed_interval:(real^N#real^N)list->real^N->bool)
      [(vec:num->real^N) 0,(vec:num->real^N) 1] [115]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_INTERVAL]),5,4,3,108;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,4,3,115;
    (FINITE:(real^N->bool)->bool)
    {(u:real^N) | (!(i:num).
             1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
             ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
        ~({(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N)
                             ==> (real_le:real->real->bool)
                                 ((u:real^N)$(i:num))
                                 ((x:real^N)$(i:num)) /\
                                 (real_lt:real->real->bool)
                                 ((x:real^N)$(i:num))
                                 ((real_add:real->real->real)
                                  ((u:real^N)$(i:num))
                                 ((real_of_num:num->real)1)))} =
          {})} /\
    (!(u:real^N).
    (!(i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (integer:real->bool) ((u:real^N)$(i:num)))
    ==> (measurable:(real^N->bool)->bool)
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                 (!(i:num).
                      1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)
                      ==> (real_le:real->real->bool)
                          ((u:real^N)$(i:num))
                          ((x:real^N)$(i:num)) /\
                          (real_lt:real->real->bool)
                          ((x:real^N)$(i:num))
                          ((real_add:real->real->real)
                           ((u:real^N)$(i:num))
                          ((real_of_num:num->real)1)))}) /\
    (s:real^N->bool) SUBSET
    (UNIONS:((real^N->bool)->bool)->real^N->bool)
    ((IMAGE:(real^N->real^N->bool)->(real^N->bool)->(real^N->bool)->bool)
    (\(u:real^N).
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
              (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(i:num))
                       ((real_add:real->real->real)
                        ((u:real^N)$(i:num))
                       ((real_of_num:num->real)1)))})
    {(u:real^N) | !(i:num).
            1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
            ==> (integer:real->bool) ((u:real^N)$(i:num))}) /\
    (!(u:real^N) (v:real^N).
    (!(i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
    (!(i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (integer:real->bool) ((v:real^N)$(i:num))) /\
    ~((u:real^N) = (v:real^N))
    ==> (DISJOINT:(real^N->bool)->(real^N->bool)->bool)
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                 (!(i:num).
                      1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)
                      ==> (real_le:real->real->bool)
                          ((u:real^N)$(i:num))
                          ((x:real^N)$(i:num)) /\
                          (real_lt:real->real->bool)
                          ((x:real^N)$(i:num))
                          ((real_add:real->real->real)
                           ((u:real^N)$(i:num))
                          ((real_of_num:num->real)1)))}
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                 (!(i:num).
                      1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)
                      ==> (real_le:real->real->bool)
                          ((v:real^N)$(i:num))
                          ((x:real^N)$(i:num)) /\
                          (real_lt:real->real->bool)
                          ((x:real^N)$(i:num))
                          ((real_add:real->real->real)
                           ((v:real^N)$(i:num))
                          ((real_of_num:num->real)1)))}) /\
    (!(u:real^N).
    (!(i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (integer:real->bool) ((u:real^N)$(i:num)))
    ==> (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
    (\(x:real^N).
        (vector_sub:real^N->real^N->real^N) (x:real^N) (u:real^N))
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                 (!(i:num).
                      1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)
                      ==> (real_le:real->real->bool)
                          ((u:real^N)$(i:num))
                          ((x:real^N)$(i:num)) /\
                          (real_lt:real->real->bool)
                          ((x:real^N)$(i:num))
                          ((real_add:real->real->real)
                           ((u:real^N)$(i:num))
                          ((real_of_num:num->real)1)))} SUBSET
    (closed_interval:(real^N#real^N)list->real^N->bool)
    [(vec:num->real^N) 0,(vec:num->real^N) 1]) [116]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 5 (REPEAT CONJ_TAC),5,4,3,40,41,87,88,107;
    !(u:real^N) (v:real^N).
    (!(i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
    (!(i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (integer:real->bool) ((v:real^N)$(i:num))) /\
    ~((u:real^N) = (v:real^N)) /\
    (?(x:real^N).
    (x:real^N) IN
    (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
    (\(x:real^N).
        (vector_sub:real^N->real^N->real^N) (x:real^N) (u:real^N))
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                 (!(i:num).
                      1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)
                      ==> (real_le:real->real->bool)
                          ((u:real^N)$(i:num))
                          ((x:real^N)$(i:num)) /\
                          (real_lt:real->real->bool)
                          ((x:real^N)$(i:num))
                          ((real_add:real->real->real)
                           ((u:real^N)$(i:num))
                          ((real_of_num:num->real)1)))} INTER
    (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
    (\(x:real^N).
        (vector_sub:real^N->real^N->real^N) (x:real^N) (v:real^N))
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                 (!(i:num).
                      1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)
                      ==> (real_le:real->real->bool)
                          ((v:real^N)$(i:num))
                          ((x:real^N)$(i:num)) /\
                          (real_lt:real->real->bool)
                          ((x:real^N)$(i:num))
                          ((real_add:real->real->real)
                           ((v:real^N)$(i:num))
                          ((real_of_num:num->real)1)))})
    ==> (?(x:real^N) (y:real^N).
       (x:real^N) IN (s:real^N->bool) /\
       (y:real^N) IN (s:real^N->bool) /\
       ~((x:real^N) = (y:real^N)) /\
       (!(i:num).
            1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
            ==> (integer:real->bool)
                ((real_sub:real->real->real) ((x:real^N)$(i:num))
                ((y:real^N)$(i:num))))) [117]
    proof
      let u v be real^N;
      ~((u:real^N) = (v:real^N))
      ==> (!(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (integer:real->bool) ((v:real^N)$(i:num)))
      ==> (!(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (integer:real->bool) ((u:real^N)$(i:num)))
      ==> (?(x:real^N).
               (x:real^N) IN
               {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                             (!(i:num).
                                  1 <= (i:num) /\
                                  (i:num) <=
                                  (dimindex:(N->bool)->num) (:N)
                                  ==> (real_le:real->real->bool)
                                      ((u:real^N)$(i:num))
                                      ((x:real^N)$(i:num)) /\
                                      (real_lt:real->real->bool)
                                      ((x:real^N)$(i:num))
                                      ((real_add:real->real->real)
                                       ((u:real^N)$(i:num))
                                      ((real_of_num:num->real)1)))} /\
               (vector_sub:real^N->real^N->real^N) (x:real^N)
               (u:real^N) IN
               (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
               (\(x:real^N).
                    (vector_sub:real^N->real^N->real^N) (x:real^N)
                    (v:real^N))
               {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                             (!(i:num).
                                  1 <= (i:num) /\
                                  (i:num) <=
                                  (dimindex:(N->bool)->num) (:N)
                                  ==> (real_le:real->real->bool)
                                      ((v:real^N)$(i:num))
                                      ((x:real^N)$(i:num)) /\
                                      (real_lt:real->real->bool)
                                      ((x:real^N)$(i:num))
                                      ((real_add:real->real->real)
                                       ((v:real^N)$(i:num))
                                      ((real_of_num:num->real)1)))})
      ==> (?(x:real^N) (y:real^N).
               (x:real^N) IN (s:real^N->bool) /\
               (y:real^N) IN (s:real^N->bool) /\
               ~((x:real^N) = (y:real^N)) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (integer:real->bool)
                        ((real_sub:real->real->real)
                         ((x:real^N)$(i:num))
                        ((y:real^N)$(i:num))))) [118]
      proof
        assume ~((u:real^N) = (v:real^N)) [119];
        assume !(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (integer:real->bool) ((v:real^N)$(i:num)) [120];
        assume !(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (integer:real->bool) ((u:real^N)$(i:num)) [121];
        !(x:real^N).
            (x:real^N) IN
            {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N)
                               ==> (real_le:real->real->bool)
                                   ((u:real^N)$(i:num))
                                   ((x:real^N)$(i:num)) /\
                                   (real_lt:real->real->bool)
                                   ((x:real^N)$(i:num))
                                   ((real_add:real->real->real)
                                    ((u:real^N)$(i:num))
                                   ((real_of_num:num->real)1)))} /\
            (vector_sub:real^N->real^N->real^N) (x:real^N) (u:real^N) IN
            (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
            (\(x:real^N).
                 (vector_sub:real^N->real^N->real^N) (x:real^N)
                 (v:real^N))
            {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N)
                               ==> (real_le:real->real->bool)
                                   ((v:real^N)$(i:num))
                                   ((x:real^N)$(i:num)) /\
                                   (real_lt:real->real->bool)
                                   ((x:real^N)$(i:num))
                                   ((real_add:real->real->real)
                                    ((v:real^N)$(i:num))
                                   ((real_of_num:num->real)1)))}
            ==> (?(y:real^N).
                     (x:real^N) IN (s:real^N->bool) /\
                     (y:real^N) IN (s:real^N->bool) /\
                     ~((x:real^N) = (y:real^N)) /\
                     (!(i:num).
                          1 <= (i:num) /\
                          (i:num) <= (dimindex:(N->bool)->num) (:N)
                          ==> (integer:real->bool)
                              ((real_sub:real->real->real)
                               ((x:real^N)$(i:num))
                              ((y:real^N)$(i:num))))) [122]
        proof
          let x be real^N;
          (!(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (real_le:real->real->bool) ((v:real^N)$(i:num))
                   ((vector_add:real^N->real^N->real^N) (x:real^N)
                    ((vector_sub:real^N->real^N->real^N) (v:real^N)
                    (u:real^N))$
                    (i:num)) /\
                   (real_lt:real->real->bool)
                   ((vector_add:real^N->real^N->real^N) (x:real^N)
                    ((vector_sub:real^N->real^N->real^N) (v:real^N)
                    (u:real^N))$
                    (i:num))
                   ((real_add:real->real->real) ((v:real^N)$(i:num))
                   ((real_of_num:num->real)1)))
          ==> (vector_add:real^N->real^N->real^N) (x:real^N)
              ((vector_sub:real^N->real^N->real^N) (v:real^N)
              (u:real^N)) IN
              (s:real^N->bool)
          ==> (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(i:num))
                       ((real_add:real->real->real)
                        ((u:real^N)$(i:num))
                       ((real_of_num:num->real)1)))
          ==> (x:real^N) IN (s:real^N->bool)
          ==> (?(y:real^N).
                   (x:real^N) IN (s:real^N->bool) /\
                   (y:real^N) IN (s:real^N->bool) /\
                   ~((x:real^N) = (y:real^N)) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (integer:real->bool)
                            ((real_sub:real->real->real)
                             ((x:real^N)$(i:num))
                            ((y:real^N)$(i:num))))) [123]
          proof
            assume !(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N)
                       ==> (real_le:real->real->bool)
                           ((v:real^N)$(i:num))
                           ((vector_add:real^N->real^N->real^N)
                            (x:real^N)
                            ((vector_sub:real^N->real^N->real^N)
                             (v:real^N)
                            (u:real^N))$
                            (i:num)) /\
                           (real_lt:real->real->bool)
                           ((vector_add:real^N->real^N->real^N)
                            (x:real^N)
                            ((vector_sub:real^N->real^N->real^N)
                             (v:real^N)
                            (u:real^N))$
                            (i:num))
                           ((real_add:real->real->real)
                            ((v:real^N)$(i:num))
                           ((real_of_num:num->real)1)) [124];
            assume (vector_add:real^N->real^N->real^N) (x:real^N)
                   ((vector_sub:real^N->real^N->real^N) (v:real^N)
                   (u:real^N)) IN
                   (s:real^N->bool) [125];
            assume !(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N)
                       ==> (real_le:real->real->bool)
                           ((u:real^N)$(i:num))
                           ((x:real^N)$(i:num)) /\
                           (real_lt:real->real->bool)
                           ((x:real^N)$(i:num))
                           ((real_add:real->real->real)
                            ((u:real^N)$(i:num))
                           ((real_of_num:num->real)1)) [126];
            assume (x:real^N) IN (s:real^N->bool) [127];
            !(i:num).
                1 <= (i:num) /\
                (i:num) <= (dimindex:(N->bool)->num) (:N)
                ==> (integer:real->bool)
                    ((real_sub:real->real->real) ((x:real^N)$(i:num))
                    ((real_add:real->real->real) ((x:real^N)$(i:num))
                    ((real_sub:real->real->real) ((v:real^N)$(i:num))
                    ((u:real^N)$(i:num))))) [128]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_ARITH (parse_term "x - (x + v - u):real = u - v"); INTEGER_CLOSED]),5,4,3,121,120,119,127,126,125,124;
            !(i:num).
                1 <= (i:num) /\
                (i:num) <= (dimindex:(N->bool)->num) (:N)
                ==> (integer:real->bool)
                    ((real_sub:real->real->real) ((x:real^N)$(i:num))
                    ((vector_add:real^N->real^N->real^N) (x:real^N)
                     ((vector_sub:real^N->real^N->real^N) (v:real^N)
                     (u:real^N))$
                     (i:num))) [129]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [VECTOR_SUB_COMPONENT; VECTOR_ADD_COMPONENT]),5,4,3,121,120,119,127,126,125,124,128;
            (x:real^N) IN (s:real^N->bool) /\
            (vector_add:real^N->real^N->real^N) (x:real^N)
            ((vector_sub:real^N->real^N->real^N) (v:real^N) (u:real^N)) IN
            (s:real^N->bool) /\
            ~((x:real^N) =
              (vector_add:real^N->real^N->real^N) (x:real^N)
              ((vector_sub:real^N->real^N->real^N) (v:real^N)
              (u:real^N))) /\
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (integer:real->bool)
                     ((real_sub:real->real->real) ((x:real^N)$(i:num))
                     ((vector_add:real^N->real^N->real^N) (x:real^N)
                      ((vector_sub:real^N->real^N->real^N) (v:real^N)
                      (u:real^N))$
                      (i:num)))) [130]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [VECTOR_ARITH (parse_term "x = x + (v - u) <=> v:real^N = u")]),5,4,3,121,120,119,127,126,125,124,129;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x + (v - u):real^N")),5,4,3,121,120,119,127,126,125,124,130;
          ((x:real^N) IN (s:real^N->bool) /\
           (!(i:num).
                1 <= (i:num) /\
                (i:num) <= (dimindex:(N->bool)->num) (:N)
                ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                    ((x:real^N)$(i:num)) /\
                    (real_lt:real->real->bool) ((x:real^N)$(i:num))
                    ((real_add:real->real->real) ((u:real^N)$(i:num))
                    ((real_of_num:num->real)1)))) /\
          (vector_add:real^N->real^N->real^N) (x:real^N)
          ((vector_sub:real^N->real^N->real^N) (v:real^N) (u:real^N)) IN
          (s:real^N->bool) /\
          (!(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N)
               ==> (real_le:real->real->bool) ((v:real^N)$(i:num))
                   ((vector_add:real^N->real^N->real^N) (x:real^N)
                    ((vector_sub:real^N->real^N->real^N) (v:real^N)
                    (u:real^N))$
                    (i:num)) /\
                   (real_lt:real->real->bool)
                   ((vector_add:real^N->real^N->real^N) (x:real^N)
                    ((vector_sub:real^N->real^N->real^N) (v:real^N)
                    (u:real^N))$
                    (i:num))
                   ((real_add:real->real->real) ((v:real^N)$(i:num))
                   ((real_of_num:num->real)1)))
          ==> (?(y:real^N).
                   (x:real^N) IN (s:real^N->bool) /\
                   (y:real^N) IN (s:real^N->bool) /\
                   ~((x:real^N) = (y:real^N)) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (integer:real->bool)
                            ((real_sub:real->real->real)
                             ((x:real^N)$(i:num))
                            ((y:real^N)$(i:num))))) [131]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,121,120,119,123;
          ((x:real^N) IN (s:real^N->bool) /\
           (!(i:num).
                1 <= (i:num) /\
                (i:num) <= (dimindex:(N->bool)->num) (:N)
                ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                    ((x:real^N)$(i:num)) /\
                    (real_lt:real->real->bool) ((x:real^N)$(i:num))
                    ((real_add:real->real->real) ((u:real^N)$(i:num))
                    ((real_of_num:num->real)1)))) /\
          (?(x':real^N).
               (vector_add:real^N->real^N->real^N) (x:real^N)
               ((vector_sub:real^N->real^N->real^N) (v:real^N)
               (u:real^N)) =
               (x':real^N) /\
               (x':real^N) IN (s:real^N->bool) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (real_le:real->real->bool) ((v:real^N)$(i:num))
                        ((x':real^N)$(i:num)) /\
                        (real_lt:real->real->bool)
                        ((x':real^N)$(i:num))
                        ((real_add:real->real->real)
                         ((v:real^N)$(i:num))
                        ((real_of_num:num->real)1))))
          ==> (?(y:real^N).
                   (x:real^N) IN (s:real^N->bool) /\
                   (y:real^N) IN (s:real^N->bool) /\
                   ~((x:real^N) = (y:real^N)) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (integer:real->bool)
                            ((real_sub:real->real->real)
                             ((x:real^N)$(i:num))
                            ((y:real^N)$(i:num))))) [132]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1]),5,4,3,121,120,119,131;
          ((x:real^N) IN (s:real^N->bool) /\
           (!(i:num).
                1 <= (i:num) /\
                (i:num) <= (dimindex:(N->bool)->num) (:N)
                ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                    ((x:real^N)$(i:num)) /\
                    (real_lt:real->real->bool) ((x:real^N)$(i:num))
                    ((real_add:real->real->real) ((u:real^N)$(i:num))
                    ((real_of_num:num->real)1)))) /\
          (?(x':real^N).
               (vector_sub:real^N->real^N->real^N) (x:real^N)
               (u:real^N) =
               (vector_sub:real^N->real^N->real^N) (x':real^N)
               (v:real^N) /\
               (x':real^N) IN (s:real^N->bool) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (real_le:real->real->bool) ((v:real^N)$(i:num))
                        ((x':real^N)$(i:num)) /\
                        (real_lt:real->real->bool)
                        ((x':real^N)$(i:num))
                        ((real_add:real->real->real)
                         ((v:real^N)$(i:num))
                        ((real_of_num:num->real)1))))
          ==> (?(y:real^N).
                   (x:real^N) IN (s:real^N->bool) /\
                   (y:real^N) IN (s:real^N->bool) /\
                   ~((x:real^N) = (y:real^N)) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (integer:real->bool)
                            ((real_sub:real->real->real)
                             ((x:real^N)$(i:num))
                            ((y:real^N)$(i:num))))) [133]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH (parse_term "x - u:real^N = y - v <=> x + (v - u) = y")]),5,4,3,121,120,119,132;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_ELIM_THM]),5,4,3,121,120,119,133;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,4,3,121,120,119,122;
      (!(i:num).
           1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
           ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
      (!(i:num).
           1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
           ==> (integer:real->bool) ((v:real^N)$(i:num))) /\
      ~((u:real^N) = (v:real^N)) /\
      (?(x:real^N).
           (x:real^N) IN
           {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                         (!(i:num).
                              1 <= (i:num) /\
                              (i:num) <= (dimindex:(N->bool)->num) (:N)
                              ==> (real_le:real->real->bool)
                                  ((u:real^N)$(i:num))
                                  ((x:real^N)$(i:num)) /\
                                  (real_lt:real->real->bool)
                                  ((x:real^N)$(i:num))
                                  ((real_add:real->real->real)
                                   ((u:real^N)$(i:num))
                                  ((real_of_num:num->real)1)))} /\
           (vector_sub:real^N->real^N->real^N) (x:real^N) (u:real^N) IN
           (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
           (\(x:real^N).
                (vector_sub:real^N->real^N->real^N) (x:real^N)
                (v:real^N))
           {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                         (!(i:num).
                              1 <= (i:num) /\
                              (i:num) <= (dimindex:(N->bool)->num) (:N)
                              ==> (real_le:real->real->bool)
                                  ((v:real^N)$(i:num))
                                  ((x:real^N)$(i:num)) /\
                                  (real_lt:real->real->bool)
                                  ((x:real^N)$(i:num))
                                  ((real_add:real->real->real)
                                   ((v:real^N)$(i:num))
                                  ((real_of_num:num->real)1)))})
      ==> (?(x:real^N) (y:real^N).
               (x:real^N) IN (s:real^N->bool) /\
               (y:real^N) IN (s:real^N->bool) /\
               ~((x:real^N) = (y:real^N)) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (integer:real->bool)
                        ((real_sub:real->real->real)
                         ((x:real^N)$(i:num))
                        ((y:real^N)$(i:num))))) [134]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),5,4,3,118;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXISTS_IN_IMAGE; IN_INTER]),5,4,3,134;
    (?(u:real^N) (v:real^N).
    (!(i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
    (!(i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (integer:real->bool) ((v:real^N)$(i:num))) /\
    ~((u:real^N) = (v:real^N)) /\
    ~(DISJOINT:(real^N->bool)->(real^N->bool)->bool)
    ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
    (\(x:real^N).
      (vector_sub:real^N->real^N->real^N) (x:real^N) (u:real^N))
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
              (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(i:num))
                       ((real_add:real->real->real)
                        ((u:real^N)$(i:num))
                       ((real_of_num:num->real)1)))})
    ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
    (\(x:real^N).
      (vector_sub:real^N->real^N->real^N) (x:real^N) (v:real^N))
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
              (!(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N)
                   ==> (real_le:real->real->bool) ((v:real^N)$(i:num))
                       ((x:real^N)$(i:num)) /\
                       (real_lt:real->real->bool) ((x:real^N)$(i:num))
                       ((real_add:real->real->real)
                        ((v:real^N)$(i:num))
                       ((real_of_num:num->real)1)))}))
    ==> (?(x:real^N) (y:real^N).
    (x:real^N) IN (s:real^N->bool) /\
    (y:real^N) IN (s:real^N->bool) /\
    ~((x:real^N) = (y:real^N)) /\
    (!(i:num).
        1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
        ==> (integer:real->bool)
            ((real_sub:real->real->real) ((x:real^N)$(i:num))
            ((y:real^N)$(i:num))))) [135]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [DISJOINT; GSYM MEMBER_NOT_EMPTY; LEFT_IMP_EXISTS_THM]),5,4,3,117;
    ((FINITE:(real^N->bool)->bool)
    {(u:real^N) | (!(i:num).
              1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
              ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
         ~({(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                         (!(i:num).
                              1 <= (i:num) /\
                              (i:num) <= (dimindex:(N->bool)->num) (:N)
                              ==> (real_le:real->real->bool)
                                  ((u:real^N)$(i:num))
                                  ((x:real^N)$(i:num)) /\
                                  (real_lt:real->real->bool)
                                  ((x:real^N)$(i:num))
                                  ((real_add:real->real->real)
                                   ((u:real^N)$(i:num))
                                  ((real_of_num:num->real)1)))} =
           {})} /\
    (!(u:real^N).
    (!(i:num).
     1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
     ==> (integer:real->bool) ((u:real^N)$(i:num)))
    ==> (measurable:(real^N->bool)->bool)
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                  (!(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N)
                       ==> (real_le:real->real->bool)
                           ((u:real^N)$(i:num))
                           ((x:real^N)$(i:num)) /\
                           (real_lt:real->real->bool)
                           ((x:real^N)$(i:num))
                           ((real_add:real->real->real)
                            ((u:real^N)$(i:num))
                           ((real_of_num:num->real)1)))}) /\
    (s:real^N->bool) SUBSET
    (UNIONS:((real^N->bool)->bool)->real^N->bool)
    ((IMAGE:(real^N->real^N->bool)->(real^N->bool)->(real^N->bool)->bool)
    (\(u:real^N).
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                        ((x:real^N)$(i:num)) /\
                        (real_lt:real->real->bool) ((x:real^N)$(i:num))
                        ((real_add:real->real->real)
                         ((u:real^N)$(i:num))
                        ((real_of_num:num->real)1)))})
    {(u:real^N) | !(i:num).
             1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
             ==> (integer:real->bool) ((u:real^N)$(i:num))}) /\
    (!(u:real^N) (v:real^N).
    (!(i:num).
     1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
     ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
    (!(i:num).
     1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
     ==> (integer:real->bool) ((v:real^N)$(i:num))) /\
    ~((u:real^N) = (v:real^N))
    ==> (DISJOINT:(real^N->bool)->(real^N->bool)->bool)
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                  (!(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N)
                       ==> (real_le:real->real->bool)
                           ((u:real^N)$(i:num))
                           ((x:real^N)$(i:num)) /\
                           (real_lt:real->real->bool)
                           ((x:real^N)$(i:num))
                           ((real_add:real->real->real)
                            ((u:real^N)$(i:num))
                           ((real_of_num:num->real)1)))}
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                  (!(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N)
                       ==> (real_le:real->real->bool)
                           ((v:real^N)$(i:num))
                           ((x:real^N)$(i:num)) /\
                           (real_lt:real->real->bool)
                           ((x:real^N)$(i:num))
                           ((real_add:real->real->real)
                            ((v:real^N)$(i:num))
                           ((real_of_num:num->real)1)))}) /\
    (!(u:real^N).
    (!(i:num).
     1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
     ==> (integer:real->bool) ((u:real^N)$(i:num)))
    ==> (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
    (\(x:real^N).
         (vector_sub:real^N->real^N->real^N) (x:real^N) (u:real^N))
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                  (!(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N)
                       ==> (real_le:real->real->bool)
                           ((u:real^N)$(i:num))
                           ((x:real^N)$(i:num)) /\
                           (real_lt:real->real->bool)
                           ((x:real^N)$(i:num))
                           ((real_add:real->real->real)
                            ((u:real^N)$(i:num))
                           ((real_of_num:num->real)1)))} SUBSET
    (closed_interval:(real^N#real^N)list->real^N->bool)
    [(vec:num->real^N) 0,(vec:num->real^N) 1])
    ==> (?(u:real^N) (v:real^N).
    (!(i:num).
         1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
         ==> (integer:real->bool) ((u:real^N)$(i:num))) /\
    (!(i:num).
         1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
         ==> (integer:real->bool) ((v:real^N)$(i:num))) /\
    ~((u:real^N) = (v:real^N)) /\
    ~(DISJOINT:(real^N->bool)->(real^N->bool)->bool)
     ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
      (\(x:real^N).
           (vector_sub:real^N->real^N->real^N) (x:real^N) (u:real^N))
     {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (real_le:real->real->bool)
                            ((u:real^N)$(i:num))
                            ((x:real^N)$(i:num)) /\
                            (real_lt:real->real->bool)
                            ((x:real^N)$(i:num))
                            ((real_add:real->real->real)
                             ((u:real^N)$(i:num))
                            ((real_of_num:num->real)1)))})
     ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
      (\(x:real^N).
           (vector_sub:real^N->real^N->real^N) (x:real^N) (v:real^N))
     {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (real_le:real->real->bool)
                            ((v:real^N)$(i:num))
                            ((x:real^N)$(i:num)) /\
                            (real_lt:real->real->bool)
                            ((x:real^N)$(i:num))
                            ((real_add:real->real->real)
                             ((v:real^N)$(i:num))
                            ((real_of_num:num->real)1)))})))
    ==> (?(x:real^N) (y:real^N).
    (x:real^N) IN (s:real^N->bool) /\
    (y:real^N) IN (s:real^N->bool) /\
    ~((x:real^N) = (y:real^N)) /\
    (!(i:num).
        1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
        ==> (integer:real->bool)
            ((real_sub:real->real->real) ((x:real^N)$(i:num))
            ((y:real^N)$(i:num))))) [136]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),5,4,3,116,135;
    ((FINITE:(real^N->bool)->bool)
    {(u:real^N) | (u:real^N) IN
         {(u:real^N) | !(i:num).
                           1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N)
                           ==> (integer:real->bool)
                               ((u:real^N)$(i:num))} /\
         ~((\(u:real^N).
                {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                              (!(i:num).
                                   1 <= (i:num) /\
                                   (i:num) <=
                                   (dimindex:(N->bool)->num) (:N)
                                   ==> (real_le:real->real->bool)
                                       ((u:real^N)$(i:num))
                                       ((x:real^N)$(i:num)) /\
                                       (real_lt:real->real->bool)
                                       ((x:real^N)$(i:num))
                                       ((real_add:real->real->real)
                                        ((u:real^N)$(i:num))
                                       ((real_of_num:num->real)1)))})
           (u:real^N) =
           {})} /\
    (measurable:(real^N->bool)->bool) (s:real^N->bool) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)1)
    ((measure:(real^N->bool)->real) (s:real^N->bool)) /\
    (!(u:real^N).
    (u:real^N) IN
    {(u:real^N) | !(i:num).
                  1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (integer:real->bool) ((u:real^N)$(i:num))}
    ==> (measurable:(real^N->bool)->bool)
    ((\(u:real^N).
          {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N)
                             ==> (real_le:real->real->bool)
                                 ((u:real^N)$(i:num))
                                 ((x:real^N)$(i:num)) /\
                                 (real_lt:real->real->bool)
                                 ((x:real^N)$(i:num))
                                 ((real_add:real->real->real)
                                  ((u:real^N)$(i:num))
                                 ((real_of_num:num->real)1)))})
    (u:real^N))) /\
    (s:real^N->bool) SUBSET
    (UNIONS:((real^N->bool)->bool)->real^N->bool)
    ((IMAGE:(real^N->real^N->bool)->(real^N->bool)->(real^N->bool)->bool)
    (\(u:real^N).
    {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (real_le:real->real->bool) ((u:real^N)$(i:num))
                        ((x:real^N)$(i:num)) /\
                        (real_lt:real->real->bool) ((x:real^N)$(i:num))
                        ((real_add:real->real->real)
                         ((u:real^N)$(i:num))
                        ((real_of_num:num->real)1)))})
    {(u:real^N) | !(i:num).
             1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
             ==> (integer:real->bool) ((u:real^N)$(i:num))}) /\
    (!(u:real^N) (v:real^N).
    (u:real^N) IN
    {(u:real^N) | !(i:num).
                  1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (integer:real->bool) ((u:real^N)$(i:num))} /\
    (v:real^N) IN
    {(u:real^N) | !(i:num).
                  1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (integer:real->bool) ((u:real^N)$(i:num))} /\
    ~((u:real^N) = (v:real^N))
    ==> (DISJOINT:(real^N->bool)->(real^N->bool)->bool)
    ((\(u:real^N).
          {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N)
                             ==> (real_le:real->real->bool)
                                 ((u:real^N)$(i:num))
                                 ((x:real^N)$(i:num)) /\
                                 (real_lt:real->real->bool)
                                 ((x:real^N)$(i:num))
                                 ((real_add:real->real->real)
                                  ((u:real^N)$(i:num))
                                 ((real_of_num:num->real)1)))})
    (u:real^N))
    ((\(u:real^N).
          {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N)
                             ==> (real_le:real->real->bool)
                                 ((u:real^N)$(i:num))
                                 ((x:real^N)$(i:num)) /\
                                 (real_lt:real->real->bool)
                                 ((x:real^N)$(i:num))
                                 ((real_add:real->real->real)
                                  ((u:real^N)$(i:num))
                                 ((real_of_num:num->real)1)))})
    (v:real^N))) /\
    (!(u:real^N).
    (u:real^N) IN
    {(u:real^N) | !(i:num).
                  1 <= (i:num) /\
                  (i:num) <= (dimindex:(N->bool)->num) (:N)
                  ==> (integer:real->bool) ((u:real^N)$(i:num))}
    ==> (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
    (\(x:real^N).
         (vector_sub:real^N->real^N->real^N) (x:real^N) (u:real^N))
    ((\(u:real^N).
          {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N)
                             ==> (real_le:real->real->bool)
                                 ((u:real^N)$(i:num))
                                 ((x:real^N)$(i:num)) /\
                                 (real_lt:real->real->bool)
                                 ((x:real^N)$(i:num))
                                 ((real_add:real->real->real)
                                  ((u:real^N)$(i:num))
                                 ((real_of_num:num->real)1)))})
    (u:real^N)) SUBSET
    (closed_interval:(real^N#real^N)list->real^N->bool)
    [(vec:num->real^N) 0,(vec:num->real^N) 1])
    ==> (?(u:real^N) (v:real^N).
    (u:real^N) IN
    {(u:real^N) | !(i:num).
                      1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)
                      ==> (integer:real->bool) ((u:real^N)$(i:num))} /\
    (v:real^N) IN
    {(u:real^N) | !(i:num).
                      1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)
                      ==> (integer:real->bool) ((u:real^N)$(i:num))} /\
    ~((u:real^N) = (v:real^N)) /\
    ~(DISJOINT:(real^N->bool)->(real^N->bool)->bool)
     ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
      (\(x:real^N).
           (vector_sub:real^N->real^N->real^N) (x:real^N) (u:real^N))
     ((\(u:real^N).
           {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                         (!(i:num).
                              1 <= (i:num) /\
                              (i:num) <= (dimindex:(N->bool)->num) (:N)
                              ==> (real_le:real->real->bool)
                                  ((u:real^N)$(i:num))
                                  ((x:real^N)$(i:num)) /\
                                  (real_lt:real->real->bool)
                                  ((x:real^N)$(i:num))
                                  ((real_add:real->real->real)
                                   ((u:real^N)$(i:num))
                                  ((real_of_num:num->real)1)))})
     (u:real^N)))
     ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
      (\(x:real^N).
           (vector_sub:real^N->real^N->real^N) (x:real^N) (v:real^N))
     ((\(u:real^N).
           {(x:real^N) | (x:real^N) IN (s:real^N->bool) /\
                         (!(i:num).
                              1 <= (i:num) /\
                              (i:num) <= (dimindex:(N->bool)->num) (:N)
                              ==> (real_le:real->real->bool)
                                  ((u:real^N)$(i:num))
                                  ((x:real^N)$(i:num)) /\
                                  (real_lt:real->real->bool)
                                  ((x:real^N)$(i:num))
                                  ((real_add:real->real->real)
                                   ((u:real^N)$(i:num))
                                  ((real_of_num:num->real)1)))})
     (v:real^N)))))
    ==> (?(x:real^N) (y:real^N).
    (x:real^N) IN (s:real^N->bool) /\
    (y:real^N) IN (s:real^N->bool) /\
    ~((x:real^N) = (y:real^N)) /\
    (!(i:num).
        1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
        ==> (integer:real->bool)
            ((real_sub:real->real->real) ((x:real^N)$(i:num))
            ((y:real^N)$(i:num))))) [137]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM])),5,4,3,136;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term
        "{ u:real^N | !i. 1 <= i /\\ i <= dimindex(:N)\n                                   ==> integer(u$i) }";
     parse_term
       "\\u. {x | (x:real^N) IN s /\\\n                           !i. 1 <= i /\\ i <= dimindex(:N)\n                               ==> (u:real^N)$i <= x$i /\\ x$i < u$i + &1 }";
     parse_term "s:real^N->bool"] LEMMA)),5,4,3,137;
  !(s:real^N->bool).
      (bounded:(real^N->bool)->bool) (s:real^N->bool) /\
      (measurable:(real^N->bool)->bool) (s:real^N->bool) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)1)
      ((measure:(real^N->bool)->real) (s:real^N->bool))
      ==> (?(x:real^N) (y:real^N).
               (x:real^N) IN (s:real^N->bool) /\
               (y:real^N) IN (s:real^N->bool) /\
               ~((x:real^N) = (y:real^N)) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (integer:real->bool)
                        ((real_sub:real->real->real)
                         ((x:real^N)$(i:num))
                        ((y:real^N)$(i:num))))) [138]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (!(s:real^N->bool).
       (bounded:(real^N->bool)->bool) (s:real^N->bool) /\
       (measurable:(real^N->bool)->bool) (s:real^N->bool) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)1)
       ((measure:(real^N->bool)->real) (s:real^N->bool))
       ==> (?(x:real^N) (y:real^N).
                (x:real^N) IN (s:real^N->bool) /\
                (y:real^N) IN (s:real^N->bool) /\
                ~((x:real^N) = (y:real^N)) /\
                (!(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (integer:real->bool)
                         ((real_sub:real->real->real)
                          ((x:real^N)$(i:num))
                         ((y:real^N)$(i:num))))))
  ==> (!(s:real^N->bool).
           (measurable:(real^N->bool)->bool) (s:real^N->bool) /\
           (real_lt:real->real->bool) ((real_of_num:num->real)1)
           ((measure:(real^N->bool)->real) (s:real^N->bool))
           ==> (?(x:real^N) (y:real^N).
                    (x:real^N) IN (s:real^N->bool) /\
                    (y:real^N) IN (s:real^N->bool) /\
                    ~((x:real^N) = (y:real^N)) /\
                    (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N)
                         ==> (integer:real->bool)
                             ((real_sub:real->real->real)
                              ((x:real^N)$(i:num))
                             ((y:real^N)$(i:num)))))) [139]
  proof
    assume !(s:real^N->bool).
               (bounded:(real^N->bool)->bool) (s:real^N->bool) /\
               (measurable:(real^N->bool)->bool) (s:real^N->bool) /\
               (real_lt:real->real->bool) ((real_of_num:num->real)1)
               ((measure:(real^N->bool)->real) (s:real^N->bool))
               ==> (?(x:real^N) (y:real^N).
                        (x:real^N) IN (s:real^N->bool) /\
                        (y:real^N) IN (s:real^N->bool) /\
                        ~((x:real^N) = (y:real^N)) /\
                        (!(i:num).
                             1 <= (i:num) /\
                             (i:num) <= (dimindex:(N->bool)->num) (:N)
                             ==> (integer:real->bool)
                                 ((real_sub:real->real->real)
                                  ((x:real^N)$(i:num))
                                 ((y:real^N)$(i:num))))) [140];
    !(s:real^N->bool).
    (real_lt:real->real->bool) ((real_of_num:num->real)1)
    ((measure:(real^N->bool)->real) (s:real^N->bool))
    ==> (measurable:(real^N->bool)->bool) (s:real^N->bool)
    ==> (?(x:real^N) (y:real^N).
       (x:real^N) IN (s:real^N->bool) /\
       (y:real^N) IN (s:real^N->bool) /\
       ~((x:real^N) = (y:real^N)) /\
       (!(i:num).
            1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
            ==> (integer:real->bool)
                ((real_sub:real->real->real) ((x:real^N)$(i:num))
                ((y:real^N)$(i:num))))) [141]
    proof
      let s be real^N->bool;
      assume (real_lt:real->real->bool) ((real_of_num:num->real)1)
             ((measure:(real^N->bool)->real) (s:real^N->bool)) [142];
      assume (measurable:(real^N->bool)->bool) (s:real^N->bool) [143];
      !(c:real^N->bool).
          (compact:(real^N->bool)->bool) (c:real^N->bool) /\
          (c:real^N->bool) SUBSET (s:real^N->bool) /\
          (measurable:(real^N->bool)->bool) (c:real^N->bool) /\
          (real_lt:real->real->bool)
          ((measure:(real^N->bool)->real) (s:real^N->bool))
          ((real_add:real->real->real)
           ((measure:(real^N->bool)->real) (c:real^N->bool))
          ((real_sub:real->real->real)
           ((measure:(real^N->bool)->real) (s:real^N->bool))
          ((real_of_num:num->real)1)))
          ==> (?(x:real^N) (y:real^N).
                   (x:real^N) IN (s:real^N->bool) /\
                   (y:real^N) IN (s:real^N->bool) /\
                   ~((x:real^N) = (y:real^N)) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (integer:real->bool)
                            ((real_sub:real->real->real)
                             ((x:real^N)$(i:num))
                            ((y:real^N)$(i:num))))) [144]
      proof
        let c be real^N->bool;
        (real_lt:real->real->bool)
        ((measure:(real^N->bool)->real) (s:real^N->bool))
        ((real_add:real->real->real)
         ((measure:(real^N->bool)->real) (c:real^N->bool))
        ((real_sub:real->real->real)
         ((measure:(real^N->bool)->real) (s:real^N->bool))
        ((real_of_num:num->real)1)))
        ==> (measurable:(real^N->bool)->bool) (c:real^N->bool)
        ==> (c:real^N->bool) SUBSET (s:real^N->bool)
        ==> (compact:(real^N->bool)->bool) (c:real^N->bool)
        ==> (?(x:real^N) (y:real^N).
                 (x:real^N) IN (s:real^N->bool) /\
                 (y:real^N) IN (s:real^N->bool) /\
                 ~((x:real^N) = (y:real^N)) /\
                 (!(i:num).
                      1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N)
                      ==> (integer:real->bool)
                          ((real_sub:real->real->real)
                           ((x:real^N)$(i:num))
                          ((y:real^N)$(i:num))))) [145]
        proof
          assume (real_lt:real->real->bool)
                 ((measure:(real^N->bool)->real) (s:real^N->bool))
                 ((real_add:real->real->real)
                  ((measure:(real^N->bool)->real) (c:real^N->bool))
                 ((real_sub:real->real->real)
                  ((measure:(real^N->bool)->real) (s:real^N->bool))
                 ((real_of_num:num->real)1))) [146];
          assume (measurable:(real^N->bool)->bool) (c:real^N->bool) [147];
          assume (c:real^N->bool) SUBSET (s:real^N->bool) [148];
          assume (compact:(real^N->bool)->bool) (c:real^N->bool) [149];
          (real_lt:real->real->bool) ((real_of_num:num->real)1)
          ((measure:(real^N->bool)->real) (c:real^N->bool)) [150]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),143,142,149,148,147,146;
          (?(x:real^N) (y:real^N).
               (x:real^N) IN (c:real^N->bool) /\
               (y:real^N) IN (c:real^N->bool) /\
               ~((x:real^N) = (y:real^N)) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (integer:real->bool)
                        ((real_sub:real->real->real)
                         ((x:real^N)$(i:num))
                        ((y:real^N)$(i:num)))))
          ==> (?(x:real^N) (y:real^N).
                   (x:real^N) IN (s:real^N->bool) /\
                   (y:real^N) IN (s:real^N->bool) /\
                   ~((x:real^N) = (y:real^N)) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (integer:real->bool)
                            ((real_sub:real->real->real)
                             ((x:real^N)$(i:num))
                            ((y:real^N)$(i:num))))) [151]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),143,142,149,148,147,146;
          ((real_lt:real->real->bool) ((real_of_num:num->real)1)
           ((measure:(real^N->bool)->real) (c:real^N->bool))
           ==> (?(x:real^N) (y:real^N).
                    (x:real^N) IN (c:real^N->bool) /\
                    (y:real^N) IN (c:real^N->bool) /\
                    ~((x:real^N) = (y:real^N)) /\
                    (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N)
                         ==> (integer:real->bool)
                             ((real_sub:real->real->real)
                              ((x:real^N)$(i:num))
                             ((y:real^N)$(i:num))))))
          ==> (?(x:real^N) (y:real^N).
                   (x:real^N) IN (s:real^N->bool) /\
                   (y:real^N) IN (s:real^N->bool) /\
                   ~((x:real^N) = (y:real^N)) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (integer:real->bool)
                            ((real_sub:real->real->real)
                             ((x:real^N)$(i:num))
                            ((y:real^N)$(i:num))))) [152]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),143,142,149,148,147,146,150,151;
          ((bounded:(real^N->bool)->bool) (c:real^N->bool) /\
           (measurable:(real^N->bool)->bool) (c:real^N->bool) /\
           (real_lt:real->real->bool) ((real_of_num:num->real)1)
           ((measure:(real^N->bool)->real) (c:real^N->bool))
           ==> (?(x:real^N) (y:real^N).
                    (x:real^N) IN (c:real^N->bool) /\
                    (y:real^N) IN (c:real^N->bool) /\
                    ~((x:real^N) = (y:real^N)) /\
                    (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N)
                         ==> (integer:real->bool)
                             ((real_sub:real->real->real)
                              ((x:real^N)$(i:num))
                             ((y:real^N)$(i:num))))))
          ==> (?(x:real^N) (y:real^N).
                   (x:real^N) IN (s:real^N->bool) /\
                   (y:real^N) IN (s:real^N->bool) /\
                   ~((x:real^N) = (y:real^N)) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (integer:real->bool)
                            ((real_sub:real->real->real)
                             ((x:real^N)$(i:num))
                            ((y:real^N)$(i:num))))) [153]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [COMPACT_IMP_BOUNDED]),143,142,149,148,147,146,152;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "c:real^N->bool")))),140,143,142,149,148,147,146,153;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),140,143,142,145;
      !(t:real^N->bool).
          (compact:(real^N->bool)->bool) (t:real^N->bool) /\
          (t:real^N->bool) SUBSET (s:real^N->bool) /\
          (measurable:(real^N->bool)->bool) (t:real^N->bool) /\
          (real_lt:real->real->bool)
          ((measure:(real^N->bool)->real) (s:real^N->bool))
          ((real_add:real->real->real)
           ((measure:(real^N->bool)->real) (t:real^N->bool))
          ((real_sub:real->real->real)
           ((measure:(real^N->bool)->real) (s:real^N->bool))
          ((real_of_num:num->real)1)))
          ==> (?(x:real^N) (y:real^N).
                   (x:real^N) IN (s:real^N->bool) /\
                   (y:real^N) IN (s:real^N->bool) /\
                   ~((x:real^N) = (y:real^N)) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N)
                        ==> (integer:real->bool)
                            ((real_sub:real->real->real)
                             ((x:real^N)$(i:num))
                            ((y:real^N)$(i:num))))) [154]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "c:real^N->bool")),140,143,142,144;
      ((real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_sub:real->real->real)
        ((measure:(real^N->bool)->real) (s:real^N->bool))
       ((real_of_num:num->real)1))
       ==> (?(t:real^N->bool).
                (compact:(real^N->bool)->bool) (t:real^N->bool) /\
                (t:real^N->bool) SUBSET (s:real^N->bool) /\
                (measurable:(real^N->bool)->bool) (t:real^N->bool) /\
                (real_lt:real->real->bool)
                ((measure:(real^N->bool)->real) (s:real^N->bool))
                ((real_add:real->real->real)
                 ((measure:(real^N->bool)->real) (t:real^N->bool))
                ((real_sub:real->real->real)
                 ((measure:(real^N->bool)->real) (s:real^N->bool))
                ((real_of_num:num->real)1)))))
      ==> (?(x:real^N) (y:real^N).
               (x:real^N) IN (s:real^N->bool) /\
               (y:real^N) IN (s:real^N->bool) /\
               ~((x:real^N) = (y:real^N)) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N)
                    ==> (integer:real->bool)
                        ((real_sub:real->real->real)
                         ((x:real^N)$(i:num))
                        ((y:real^N)$(i:num))))) [155]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_LT; LEFT_IMP_EXISTS_THM]),140,143,142,154;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "measure(s:real^N->bool) - &1")))
     (MATCH_MP (REWRITE_RULE [IMP_CONJ] MEASURABLE_INNER_COMPACT)))),140,143,142,155;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),140,141;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!s:real^N->bool.\n        bounded s /\\ measurable s /\\ &1 < measure s\n        ==> ?x y. x IN s /\\ y IN s /\\ ~(x = y) /\\\n                  !i. 1 <= i /\\ i <= dimindex(:N) ==> integer(x$i - y$i)")
  ASSUME_TAC),138,139;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The usual form of the theorem.                                            *)
(* ------------------------------------------------------------------------- *)

let MINKOWSKI = Miz3_inline.prove
 (`!s:real^N->bool.
        convex s /\
        (!x. x IN s ==> (--x) IN s) /\
        &2 pow dimindex(:N) < measure s
        ==> ?u. ~(u = vec 0) /\
                (!i. 1 <= i /\ i <= dimindex(:N) ==> integer(u$i)) /\
                u IN s`,
  ("@binding:100/minkowski.ml:184:4:MINKOWSKI:0", {miz|!(s:real^N->bool). (convex s /\
(forall x. x IN s ==> --x IN s) /\
&2 pow dimindex (:N) < measure s
==> (exists u.
         ~(u = vec 0) /\
         (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
         u IN s))
proof
  forall (s :real^N->bool).
      convex (s :real^N->bool) /\
      bounded (s :real^N->bool) /\
      (forall x. x IN (s :real^N->bool) ==> --x IN (s :real^N->bool)) /\
      &2 pow dimindex (:N) < measure (s :real^N->bool)
      ==> (exists u.
               ~(u = vec 0) /\
               (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
               u IN (s :real^N->bool)) [fact]
  proof
    let s be real^N->bool;
    assume convex s /\
    bounded s /\
    (forall x. x IN s ==> --x IN s) /\
    &2 pow dimindex (:N) < measure s [hyp7];
    convex s [part4] by MESON_TAC, hyp7;
    bounded s [part5] by MESON_TAC, hyp7;
    forall x. x IN s ==> --x IN s [part6] by MESON_TAC, hyp7;
    &2 pow dimindex (:N) < measure s [part7] by MESON_TAC, hyp7;
    now [sufficient25]
      let u v be real^N;
      thus u IN s /\
      v IN s /\
      ~(u = v) /\
      (forall i.
           1 <= i /\ i <= dimindex (:N) ==> integer (inv (&2) * (u$i - v$i)))
      ==> (exists u.
               ~(u = vec 0) /\
               (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
               u IN s)
      proof
        assume u IN s /\
        v IN s /\
        ~(u = v) /\
        (forall i.
             1 <= i /\ i <= dimindex (:N) ==> integer (inv (&2) * (u$i - v$i))) [hyp8];
        u IN s [part8] by MESON_TAC, hyp8;
        v IN s [part9] by MESON_TAC, hyp8;
        ~(u = v) [part10] by MESON_TAC, hyp8;
        forall i.
            1 <= i /\ i <= dimindex (:N) ==> integer (inv (&2) * (u$i - v$i)) [part11] by MESON_TAC, hyp8;
        take inv (&2) % (u - v);
        u IN s /\
        --v IN s /\
        &0 <= inv (&2) /\
        &0 <= inv (&2) /\
        inv (&2) + inv (&2) = &1 [sufficient29] by (ASM_SIMP_TAC [] THEN CONV_TAC REAL_RAT_REDUCE_CONV), part4, part5, part6, part7, part8, part9, part10, part11;
        inv (&2) % u + inv (&2) % --v IN s [sufficient28] by FIRST_ASSUM ((o) MATCH_MP_TAC (GEN_REWRITE_RULE I [convex])), part4, part5, part6, part7, part8, part9, part10, part11, sufficient29;
        inv (&2) % (u - v) IN s [sufficient27] by REWRITE_TAC [VECTOR_SUB; VECTOR_ADD_LDISTRIB], sufficient28;
        (forall i.
             1 <= i /\ i <= dimindex (:N) ==> integer ((inv (&2) % (u - v))$i)) /\
        inv (&2) % (u - v) IN s [sufficient26] by ASM_SIMP_TAC [VECTOR_MUL_COMPONENT; VECTOR_SUB_COMPONENT], part4, part5, part6, part7, part8, part9, part10, part11, sufficient27;
      qed by ASM_SIMP_TAC
        [VECTOR_ARITH `inv(&2) % (u - v):real^N = vec 0 <=> u = v`], part4, part5, part6, part7, part8, part9, part10, part11, sufficient26;
    end;
    forall x x'.
        x IN s /\
        x' IN s /\
        ~(x = x') /\
        (forall i.
             1 <= i /\ i <= dimindex (:N)
             ==> integer (inv (&2) * (x$i - x'$i)))
        ==> (exists u.
                 ~(u = vec 0) /\
                 (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                 u IN s) [sufficient24] by MAP_EVERY X_GEN_TAC [`u:real^N`; `v:real^N`], part4, part5, part6, part7, sufficient25;
    forall x x'.
        x IN s /\
        x' IN s /\
        ~(x = x') /\
        (forall i.
             1 <= i /\ i <= dimindex (:N)
             ==> integer ((inv (&2) % x)$i - (inv (&2) % x')$i))
        ==> (exists u.
                 ~(u = vec 0) /\
                 (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                 u IN s) [sufficient23] by SIMP_TAC [VECTOR_MUL_COMPONENT; GSYM REAL_SUB_LDISTRIB], part4, part5, part6, part7, sufficient24;
    (exists x.
         x IN s /\
         (exists x'.
              x' IN s /\
              ~(x = x') /\
              (forall i.
                   1 <= i /\ i <= dimindex (:N)
                   ==> integer ((inv (&2) % x)$i - (inv (&2) % x')$i))))
    ==> (exists u.
             ~(u = vec 0) /\
             (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
             u IN s) [sufficient22] by REWRITE_TAC [LEFT_IMP_EXISTS_THM; RIGHT_AND_EXISTS_THM], sufficient23;
    (exists x.
         x IN s /\
         (exists x'.
              x' IN s /\
              ~(inv (&2) % x = inv (&2) % x') /\
              (forall i.
                   1 <= i /\ i <= dimindex (:N)
                   ==> integer ((inv (&2) % x)$i - (inv (&2) % x')$i))))
    ==> (exists u.
             ~(u = vec 0) /\
             (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
             u IN s) [sufficient21] by REWRITE_TAC
      [VECTOR_ARITH `inv(&2) % x:real^N = inv(&2) % y <=> x = y`], sufficient22;
    (exists x y.
         x IN IMAGE (\x. inv (&2) % x) s /\
         y IN IMAGE (\x. inv (&2) % x) s /\
         ~(x = y) /\
         (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (x$i - y$i)))
    ==> (exists u.
             ~(u = vec 0) /\
             (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
             u IN s) [sufficient20] by REWRITE_TAC [RIGHT_EXISTS_AND_THM; EXISTS_IN_IMAGE], sufficient21;
    (&1 < measure s / &2 pow dimindex (:N)
     ==> (exists x y.
              x IN IMAGE (\x. inv (&2) % x) s /\
              y IN IMAGE (\x. inv (&2) % x) s /\
              ~(x = y) /\
              (forall i.
                   1 <= i /\ i <= dimindex (:N) ==> integer (x$i - y$i))))
    ==> (exists u.
             ~(u = vec 0) /\
             (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
             u IN s) [sufficient19] by ASM_SIMP_TAC [REAL_LT_RDIV_EQ; REAL_LT_POW2; REAL_MUL_LID], part4, part5, part6, part7, sufficient20;
    (&1 < measure s * inv (&2) pow dimindex (:N)
     ==> (exists x y.
              x IN IMAGE (\x. inv (&2) % x) s /\
              y IN IMAGE (\x. inv (&2) % x) s /\
              ~(x = y) /\
              (forall i.
                   1 <= i /\ i <= dimindex (:N) ==> integer (x$i - y$i))))
    ==> (exists u.
             ~(u = vec 0) /\
             (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
             u IN s) [sufficient18] by REWRITE_TAC [GSYM real_div; REAL_POW_INV], sufficient19;
    (&1 < inv (&2) pow dimindex (:N) * measure s
     ==> (exists x y.
              x IN IMAGE (\x. inv (&2) % x) s /\
              y IN IMAGE (\x. inv (&2) % x) s /\
              ~(x = y) /\
              (forall i.
                   1 <= i /\ i <= dimindex (:N) ==> integer (x$i - y$i))))
    ==> (exists u.
             ~(u = vec 0) /\
             (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
             u IN s) [sufficient17] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient18;
    (&1 < abs (&1 / &2) pow dimindex (:N) * measure s
     ==> (exists x y.
              x IN IMAGE (\x. &1 / &2 % x) s /\
              y IN IMAGE (\x. &1 / &2 % x) s /\
              ~(x = y) /\
              (forall i.
                   1 <= i /\ i <= dimindex (:N) ==> integer (x$i - y$i))))
    ==> (exists u.
             ~(u = vec 0) /\
             (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
             u IN s) [sufficient16] by REWRITE_TAC [real_div; REAL_MUL_LID; REAL_ABS_INV; REAL_ABS_NUM], sufficient17;
    (measurable (IMAGE (\x. &1 / &2 % x) s) /\
     &1 < measure (IMAGE (\x. &1 / &2 % x) s)
     ==> (exists x y.
              x IN IMAGE (\x. &1 / &2 % x) s /\
              y IN IMAGE (\x. &1 / &2 % x) s /\
              ~(x = y) /\
              (forall i.
                   1 <= i /\ i <= dimindex (:N) ==> integer (x$i - y$i))))
    ==> (exists u.
             ~(u = vec 0) /\
             (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
             u IN s) [sufficient15] by ASM_SIMP_TAC
      [MEASURABLE_SCALING; MEASURE_SCALING; MEASURABLE_CONVEX; BOUNDED_SCALING], part4, part5, part6, part7, sufficient16;
  qed by MP_TAC (ISPEC `IMAGE (\x:real^N. (&1 / &2) % x) s` BLICHFELDT), part4, part5, part6, part7, sufficient15;
  let s be real^N->bool;
  assume convex s /\
  (forall x. x IN s ==> --x IN s) /\
  &2 pow dimindex (:N) < measure s [hyp];
  convex s [part] by MESON_TAC, hyp;
  forall x. x IN s ==> --x IN s [part2] by MESON_TAC, hyp;
  &2 pow dimindex (:N) < measure s [part3] by MESON_TAC, hyp;
  now [sufficient3]
    let c be real^N->bool;
    assume compact c [hyp2];
    assume c SUBSET s [hyp3];
    assume &2 pow dimindex (:N) < measure c [hyp4];
    thus exists u.
        ~(u = vec 0) /\
        (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
        u IN s
    proof
      bounded c [fact2] by MATCH_MP COMPACT_IMP_BOUNDED, hyp2;
      now [sufficient5]
        let r be real;
        assume &0 < r [hyp5];
        assume c SUBSET ball (vec 0,r) [hyp6];
        thus exists u.
            ~(u = vec 0) /\
            (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
            u IN s
        proof
          convex (s INTER ball (vec 0,r)) /\
          bounded (s INTER ball (vec 0,r)) /\
          (forall x.
               x IN s INTER ball (vec 0,r) ==> --x IN s INTER ball (vec 0,r)) /\
          &2 pow dimindex (:N) < measure (s INTER ball (vec 0,r))
          ==> (exists u.
                   ~(u = vec 0) /\
                   (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                   u IN s INTER ball (vec 0,r)) [fact3] by SPEC `s INTER ball(vec 0:real^N,r)`, fact;
          convex (s INTER ball (vec 0,r)) /\
          bounded (s INTER ball (vec 0,r)) /\
          (forall x.
               x IN s INTER ball (vec 0,r) ==> --x IN s INTER ball (vec 0,r)) /\
          &2 pow dimindex (:N) < measure (s INTER ball (vec 0,r)) [first]
          proof
            convex (s INTER ball (vec 0,r)) /\ bounded (s INTER ball (vec 0,r)) [sufficient14] by (SIMP_TAC [BOUNDED_INTER; BOUNDED_BALL] THEN ASM_SIMP_TAC [CONVEX_INTER; CONVEX_BALL]), part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6;
            measurable (s INTER ball (vec 0,r)) [sufficient13] by MATCH_MP_TAC MEASURABLE_CONVEX, sufficient14;
            measurable c /\
            measurable (s INTER ball (vec 0,r)) /\
            c SUBSET s INTER ball (vec 0,r) [sufficient12] by ASM_SIMP_TAC [MEASURABLE_COMPACT; SUBSET_INTER], part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient13;
            measure c <= measure (s INTER ball (vec 0,r)) [sufficient11] by MATCH_MP_TAC MEASURE_SUBSET, sufficient12;
            &2 pow dimindex (:N) < measure c /\
            measure c <= measure (s INTER ball (vec 0,r)) [sufficient10] by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient11;
            &2 pow dimindex (:N) < measure (s INTER ball (vec 0,r)) [sufficient9] by TRANS_TAC REAL_LTE_TRANS `measure(c:real^N->bool)`, part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient10;
            (forall x. x IN s /\ x IN ball (vec 0,r) ==> --x IN ball (vec 0,r)) /\
            &2 pow dimindex (:N) < measure (s INTER ball (vec 0,r)) [sufficient8] by SIMP_TAC [IN_BALL_0; NORM_NEG], part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient9;
            convex (s INTER ball (vec 0,r)) /\
            (forall x.
                 x IN s INTER ball (vec 0,r) ==> --x IN s INTER ball (vec 0,r)) /\
            &2 pow dimindex (:N) < measure (s INTER ball (vec 0,r)) [sufficient7] by ASM_SIMP_TAC [CONVEX_INTER; CONVEX_BALL; IN_INTER], part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient8;
          qed by SIMP_TAC [BOUNDED_INTER; BOUNDED_BALL], part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient7;
          (exists u.
               ~(u = vec 0) /\
               (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
               u IN s INTER ball (vec 0,r))
          ==> (exists u.
                   ~(u = vec 0) /\
                   (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                   u IN s) [second] by ASM SET_TAC [], part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6;
          (convex (s INTER ball (vec 0,r)) /\
           bounded (s INTER ball (vec 0,r)) /\
           (forall x.
                x IN s INTER ball (vec 0,r) ==> --x IN s INTER ball (vec 0,r)) /\
           &2 pow dimindex (:N) < measure (s INTER ball (vec 0,r))
           ==> (exists u.
                    ~(u = vec 0) /\
                    (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                    u IN s INTER ball (vec 0,r)))
          ==> (exists u.
                   ~(u = vec 0) /\
                   (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                   u IN s) [sufficient6] by ANTS_TAC, part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, first, second;
        qed by MATCH_MP_TAC, sufficient6, fact3;
      end;
      bounded c
      ==> (exists u.
               ~(u = vec 0) /\
               (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
               u IN s) [sufficient4] by DISCH_THEN
        ((o)
           ((o) (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)
              (SPEC `vec 0:real^N`)) (MATCH_MP BOUNDED_SUBSET_BALL)), fact, part, part2, part3, hyp2, hyp3, hyp4, sufficient5;
    qed by MATCH_MP_TAC, sufficient4, fact2;
  end;
  (exists t. compact t /\ t SUBSET s /\ &2 pow dimindex (:N) < measure t)
  ==> (exists u.
           ~(u = vec 0) /\
           (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
           u IN s) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `c:real^N->bool` STRIP_ASSUME_TAC), fact, part, part2, part3, sufficient3;
  (lebesgue_measurable s /\ &2 pow dimindex (:N) < measure s
   ==> (exists t.
            compact t /\ t SUBSET s /\ &2 pow dimindex (:N) < measure t))
  ==> (exists u.
           ~(u = vec 0) /\
           (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
           u IN s) [sufficient] by ASM_SIMP_TAC [LEBESGUE_MEASURABLE_CONVEX], fact, part, part2, part3, sufficient2;
qed by MP_TAC
  (ISPECL [`s:real^N->bool`; `&2 pow dimindex(:N)`]
     CHOOSE_LARGE_COMPACT_SUBSET_ALT), fact, part, part2, part3, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A slightly sharper variant for use when the set is also closed.           *)
(* ------------------------------------------------------------------------- *)

let MINKOWSKI_COMPACT = Miz3_inline.prove
 (`!s:real^N->bool.
        convex s /\ compact s /\
        (!x. x IN s ==> (--x) IN s) /\
        &2 pow dimindex(:N) <= measure s
        ==> ?u. ~(u = vec 0) /\
                (!i. 1 <= i /\ i <= dimindex(:N) ==> integer(u$i)) /\
                u IN s`,
  ("@binding:100/minkowski.ml:246:4:MINKOWSKI_COMPACT:0", {miz|!(s:real^N->bool). (convex s /\
compact s /\
(forall x. x IN s ==> --x IN s) /\
&2 pow dimindex (:N) <= measure s
==> (exists u.
         ~(u = vec 0) /\
         (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
         u IN s))
proof
  let s be real^N->bool;
  cases;
  suppose s = {} [case_hyp];
  qed by ASM_REWRITE_TAC [GSYM REAL_NOT_LT; MEASURE_EMPTY; REAL_LT_POW2], case_hyp;
  suppose ~(s = {}) [case_hyp2];
    assume convex s /\
    compact s /\
    (forall x. x IN s ==> --x IN s) /\
    &2 pow dimindex (:N) <= measure s [hyp];
    convex s [part] by MESON_TAC, hyp;
    compact s [part2] by MESON_TAC, hyp;
    forall x. x IN s ==> --x IN s [part3] by MESON_TAC, hyp;
    &2 pow dimindex (:N) <= measure s [part4] by MESON_TAC, hyp;
    vec 0 IN s [fact]
    proof
      (exists x. x IN s) ==> vec 0 IN s [sufficient48]
      proof
        assume exists x. x IN s [given3];
        consider a such that a IN s [given_fact] by MESON_TAC, given3;
        a IN s /\
        --a IN s /\
        &0 <= inv (&2) /\
        &0 <= inv (&2) /\
        inv (&2) + inv (&2) = &1 [sufficient50] by (ASM_SIMP_TAC [] THEN CONV_TAC REAL_RAT_REDUCE_CONV), part2, part3, part4, given_fact;
        inv (&2) % a + inv (&2) % --a IN s [sufficient49] by FIRST_X_ASSUM ((o) MATCH_MP_TAC (GEN_REWRITE_RULE I [convex])), part, part2, part3, part4, given_fact, sufficient50;
      qed by SUBST1_TAC
        (VECTOR_ARITH `vec 0:real^N = inv(&2) % a + inv(&2) % --a`), part, part2, part3, part4, given_fact, sufficient49;
    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])), case_hyp2, part, part2, part3, part4, sufficient48;
    (~(exists (u :real^N).
           ~((u :real^N) = vec 0) /\
           (forall i.
                1 <= i /\ i <= dimindex (:N) ==> integer ((u :real^N)$i)) /\
           (u :real^N) IN s)
     ==> (forall x.
              ~(x IN s /\
                (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (x$i)) /\
                ~(x = vec 0)))) /\
    compact s /\
    closed
    ({(u :real^N) | forall i.
                        1 <= i /\ i <= dimindex (:N)
                        ==> integer ((u :real^N)$i)} DELETE
     vec 0) /\
    ((exists d.
          &0 < d /\
          (forall x y.
               x IN s /\
               (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (y$i)) /\
               ~(y = vec 0)
               ==> d <= dist (x,y)))
     ==> (exists (u :real^N).
              ~((u :real^N) = vec 0) /\
              (forall i.
                   1 <= i /\ i <= dimindex (:N) ==> integer ((u :real^N)$i)) /\
              (u :real^N) IN s)) [sufficient3]
    proof
      thus ~(exists u.
            ~(u = vec 0) /\
            (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
            u IN s)
      ==> (forall x.
               ~(x IN s /\
                 (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (x$i)) /\
                 ~(x = vec 0))) by MESON_TAC [], case_hyp2, part, part2, part3, part4, fact;
      thus compact s /\
      closed
      ({(u :real^N) | forall i.
                          1 <= i /\ i <= dimindex (:N)
                          ==> integer ((u :real^N)$i)} DELETE
       vec 0) /\
      ((exists d.
            &0 < d /\
            (forall x y.
                 x IN s /\
                 (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (y$i)) /\
                 ~(y = vec 0)
                 ==> d <= dist (x,y)))
       ==> (exists (u :real^N).
                ~((u :real^N) = vec 0) /\
                (forall i.
                     1 <= i /\ i <= dimindex (:N) ==> integer ((u :real^N)$i)) /\
                (u :real^N) IN s))
      proof
        closed
        ({(u :real^N) | forall i.
                            1 <= i /\ i <= dimindex (:N)
                            ==> integer ((u :real^N)$i)} DELETE
         vec 0) /\
        ((exists d.
              &0 < d /\
              (forall x y.
                   x IN s /\
                   (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (y$i)) /\
                   ~(y = vec 0)
                   ==> d <= dist (x,y)))
         ==> (exists (u :real^N).
                  ~((u :real^N) = vec 0) /\
                  (forall i.
                       1 <= i /\ i <= dimindex (:N) ==> integer ((u :real^N)$i)) /\
                  (u :real^N) IN s)) [sufficient4]
        proof
          thus closed
          ({(u :real^N) | forall i.
                              1 <= i /\ i <= dimindex (:N)
                              ==> integer ((u :real^N)$i)} DELETE
           vec 0)
          proof
            exists e.
                &0 < e /\
                (forall (x :real^N) y.
                     (x :real^N) IN
                     {u | forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)} DELETE
                     vec 0 /\
                     y IN
                     {u | forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)} DELETE
                     vec 0 /\
                     norm (y - (x :real^N)) < e
                     ==> y = (x :real^N)) [sufficient41]
            proof
              take &1;
              forall (x :real^N) y.
                  ((forall i.
                        1 <= i /\ i <= dimindex (:N) ==> integer ((x :real^N)$i)) /\
                   ~((x :real^N) = vec 0)) /\
                  ((forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (y$i)) /\
                   ~(y = vec 0)) /\
                  norm (y - (x :real^N)) < &1
                  ==> y = (x :real^N) [sufficient42]
              proof
                let x y be real^N;
                now [sufficient43]
                  assume forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (x$i) [hyp7];
                  assume ~(x = vec 0) [hyp8];
                  assume forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (y$i) [hyp9];
                  assume ~(y = vec 0) [hyp10];
                  thus norm (y - x) < &1 ==> y = x
                  proof
                    now [sufficient46]
                      let k be num;
                      assume 1 <= k [hyp11];
                      assume k <= dimindex (:N) [hyp12];
                      assume ~(y$k = x$k) [hyp13];
                      thus &1 <= norm (y - x)
                      proof
                        exists y'. &1 <= y' /\ y' <= norm (y - x) [sufficient47]
                        proof
                          take abs ((y - x)$k);
                        qed by (ASM_SIMP_TAC [COMPONENT_LE_NORM; VECTOR_SUB_COMPONENT] THEN ASM_MESON_TAC [REAL_EQ_INTEGERS; REAL_NOT_LE]), case_hyp2, part, part2, part3, part4, fact, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13;
                      qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient47;
                    end;
                    (exists i. (1 <= i /\ i <= dimindex (:N)) /\ ~(y$i = x$i))
                    ==> &1 <= norm (y - x) [sufficient45] by DISCH_THEN (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC), case_hyp2, part, part2, part3, part4, fact, hyp7, hyp8, hyp9, hyp10, sufficient46;
                    ~(y = x) ==> ~(norm (y - x) < &1) [sufficient44] by REWRITE_TAC [CART_EQ; REAL_NOT_LT; NOT_FORALL_THM; NOT_IMP], sufficient45;
                  qed by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient44;
                end;
              qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)), case_hyp2, part, part2, part3, part4, fact, sufficient43;
            qed by REWRITE_TAC [REAL_LT_01; IN_DELETE; IN_ELIM_THM], sufficient42;
          qed by MATCH_MP_TAC DISCRETE_IMP_CLOSED, sufficient41;
          thus (exists d.
               &0 < d /\
               (forall x y.
                    x IN s /\
                    (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (y$i)) /\
                    ~(y = vec 0)
                    ==> d <= dist (x,y)))
          ==> (exists u.
                   ~(u = vec 0) /\
                   (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                   u IN s)
          proof
            now [sufficient6]
              let d be real;
              assume &0 < d [hyp2];
              assume forall x y.
                  x IN s /\
                  (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (y$i)) /\
                  ~(y = vec 0)
                  ==> d <= norm (x - y) [hyp3];
              thus exists u.
                  ~(u = vec 0) /\
                  (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                  u IN s
              proof
                bounded s [fact2] by MATCH_MP COMPACT_IMP_BOUNDED, part2;
                now [sufficient9]
                  let B be real;
                  thus &0 < B /\ (forall x. x IN s ==> norm x <= B)
                  ==> (exists u.
                           ~(u = vec 0) /\
                           (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                           u IN s)
                  proof
                    assume &0 < B /\ (forall x. x IN s ==> norm x <= B) [hyp4];
                    &0 < B [part5] by MESON_TAC, hyp4;
                    forall x. x IN s ==> norm x <= B [part6] by MESON_TAC, hyp4;
                    convex (IMAGE (\x. (&1 + d / &2 / B) % x) s) /\
                    (forall x.
                         x IN IMAGE (\x. (&1 + d / &2 / B) % x) s
                         ==> --x IN IMAGE (\x. (&1 + d / &2 / B) % x) s) /\
                    &2 pow dimindex (:N) < measure (IMAGE (\x. (&1 + d / &2 / B) % x) s) [first]
                    proof
                      (forall x.
                           x IN IMAGE (\x. (&1 + d / &2 / B) % x) s
                           ==> --x IN IMAGE (\x. (&1 + d / &2 / B) % x) s) /\
                      &2 pow dimindex (:N) <
                      abs (&1 + d / &2 / B) pow dimindex (:N) * measure s [sufficient12]
                      proof
                        thus forall x.
                            x IN IMAGE (\x. (&1 + d / &2 / B) % x) s
                            ==> --x IN IMAGE (\x. (&1 + d / &2 / B) % x) s
                        proof
                          forall x.
                              x IN s
                              ==> (exists x'.
                                       (&1 + d / &2 / B = &0 \/ x + x' = vec 0) /\ x' IN s) [sufficient24] by ASM_MESON_TAC [VECTOR_ADD_RINV], case_hyp2, part, part2, part3, part4, fact, hyp2, hyp3, part5, part6;
                          forall x.
                              x IN s
                              ==> (exists x'.
                                       --((&1 + d / &2 / B) % x) = (&1 + d / &2 / B) % x' /\
                                       x' IN s) [sufficient23] by REWRITE_TAC
                            [VECTOR_MUL_EQ_0;
                            VECTOR_ARITH
                              `--(a % x):real^N = a % y <=> a % (x + y) = vec 0`], sufficient24;
                        qed by REWRITE_TAC [FORALL_IN_IMAGE; IN_IMAGE], sufficient23;
                        thus &2 pow dimindex (:N) <
                        abs (&1 + d / &2 / B) pow dimindex (:N) * measure s
                        proof
                          &0 < measure s /\ &0 < abs (&1 + d / &2 / B) pow dimindex (:N) - &1 [sufficient15]
                          proof
                            thus &0 < measure s
                            proof
                              now [sufficient22]
                                assume &2 pow dimindex (:N) <= &0 [hyp5];
                                thus false by ASM_MESON_TAC [REAL_NOT_LT; REAL_LT_POW2], case_hyp2, part, part2, part3, hyp5, fact, hyp2, hyp3, part5, part6;
                              end;
                              ~(s has_measure &0) [sufficient21] by DISCH_THEN ((o) SUBST_ALL_TAC (MATCH_MP MEASURE_UNIQUE)), case_hyp2, part, part2, part3, part4, fact, hyp2, hyp3, part5, part6, sufficient22;
                              ~negligible s [sufficient20] by REWRITE_TAC [GSYM HAS_MEASURE_0], sufficient21;
                            qed by ASM_SIMP_TAC [MEASURABLE_COMPACT; MEASURABLE_MEASURE_POS_LT], case_hyp2, part, part2, part3, part4, fact, hyp2, hyp3, part5, part6, sufficient20;
                            thus &0 < abs (&1 + d / &2 / B) pow dimindex (:N) - &1
                            proof
                              &0 < d / &2 / B [sufficient19] by ASM_SIMP_TAC [REAL_LT_DIV; REAL_OF_NUM_LT; ARITH], case_hyp2, part, part2, part3, part4, fact, hyp2, hyp3, part5, part6;
                              &1 < abs (&1 + d / &2 / B) [sufficient18] by MATCH_MP_TAC (REAL_ARITH `&0 < x ==> &1 < abs(&1 + x)`), sufficient19;
                              ~(dimindex (:N) = 0) /\ &1 < abs (&1 + d / &2 / B) [sufficient17] by REWRITE_TAC [DIMINDEX_NONZERO], sufficient18;
                              &1 < abs (&1 + d / &2 / B) pow dimindex (:N) [sufficient16] by MATCH_MP_TAC REAL_POW_LT_1, sufficient17;
                            qed by REWRITE_TAC [REAL_SUB_LT], sufficient16;
                          end;
                          &0 < measure s * (abs (&1 + d / &2 / B) pow dimindex (:N) - &1) [sufficient14] by MATCH_MP_TAC REAL_LT_MUL, sufficient15;
                          measure s < abs (&1 + d / &2 / B) pow dimindex (:N) * measure s [sufficient13] by REWRITE_TAC [REAL_ARITH `m < a * m <=> &0 < m * (a - &1)`], sufficient14;
                        qed by FIRST_ASSUM
                          ((o) MATCH_MP_TAC
                             (MATCH_MP (REAL_ARITH `d <= m ==> m < n ==> d < n`))), case_hyp2, part, part2, part3, part4, fact, hyp2, hyp3, part5, part6, sufficient13;
                      end;
                      (forall x.
                           x IN IMAGE (\x. (&1 + d / &2 / B) % x) s
                           ==> --x IN IMAGE (\x. (&1 + d / &2 / B) % x) s) /\
                      &2 pow dimindex (:N) < measure (IMAGE (\x. (&1 + d / &2 / B) % x) s) [sufficient11] by ASM_SIMP_TAC [MEASURABLE_COMPACT; MEASURE_SCALING], case_hyp2, part, part2, part3, part4, fact, hyp2, hyp3, part5, part6, sufficient12;
                    qed by ASM_SIMP_TAC [CONVEX_SCALING; BOUNDED_SCALING; COMPACT_IMP_BOUNDED], case_hyp2, part, part2, part3, part4, fact, hyp2, hyp3, part5, part6, sufficient11;
                    (exists u.
                         ~(u = vec 0) /\
                         (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                         u IN IMAGE (\x. (&1 + d / &2 / B) % x) s)
                    ==> (exists u.
                             ~(u = vec 0) /\
                             (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                             u IN s) [second]
                    proof
                      forall u.
                          u IN s /\
                          (forall i.
                               1 <= i /\ i <= dimindex (:N)
                               ==> integer (((&1 + d / &2 / B) % u)$i)) /\
                          ~(&1 + d / &2 / B = &0) /\
                          ~(u = vec 0)
                          ==> u IN s /\
                              (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                              ~(u = vec 0) [sufficient27]
                      proof
                        let u be real^N;
                        assume u IN s /\
                        (forall i.
                             1 <= i /\ i <= dimindex (:N)
                             ==> integer (((&1 + d / &2 / B) % u)$i)) /\
                        ~(&1 + d / &2 / B = &0) /\
                        ~(u = vec 0) [hyp6];
                        u IN s [part7] by MESON_TAC, hyp6;
                        forall i.
                            1 <= i /\ i <= dimindex (:N)
                            ==> integer (((&1 + d / &2 / B) % u)$i) [part8] by MESON_TAC, hyp6;
                        ~(&1 + d / &2 / B = &0) [part9] by MESON_TAC, hyp6;
                        ~(u = vec 0) [part10] by MESON_TAC, hyp6;
                        u IN s /\
                        (forall i.
                             1 <= i /\ i <= dimindex (:N)
                             ==> integer (((&1 + d / &2 / B) % u)$i)) /\
                        ~((&1 + d / &2 / B) % u = vec 0)
                        ==> d <= norm (u - (&1 + d / &2 / B) % u) [fact3] by SPECL [`u:real^N`; `(&1 + d / &2 / B) % u:real^N`], hyp3;
                        exists y. abs (d / &2 / B) * norm u <= y /\ y < d [sufficient35]
                        proof
                          take abs (d / &2 / B) * B;
                          &0 < d ==> d / &2 < d [sufficient40] by REAL_ARITH_TAC, case_hyp2, part, part2, part3, part4, fact, part5, part6, part7, part8, part9, part10;
                          d / &2 < d [sufficient39] by MATCH_MP_TAC, sufficient40, hyp2;
                          d / &2 / B * B < d [sufficient38] by ASM_SIMP_TAC [REAL_DIV_RMUL; REAL_LT_IMP_NZ], case_hyp2, part, part2, part3, part4, fact, hyp2, part5, part6, part7, part8, part9, part10, sufficient39;
                          abs d / &2 / abs B * B < d [sufficient37] by ASM_SIMP_TAC [REAL_ARITH `&0 < x ==> abs x = x`], case_hyp2, part, part2, part3, part4, fact, hyp2, part5, part6, part7, part8, part9, part10, sufficient38;
                          abs (d / &2 / B) * B < d [sufficient36] by ASM_REWRITE_TAC [REAL_ABS_DIV; REAL_ABS_NUM], case_hyp2, part, part2, part3, part4, fact, hyp2, part5, part6, part7, part8, part9, part10, sufficient37;
                        qed by ASM_SIMP_TAC [REAL_LE_LMUL; REAL_ABS_POS], case_hyp2, part, part2, part3, part4, fact, hyp2, part5, part6, part7, part8, part9, part10, sufficient36;
                        abs (d / &2 / B) * norm u < d [sufficient34] by MATCH_MP_TAC REAL_LET_TRANS, sufficient35;
                        ~(d <= abs (d / &2 / B) * norm u) [sufficient33] by REWRITE_TAC [REAL_NOT_LE], sufficient34;
                        d <= abs (d / &2 / B) * norm u
                        ==> (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) [sufficient32] by MATCH_MP_TAC (TAUT `~p ==> p ==> q`), sufficient33;
                        d <= norm (--(d / &2 / B % u))
                        ==> (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) [sufficient31] by REWRITE_TAC [NORM_NEG; NORM_MUL], sufficient32;
                        d <= norm (u - (&1 + d / &2 / B) % u)
                        ==> (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) [sufficient30] by REWRITE_TAC [VECTOR_ARITH `u - (&1 + e) % u:real^N = --(e % u)`], sufficient31;
                        (u IN s /\
                         (forall i.
                              1 <= i /\ i <= dimindex (:N)
                              ==> integer (((&1 + d / &2 / B) % u)$i)) /\
                         ~((&1 + d / &2 / B) % u = vec 0)
                         ==> d <= norm (u - (&1 + d / &2 / B) % u))
                        ==> (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) [sufficient29] by ASM_REWRITE_TAC [VECTOR_MUL_EQ_0], case_hyp2, part, part2, part3, part4, fact, hyp2, part5, part6, part7, part8, part9, part10, sufficient30;
                        forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i) [sufficient28] by MATCH_MP_TAC, sufficient29, fact3;
                      qed by ASM_REWRITE_TAC [], case_hyp2, part, part2, part3, part4, fact, hyp2, hyp3, part5, part6, part7, part8, part9, part10, sufficient28;
                      (exists x.
                           x IN s /\
                           (forall i.
                                1 <= i /\ i <= dimindex (:N)
                                ==> integer (((&1 + d / &2 / B) % x)$i)) /\
                           ~(&1 + d / &2 / B = &0) /\
                           ~(x = vec 0))
                      ==> (exists u.
                               u IN s /\
                               (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                               ~(u = vec 0)) [sufficient26] by MATCH_MP_TAC MONO_EXISTS, sufficient27;
                      (exists u.
                           u IN IMAGE (\x. (&1 + d / &2 / B) % x) s /\
                           (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                           ~(u = vec 0))
                      ==> (exists u.
                               u IN s /\
                               (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                               ~(u = vec 0)) [sufficient25] by REWRITE_TAC [EXISTS_IN_IMAGE; VECTOR_MUL_EQ_0; DE_MORGAN_THM], sufficient26;
                    qed by ONCE_REWRITE_TAC [TAUT `a /\ b /\ c <=> c /\ b /\ a`], sufficient25;
                    (convex (IMAGE (\x. (&1 + d / &2 / B) % x) s) /\
                     (forall x.
                          x IN IMAGE (\x. (&1 + d / &2 / B) % x) s
                          ==> --x IN IMAGE (\x. (&1 + d / &2 / B) % x) s) /\
                     &2 pow dimindex (:N) < measure (IMAGE (\x. (&1 + d / &2 / B) % x) s)
                     ==> (exists u.
                              ~(u = vec 0) /\
                              (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                              u IN IMAGE (\x. (&1 + d / &2 / B) % x) s))
                    ==> (exists u.
                             ~(u = vec 0) /\
                             (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                             u IN s) [sufficient10] by ANTS_TAC, case_hyp2, part, part2, part3, part4, fact, hyp2, hyp3, part5, part6, first, second;
                  qed by MP_TAC
                    (ISPEC `IMAGE (\x:real^N. (&1 + d / &2 / B) % x) s` MINKOWSKI), case_hyp2, part, part2, part3, part4, fact, hyp2, hyp3, part5, part6, sufficient10;
                end;
                forall b.
                    &0 < b /\ (forall x. x IN s ==> norm x <= b)
                    ==> (exists u.
                             ~(u = vec 0) /\
                             (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                             u IN s) [sufficient8] by X_GEN_TAC `B:real`, case_hyp2, part, part2, part3, part4, fact, hyp2, hyp3, sufficient9;
                bounded s
                ==> (exists u.
                         ~(u = vec 0) /\
                         (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                         u IN s) [sufficient7] by REWRITE_TAC [BOUNDED_POS; LEFT_IMP_EXISTS_THM], sufficient8;
              qed by MATCH_MP_TAC, sufficient7, fact2;
            end;
            (exists d.
                 &0 < d /\
                 (forall x y.
                      x IN s /\
                      (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (y$i)) /\
                      ~(y = vec 0)
                      ==> d <= norm (x - y)))
            ==> (exists u.
                     ~(u = vec 0) /\
                     (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (u$i)) /\
                     u IN s) [sufficient5] by DISCH_THEN (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC), case_hyp2, part, part2, part3, part4, fact, sufficient6;
          qed by SIMP_TAC [dist], case_hyp2, part, part2, part3, part4, fact, sufficient5;
        end;
      qed by ASM_REWRITE_TAC [], case_hyp2, part, part2, part3, part4, fact, sufficient4;
    end;
    (compact s /\
     closed
     ({(u :real^N) | forall i.
                         1 <= i /\ i <= dimindex (:N)
                         ==> integer ((u :real^N)$i)} DELETE
      vec 0) /\
     (forall x.
          ~(x IN s /\
            (forall i. 1 <= i /\ i <= dimindex (:N) ==> integer (x$i)) /\
            ~(x = vec 0)))
     ==> (exists d.
              &0 < d /\
              (forall x y.
                   x IN s /\
                   (forall i.
                        1 <= i /\ i <= dimindex (:N) ==> integer (y$i)) /\
                   ~(y = vec 0)
                   ==> d <= dist (x,y))))
    ==> (exists (u :real^N).
             ~((u :real^N) = vec 0) /\
             (forall i.
                  1 <= i /\ i <= dimindex (:N) ==> integer ((u :real^N)$i)) /\
             (u :real^N) IN s) [sufficient2] by MATCH_MP_TAC
      (TAUT
         `(~e ==> c) /\ a /\ b /\ (d ==> e)
            ==> (a /\ b /\ c ==> d) ==> e`), sufficient3;
    (compact s /\
     closed
     ({(u :real^N) | forall i.
                         1 <= i /\ i <= dimindex (:N)
                         ==> integer ((u :real^N)$i)} DELETE
      vec 0) /\
     s INTER
     {(u :real^N) | forall i.
                        1 <= i /\ i <= dimindex (:N)
                        ==> integer ((u :real^N)$i)} DELETE
     vec 0 =
     {}
     ==> (exists d.
              &0 < d /\
              (forall x y.
                   x IN s /\
                   y IN
                   {(u :real^N) | forall i.
                                      1 <= i /\ i <= dimindex (:N)
                                      ==> integer ((u :real^N)$i)} DELETE
                   vec 0
                   ==> d <= dist (x,y))))
    ==> (exists (u :real^N).
             ~((u :real^N) = vec 0) /\
             (forall i.
                  1 <= i /\ i <= dimindex (:N) ==> integer ((u :real^N)$i)) /\
             (u :real^N) IN s) [sufficient] by REWRITE_TAC [EXTENSION; IN_DELETE; IN_ELIM_THM; IN_INTER; NOT_IN_EMPTY], sufficient2;
  qed by MP_TAC
    (ISPECL
       [`s:real^N->bool`;
       `{u | !i. 1 <= i /\ i <= dimindex(:N) ==> integer(u$i)}
        DELETE (vec 0:real^N)`]
       SEPARATE_COMPACT_CLOSED), case_hyp2, part, part2, part3, part4, fact, sufficient;
end;
|miz}));;

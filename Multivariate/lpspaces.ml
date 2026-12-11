(* ========================================================================= *)
(* L_p spaces for functions R^m->R^n based on an arbitrary set.              *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

(* ------------------------------------------------------------------------- *)
(* The space L_p of measurable functions f with |f|^p integrable (on s).     *)
(* ------------------------------------------------------------------------- *)

let lspace = new_definition
 `lspace s p =
   {f:real^M->real^N | f measurable_on s /\
                       (\x. lift(norm(f x) rpow p)) integrable_on s}`;;

let LSPACE_ALT = Miz3_inline.prove
 (`lspace s p =
   {f | (f:real^M->real^N) measurable_on s /\
        (\x. lift(norm(f x) rpow p)) absolutely_integrable_on s}`,
  ("@binding:Multivariate/lpspaces.ml:16:4:LSPACE_ALT:0", {miz|parameter p be real;
parameter s be real^M->bool;
lspace s p =
{(f :real^M->real^N) | (f :real^M->real^N) measurable_on s /\
                       (\x. lift (norm ((f :real^M->real^N) x) rpow p)) absolutely_integrable_on
                       s} by (REWRITE_TAC [lspace] THEN SIMP_TAC
  [ABSOLUTELY_INTEGRABLE_EQ_INTEGRABLE_POS;
  LIFT_DROP;
  RPOW_POS_LE;
  NORM_POS_LE]);
|miz}));;

let LSPACE_ZERO = Miz3_inline.prove
 (`!s. lspace s (&0) =
          if measurable s then {f:real^M->real^N | f measurable_on s} else {}`,
  ("@binding:Multivariate/lpspaces.ml:24:4:LSPACE_ZERO:0", {miz|!s. (lspace s (&0) =
(if measurable s
 then {(f :real^M->real^N) | (f :real^M->real^N) measurable_on s}
 else {}))
proof
  (((!) :((real^M->bool)->bool)->bool)
   (\(s :real^M->bool).
    ((((=) :((real^M->real^N)->bool)->((real^M->real^N)->bool)->bool)
      ((GSPEC :((real^M->real^N)->bool)->(real^M->real^N)->bool)
       (\(v :real^M->real^N).
        (((?) :((real^M->real^N)->bool)->bool)
         (\(f :real^M->real^N).
          ((((SETSPEC :(real^M->real^N)->bool->(real^M->real^N)->bool)
             (v :real^M->real^N))
            ((((/\) :bool->bool->bool)
              ((((measurable_on) :(real^M->real^N)->(real^M->bool)->bool)
                (f :real^M->real^N)) (s :real^M->bool)))
             ((((integrable_on) :(real^M->real^1)->(real^M->bool)->bool)
               (\(x :real^M).
                ((vec :num->real^1)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              (s :real^M->bool)))) (f :real^M->real^N)))))))
     ((((COND :bool->((real^M->real^N)->bool)->((real^M->real^N)->bool)->(real^M->real^N)->bool)
        ((measurable :(real^M->bool)->bool) (s :real^M->bool)))
       ((GSPEC :((real^M->real^N)->bool)->(real^M->real^N)->bool)
        (\(v :real^M->real^N).
         (((?) :((real^M->real^N)->bool)->bool)
          (\(f :real^M->real^N).
           ((((SETSPEC :(real^M->real^N)->bool->(real^M->real^N)->bool)
              (v :real^M->real^N))
             ((((measurable_on) :(real^M->real^N)->(real^M->bool)->bool)
               (f :real^M->real^N)) (s :real^M->bool)))
            (f :real^M->real^N))))))) (EMPTY :(real^M->real^N)->bool))))) [sufficient]
  proof
    let s be real^M->bool;
    {(f :real^M->real^N) | (f :real^M->real^N) measurable_on s /\
                           measurable s} =
    (if measurable s
     then {(f :real^M->real^N) | (f :real^M->real^N) measurable_on s}
     else {}) [sufficient2]
    proof
      cases;
      suppose measurable s [case_hyp];
      qed by ASM_REWRITE_TAC [], case_hyp;
      suppose ~measurable s [case_hyp2];
      qed by (ASM_REWRITE_TAC [] THEN SET_TAC []), case_hyp2;
    end;
  qed by REWRITE_TAC [INTEGRABLE_ON_CONST; VEC_EQ; ARITH_EQ], sufficient2;
qed by REWRITE_TAC [lspace; RPOW_POW; real_pow; NORM_0; LIFT_NUM], sufficient;
|miz}));;

let LSPACE_CONST = Miz3_inline.prove
 (`!s p c. measurable s ==> (\x. c) IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:32:4:LSPACE_CONST:0", {miz|!(s:real^?1827632->bool) p (c:real^?1827641). (measurable s ==> (\x. c) IN lspace s p) by SIMP_TAC
  [lspace; IN_ELIM_THM; INTEGRABLE_ON_CONST; INTEGRABLE_IMP_MEASURABLE];
|miz}));;

let LSPACE_0 = Miz3_inline.prove
 (`!s p. ~(p = &0) ==> (\x. vec 0) IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:37:4:LSPACE_0:0", {miz|!(s:real^?1827668->bool) p. (~(p = &0) ==> (\x. (vec :num->real^?1827669) 0) IN lspace s p) by SIMP_TAC [lspace; IN_ELIM_THM; NORM_0; RPOW_ZERO; LIFT_NUM; INTEGRABLE_IMP_MEASURABLE; INTEGRABLE_0];
|miz}));;

let LSPACE_CMUL = Miz3_inline.prove
 (`!s p c f:real^M->real^N.
        f IN lspace s p ==> (\x. c % f x) IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:42:4:LSPACE_CMUL:0", {miz|!s p c (f:real^M->real^N). (f IN lspace s p ==> (\x. c % f x) IN lspace s p)
proof
  let s be real^M->bool;
  let p c be real;
  let f be real^M->real^N;
  f measurable_on s /\ (\x. lift (norm (f x) rpow p)) integrable_on s
  ==> (\x. c % f x) measurable_on s /\
      (\x. lift (norm (c % f x) rpow p)) integrable_on s [sufficient] by SIMP_TAC [NORM_MUL; RPOW_MUL; NORM_POS_LE; LIFT_CMUL; MEASURABLE_ON_CMUL; INTEGRABLE_CMUL];
qed by REWRITE_TAC [lspace; IN_ELIM_THM], sufficient;
|miz}));;

let LSPACE_NEG = Miz3_inline.prove
 (`!s p f:real^M->real^N. f IN lspace s p ==> (\x. --(f x)) IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:49:4:LSPACE_NEG:0", {miz|!s p (f:real^M->real^N). (f IN lspace s p ==> (\x. --f x) IN lspace s p) by REWRITE_TAC
  [VECTOR_ARITH `--x:real^N = --(&1) % x`; LSPACE_CMUL];
|miz}));;

let LSPACE_ADD = Miz3_inline.prove
 (`!s p f g:real^M->real^N.
      &0 <= p /\ f IN lspace s p /\ g IN lspace s p
      ==> (\x. f(x) + g(x)) IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:53:4:LSPACE_ADD:0", {miz|!s p (f:real^M->real^N) g. (&0 <= p /\ f IN lspace s p /\ g IN lspace s p
==> (\x. f x + g x) IN lspace s p)
proof
  let s be real^M->bool;
  let p be real;
  let f g be real^M->real^N;
  (&0 < p \/ &0 = p) /\ f IN lspace s p /\ g IN lspace s p
  ==> (\x. f x + g x) IN lspace s p [sufficient]
  proof
    cases;
    suppose p = &0 [case_hyp];
      f IN (if measurable s then {f | f measurable_on s} else {}) /\
      g IN (if measurable s then {f | f measurable_on s} else {})
      ==> (\x. f x + g x) IN
          (if measurable s then {f | f measurable_on s} else {}) [sufficient3]
      proof
        cases;
        suppose measurable s [case_hyp2];
        qed by ASM_REWRITE_TAC [NOT_IN_EMPTY; IN_ELIM_THM; MEASURABLE_ON_ADD], case_hyp2;
        suppose ~measurable s [case_hyp3];
        qed by ASM_REWRITE_TAC [NOT_IN_EMPTY; IN_ELIM_THM; MEASURABLE_ON_ADD], case_hyp3;
      end;
      f IN lspace s (&0) /\ g IN lspace s (&0)
      ==> (\x. f x + g x) IN lspace s (&0) [sufficient2] by REWRITE_TAC [LSPACE_ZERO], sufficient3;
    qed by ASM_REWRITE_TAC [], case_hyp, sufficient2;
    suppose ~(p = &0) [case_hyp4];
      now [first]
        assume &0 < p [hyp];
        assume f measurable_on s [hyp2];
        assume (\x. lift (norm (f x) rpow p)) integrable_on s [hyp3];
        assume g measurable_on s [hyp4];
        assume (\x. lift (norm (g x) rpow p)) integrable_on s [hyp5];
        thus (\x. f x + g x) measurable_on s by ASM_SIMP_TAC [MEASURABLE_ON_ADD], case_hyp4, hyp, hyp2, hyp3, hyp4, hyp5;
      end;
      now [second]
        assume &0 < p [hyp6];
        assume f measurable_on s [hyp7];
        assume (\x. lift (norm (f x) rpow p)) integrable_on s [hyp8];
        assume g measurable_on s [hyp9];
        assume (\x. lift (norm (g x) rpow p)) integrable_on s [hyp10];
        thus (\x. lift (norm (f x + g x) rpow p)) integrable_on s
        proof
          exists g'.
              (\x. lift (norm (f x + g x) rpow p)) measurable_on s /\
              g' integrable_on s /\
              (forall x.
                   x IN s
                   ==> norm ((\x. lift (norm (f x + g x) rpow p)) x) <=
                       drop (g' x)) [sufficient6]
          proof
            take \x. lift (&2 rpow p * (norm (f x) rpow p + norm (g x) rpow p));
            (\x. lift (norm (f x + g x) rpow p)) measurable_on s [branch]
            proof
              (\x. lift (norm (f x + g x) rpow p)) =
              (lift o (\y. y rpow p) o drop) o (\x. lift (norm (f x + g x))) [first2] by REWRITE_TAC [FUN_EQ_THM; o_THM; LIFT_DROP];
              (lift o (\y. y rpow p) o drop) o (\x. lift (norm (f x + g x))) measurable_on
              s [second2]
              proof
                (\x. lift (norm (f x + g x))) measurable_on s [branch2]
                proof
                  f measurable_on s /\ g measurable_on s [sufficient10] by ASM_REWRITE_TAC [], case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10;
                  (\x. f x + g x) measurable_on s [sufficient9] by MATCH_MP_TAC MEASURABLE_ON_ADD, sufficient10;
                qed by MATCH_MP_TAC MEASURABLE_ON_NORM, sufficient9;
                lift o (\y. y rpow p) o drop continuous_on (:real^1) [branch3]
                proof
                  &0 IN (:real) ==> &0 <= p [sufficient13] by ASM_REAL_ARITH_TAC, case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10;
                  (\y. y rpow p) real_continuous_on (:real) [sufficient12] by MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW, sufficient13;
                  lift o (\y. y rpow p) o drop continuous_on IMAGE lift (:real) [sufficient11] by REWRITE_TAC [GSYM REAL_CONTINUOUS_ON], sufficient12;
                qed by ONCE_REWRITE_TAC [GSYM IMAGE_LIFT_UNIV], sufficient11;
                (lift o (\y. y rpow p) o drop) (vec 0) = vec 0 [branch4] by (ASM_SIMP_TAC [o_THM; DROP_VEC; RPOW_ZERO; REAL_LT_IMP_NZ] THEN REWRITE_TAC [LIFT_NUM]), case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10;
                (\x. lift (norm (f x + g x))) measurable_on s /\
                lift o (\y. y rpow p) o drop continuous_on (:real^1) /\
                (lift o (\y. y rpow p) o drop) (vec 0) = vec 0 [sufficient8] by REPEAT CONJ_TAC, case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10, branch2, branch3, branch4;
              qed by MATCH_MP_TAC MEASURABLE_ON_COMPOSE_CONTINUOUS_0, sufficient8;
            qed by SUBGOAL_THEN
              `(\x:real^M. lift(norm(f x + g x:real^N) rpow p)) =
                  (lift o (\y. y rpow p) o drop) o (\x. lift(norm(f x + g x)))`
              SUBST1_TAC, case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10, first2, second2;
            (\x. lift (&2 rpow p * (norm (f x) rpow p + norm (g x) rpow p))) integrable_on
            s [branch5]
            proof
              (\x. lift (norm (f x) rpow p)) integrable_on s /\
              (\x. lift (norm (g x) rpow p)) integrable_on s [sufficient16] by ASM_REWRITE_TAC [], case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10;
              (\x. lift (norm (f x) rpow p) + lift (norm (g x) rpow p)) integrable_on
              s [sufficient15] by MATCH_MP_TAC INTEGRABLE_ADD, sufficient16;
              (\x. &2 rpow p % (lift (norm (f x) rpow p) + lift (norm (g x) rpow p))) integrable_on
              s [sufficient14] by MATCH_MP_TAC INTEGRABLE_CMUL, sufficient15;
            qed by REWRITE_TAC [LIFT_CMUL; LIFT_ADD], sufficient14;
            forall x.
                x IN s
                ==> norm (lift (norm (f x + g x) rpow p)) <=
                    drop
                    (lift (&2 rpow p * (norm (f x) rpow p + norm (g x) rpow p))) [branch6]
            proof
              let x be real^M;
              assume x IN s [hyp11];
              (&0 <= norm (f x + g x) rpow p /\
               &0 <= norm (f x) /\
               &0 <= norm (g x) /\
               norm (f x + g x) rpow p <= (norm (f x) + norm (g x)) rpow p) /\
              (&0 <= norm (f x) /\ &0 <= norm (g x)
               ==> (norm (f x) + norm (g x)) rpow p <=
                   &2 rpow p * (norm (f x) rpow p + norm (g x) rpow p)) [sufficient18]
              proof
                thus &0 <= norm (f x + g x) rpow p /\
                &0 <= norm (f x) /\
                &0 <= norm (g x) /\
                norm (f x + g x) rpow p <= (norm (f x) + norm (g x)) rpow p by ASM_SIMP_TAC
                  [NORM_POS_LE;
                  RPOW_POS_LE;
                  RPOW_LE2;
                  NORM_TRIANGLE;
                  RPOW_LE2;
                  REAL_LT_IMP_LE], case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11;
                thus &0 <= norm (f x) /\ &0 <= norm (g x)
                ==> (norm (f x) + norm (g x)) rpow p <=
                    &2 rpow p * (norm (f x) rpow p + norm (g x) rpow p)
                proof
                  (forall w z.
                       &0 <= w /\ &0 <= z
                       ==> (w + z) rpow p <= &2 rpow p * (w rpow p + z rpow p) <=>
                       &0 <= z /\ &0 <= w
                       ==> (z + w) rpow p <= &2 rpow p * (z rpow p + w rpow p)) /\
                  (forall w z.
                       w <= z
                       ==> &0 <= w /\ &0 <= z
                       ==> (w + z) rpow p <= &2 rpow p * (w rpow p + z rpow p)) [sufficient21]
                  proof
                    thus forall w z.
                        &0 <= w /\ &0 <= z
                        ==> (w + z) rpow p <= &2 rpow p * (w rpow p + z rpow p) <=>
                        &0 <= z /\ &0 <= w
                        ==> (z + w) rpow p <= &2 rpow p * (z rpow p + w rpow p) by MESON_TAC [REAL_ADD_SYM], case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11;
                    thus forall w z.
                        w <= z
                        ==> &0 <= w /\ &0 <= z
                        ==> (w + z) rpow p <= &2 rpow p * (w rpow p + z rpow p)
                    proof
                      let w z be real;
                      assume w <= z [hyp12];
                      assume &0 <= w /\ &0 <= z [hyp13];
                      exists y. (w + z) rpow p <= y /\ y <= &2 rpow p * (w rpow p + z rpow p) [sufficient22]
                      proof
                        take (&2 * z) rpow p;
                        thus (w + z) rpow p <= (&2 * z) rpow p
                        proof
                          &0 <= w + z /\ w + z <= &2 * z /\ &0 <= p [sufficient25] by ASM_REAL_ARITH_TAC, case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13;
                        qed by MATCH_MP_TAC RPOW_LE2, sufficient25;
                        thus (&2 * z) rpow p <= &2 rpow p * (w rpow p + z rpow p)
                        proof
                          &0 <= &2 rpow p /\ z rpow p <= w rpow p + z rpow p [sufficient24] by ASM_SIMP_TAC [REAL_LE_ADDL; RPOW_POS_LE; REAL_POS], case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13;
                          &2 rpow p * z rpow p <= &2 rpow p * (w rpow p + z rpow p) [sufficient23] by MATCH_MP_TAC REAL_LE_LMUL, sufficient24;
                        qed by ASM_SIMP_TAC [RPOW_MUL], case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, sufficient23;
                      end;
                    qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient22;
                  end;
                  forall w z.
                      &0 <= w /\ &0 <= z
                      ==> (w + z) rpow p <= &2 rpow p * (w rpow p + z rpow p) [sufficient20] by MATCH_MP_TAC REAL_WLOG_LE, sufficient21;
                  forall z.
                      &0 <= norm (f x) /\ &0 <= z
                      ==> (norm (f x) + z) rpow p <=
                          &2 rpow p * (norm (f x) rpow p + z rpow p) [sufficient19] by SPEC_TAC (`norm((f:real^M->real^N) x)`, `w:real`), case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, sufficient20;
                qed by SPEC_TAC (`norm((g:real^M->real^N) x)`, `z:real`), case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, sufficient19;
              end;
              abs (norm (f x + g x) rpow p) <=
              &2 rpow p * (norm (f x) rpow p + norm (g x) rpow p) [sufficient17] by MATCH_MP_TAC
                (REAL_ARITH
                   `(&0 <= norm(f + g:real^N) rpow p /\ &0 <= norm f /\ &0 <= norm g /\
                     norm(f + g) rpow p <= (norm f + norm g) rpow p) /\
                    (&0 <= norm f /\ &0 <= norm g ==> (norm f + norm g) rpow p <= e)
                    ==> abs(norm(f + g) rpow p) <= e`), sufficient18;
            qed by REWRITE_TAC [NORM_LIFT; REAL_ABS_NORM; LIFT_DROP], sufficient17;
            (\x. lift (norm (f x + g x) rpow p)) measurable_on s /\
            (\x. lift (&2 rpow p * (norm (f x) rpow p + norm (g x) rpow p))) integrable_on
            s /\
            (forall x.
                 x IN s
                 ==> norm (lift (norm (f x + g x) rpow p)) <=
                     drop
                     (lift (&2 rpow p * (norm (f x) rpow p + norm (g x) rpow p)))) [sufficient7] by REPEAT CONJ_TAC, case_hyp4, hyp6, hyp7, hyp8, hyp9, hyp10, branch, branch5, branch6;
          qed by REWRITE_TAC [], sufficient7;
        qed by MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient6;
      end;
      &0 < p /\
      (f measurable_on s /\ (\x. lift (norm (f x) rpow p)) integrable_on s) /\
      g measurable_on s /\
      (\x. lift (norm (g x) rpow p)) integrable_on s
      ==> (\x. f x + g x) measurable_on s /\
          (\x. lift (norm (f x + g x) rpow p)) integrable_on s [sufficient5] by REPEAT STRIP_TAC, case_hyp4, first, second;
      &0 < p /\ f IN lspace s p /\ g IN lspace s p
      ==> (\x. f x + g x) IN lspace s p [sufficient4] by REWRITE_TAC [lspace; IN_ELIM_THM], sufficient5;
    qed by ASM_REWRITE_TAC [], case_hyp4, sufficient4;
  end;
qed by REWRITE_TAC [REAL_LE_LT], sufficient;
|miz}));;

let LSPACE_SUB = Miz3_inline.prove
 (`!s p f g:real^M->real^N.
      &0 <= p /\ f IN lspace s p /\ g IN lspace s p
      ==> (\x. f(x) - g(x)) IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:103:4:LSPACE_SUB:0", {miz|!s p (f:real^M->real^N) g. (&0 <= p /\ f IN lspace s p /\ g IN lspace s p
==> (\x. f x - g x) IN lspace s p) by SIMP_TAC [VECTOR_SUB; LSPACE_ADD; LSPACE_NEG];
|miz}));;

let LSPACE_IMP_INTEGRABLE = Miz3_inline.prove
 (`!s p f. f IN lspace s p ==> (\x. lift(norm(f x) rpow p)) integrable_on s`,
  ("@binding:Multivariate/lpspaces.ml:109:4:LSPACE_IMP_INTEGRABLE:0", {miz|!s p (f:real^?1828176->real^?1828172). (f IN lspace s p ==> (\x. lift (norm (f x) rpow p)) integrable_on s) by SIMP_TAC [lspace; IN_ELIM_THM];
|miz}));;

let LSPACE_NORM = Miz3_inline.prove
 (`!s p f. f IN lspace s p ==> (\x. lift(norm(f x))) IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:113:4:LSPACE_NORM:0", {miz|!s p (f:real^?1828220->real^?1828208). (f IN lspace s p ==> (\x. lift (norm (f x))) IN lspace s p) by (REWRITE_TAC [lspace; IN_ELIM_THM] THEN SIMP_TAC [NORM_LIFT; REAL_ABS_NORM; MEASURABLE_ON_NORM]);
|miz}));;

let LSPACE_VSUM = Miz3_inline.prove
 (`!s p f:A->real^M->real^N t.
        &0 < p /\ FINITE t /\ (!i. i IN t ==> (f i) IN lspace s p)
        ==> (\x. vsum t (\i. f i x)) IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:118:4:LSPACE_VSUM:0", {miz|!s p (f:A->real^M->real^N) t. (&0 < p /\ FINITE t /\ (forall i. i IN t ==> f i IN lspace s p)
==> (\x. vsum t (\i. f i x)) IN lspace s p)
proof
  forall s p.
      &0 < p
      ==> (forall (f :A->real^M->real^N) t.
               FINITE t
               ==> (forall i.
                        i IN t ==> (f :A->real^M->real^N) i IN lspace s p)
               ==> (\x. vsum t (\i. (f :A->real^M->real^N) i x)) IN
                   lspace s p) [sufficient]
  proof
    let s be real^M->bool;
    let p be real;
    assume &0 < p [hyp];
    let f be A->real^M->real^N;
    ((forall i. i IN {} ==> f i IN lspace s p)
     ==> (\x. vsum {} (\i. f i x)) IN lspace s p) /\
    (forall x t.
         ((forall i. i IN t ==> f i IN lspace s p)
          ==> (\x. vsum t (\i. f i x)) IN lspace s p) /\
         ~(x IN t) /\
         FINITE t
         ==> (forall i. i IN x INSERT t ==> f i IN lspace s p)
         ==> (\x'. vsum (x INSERT t) (\i. f i x')) IN lspace s p) [sufficient2] by ASM_SIMP_TAC [SUM_CLAUSES; VSUM_CLAUSES; LSPACE_0; REAL_LT_IMP_NZ; LSPACE_ADD; REAL_LT_IMP_LE; ETA_AX; IN_INSERT], hyp;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let LSPACE_MAX = prove
 (`!s p k f:real^M->real^N g:real^M->real^N.
      f IN lspace s p /\ g IN lspace s p /\ &0 < p
      ==> ((\x. lambda i. max (f x$i) (g x$i)):real^M->real^N) IN lspace s p`,
  REWRITE_TAC[lspace; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURABLE_ON_MAX] THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
  EXISTS_TAC
   `\x. lift(&(dimindex(:N)) rpow p *
             max (norm((f:real^M->real^N) x) rpow p)
                 (norm((g:real^M->real^N) x) rpow p))` THEN
  ASM_SIMP_TAC[MEASURABLE_ON_LIFT_RPOW; MEASURABLE_ON_NORM;
               MEASURABLE_ON_MAX] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MAX_1 THEN
    CONJ_TAC THEN MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[IMP_IMP; DIMINDEX_1; FORALL_1; GSYM drop; LIFT_DROP] THEN
    SIMP_TAC[RPOW_POS_LE; NORM_POS_LE];
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_MAX_RPOW; NORM_POS_LE; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[GSYM RPOW_MUL; NORM_LIFT; REAL_ABS_RPOW; REAL_ABS_NORM] THEN
    REWRITE_TAC[LIFT_DROP] THEN MATCH_MP_TAC RPOW_LE2 THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; NORM_POS_LE] THEN
    W(MP_TAC o PART_MATCH lhand NORM_LE_L1 o lhand o snd) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
    GEN_REWRITE_TAC
      (RAND_CONV o LAND_CONV o RAND_CONV) [GSYM CARD_NUMSEG_1] THEN
    MATCH_MP_TAC SUM_BOUND THEN
    SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; LAMBDA_BETA] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(REAL_ARITH
     `abs(x) <= y /\ abs(x') <= y' ==> abs(max x x') <= max y y'`) THEN
    ASM_SIMP_TAC[COMPONENT_LE_NORM]]);;

let LSPACE_MIN = prove
 (`!s p k f:real^M->real^N g:real^M->real^N.
      f IN lspace s p /\ g IN lspace s p /\ &0 < p
      ==> ((\x. lambda i. min (f x$i) (g x$i)):real^M->real^N) IN lspace s p`,
  REWRITE_TAC[lspace; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURABLE_ON_MIN] THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
  EXISTS_TAC
   `\x. lift(&(dimindex(:N)) rpow p *
             max (norm((f:real^M->real^N) x) rpow p)
                 (norm((g:real^M->real^N) x) rpow p))` THEN
  ASM_SIMP_TAC[MEASURABLE_ON_LIFT_RPOW; MEASURABLE_ON_NORM;
               MEASURABLE_ON_MIN] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MAX_1 THEN
    CONJ_TAC THEN MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[IMP_IMP; DIMINDEX_1; FORALL_1; GSYM drop; LIFT_DROP] THEN
    SIMP_TAC[RPOW_POS_LE; NORM_POS_LE];
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_MAX_RPOW; NORM_POS_LE; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[GSYM RPOW_MUL; NORM_LIFT; REAL_ABS_RPOW; REAL_ABS_NORM] THEN
    REWRITE_TAC[LIFT_DROP] THEN MATCH_MP_TAC RPOW_LE2 THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; NORM_POS_LE] THEN
    W(MP_TAC o PART_MATCH lhand NORM_LE_L1 o lhand o snd) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
    GEN_REWRITE_TAC
      (RAND_CONV o LAND_CONV o RAND_CONV) [GSYM CARD_NUMSEG_1] THEN
    MATCH_MP_TAC SUM_BOUND THEN
    SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; LAMBDA_BETA] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(REAL_ARITH
     `abs(x) <= y /\ abs(x') <= y' ==> abs(min x x') <= max y y'`) THEN
    ASM_SIMP_TAC[COMPONENT_LE_NORM]]);;

let LSPACE_BOUNDED_MEASURABLE = Miz3_inline.prove
 (`!s p f:real^M->real^N g:real^M->real^P.
        &0 < p /\ f measurable_on s /\ g IN lspace s p /\
        (!x. x IN s ==> norm(f x) <= norm(g x))
        ==> f IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:202:4:LSPACE_BOUNDED_MEASURABLE:0", {miz|!s p (f:real^M->real^N) (g:real^M->real^P). (&0 < p /\
f measurable_on s /\
g IN lspace s p /\
(forall x. x IN s ==> norm (f x) <= norm (g x))
==> f IN lspace s p)
proof
  let s be real^M->bool;
  let p be real;
  let f be real^M->real^N;
  let g be real^M->real^P;
  assume &0 < p /\
  f measurable_on s /\
  g IN lspace s p /\
  (forall x. x IN s ==> norm (f x) <= norm (g x)) [hyp];
  exists g.
      (\x. lift (norm (f x) rpow p)) measurable_on s /\
      g integrable_on s /\
      (forall x.
           x IN s
           ==> norm ((\x. lift (norm (f x) rpow p)) x) <= drop (g x)) [sufficient2]
  proof
    take \x. lift (norm (g x) rpow p);
    forall x.
        x IN s
        ==> norm (lift (norm (f x) rpow p)) <=
            drop (lift (norm (g x) rpow p)) [sufficient4]
    proof
      let x be real^M;
      assume x IN s [hyp2];
      abs (norm (f x) rpow p) <= norm (g x) rpow p [sufficient5] by (REWRITE_TAC [REAL_ABS_RPOW; REAL_ABS_NORM] THEN ASM_SIMP_TAC [RPOW_LE2; REAL_LT_IMP_LE; NORM_POS_LE]), hyp, hyp2;
    qed by REWRITE_TAC [NORM_LIFT; LIFT_DROP], sufficient5;
    (\x. lift (norm (f x) rpow p)) measurable_on s /\
    (forall x.
         x IN s
         ==> norm (lift (norm (f x) rpow p)) <=
             drop (lift (norm (g x) rpow p))) [sufficient3] by ASM_SIMP_TAC [MEASURABLE_ON_LIFT_RPOW; MEASURABLE_ON_NORM], hyp, sufficient4;
  qed by ASM_SIMP_TAC [LSPACE_IMP_INTEGRABLE], hyp, sufficient3;
  (\x. lift (norm (f x) rpow p)) integrable_on s [sufficient] by MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient2;
qed by ASM_REWRITE_TAC [lspace; IN_ELIM_THM], hyp, sufficient;
|miz}));;

let LSPACE_BOUNDED_MEASURABLE_SIMPLE = Miz3_inline.prove
 (`!s p f:real^M->real^N.
        &0 < p /\ f measurable_on s /\ measurable s /\ bounded(IMAGE f s)
        ==> f IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:216:4:LSPACE_BOUNDED_MEASURABLE_SIMPLE:0", {miz|!s p (f:real^M->real^N). (&0 < p /\ f measurable_on s /\ measurable s /\ bounded (IMAGE f s)
==> f IN lspace s p)
proof
  let s be real^M->bool;
  let p be real;
  let f be real^M->real^N;
  assume &0 < p /\ f measurable_on s /\ measurable s /\ bounded (IMAGE f s) [hyp];
  &0 < p [part] by MESON_TAC, hyp;
  f measurable_on s [part2] by MESON_TAC, hyp;
  measurable s [part3] by MESON_TAC, hyp;
  bounded (IMAGE f s) [part4] by MESON_TAC, hyp;
  forall b.
      &0 < b /\ (forall x. x IN IMAGE f s ==> norm x <= b)
      ==> (forall x. x IN s ==> norm (f x) <= abs b) [sufficient5] by (REWRITE_TAC [FORALL_IN_IMAGE] THEN SIMP_TAC [real_abs; REAL_LT_IMP_LE]), part, part2, part3;
  (exists b. &0 < b /\ (forall x. x IN IMAGE f s ==> norm x <= b))
  ==> (exists g. forall x. x IN s ==> norm (f x) <= abs g) [sufficient4] by MATCH_MP_TAC MONO_EXISTS, sufficient5;
  exists g. forall x. x IN s ==> norm (f x) <= abs g [sufficient3] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [BOUNDED_POS])), part, part2, part3, part4, sufficient4;
  exists g.
      &0 < p /\
      f measurable_on s /\
      (\a. lift g) IN lspace s p /\
      (forall x. x IN s ==> norm (f x) <= norm ((\a. lift g) x)) [sufficient2] by ASM_SIMP_TAC [LSPACE_CONST; NORM_LIFT], part, part2, part3, part4, sufficient3;
  exists (g :real^M->real^1).
      &0 < p /\
      f measurable_on s /\
      (g :real^M->real^1) IN lspace s p /\
      (forall x. x IN s ==> norm (f x) <= norm ((g :real^M->real^1) x)) [sufficient] by MATCH_MP_TAC (MESON [] `(?x. P(\a. lift x)) ==> (?x. P x)`), sufficient2;
qed by MATCH_MP_TAC
  (INST_TYPE [((parse_type "1"), (parse_type "P"))] LSPACE_BOUNDED_MEASURABLE), sufficient;
|miz}));;

let LSPACE_INTEGRABLE_PRODUCT = Miz3_inline.prove
 (`!s p q f:real^M->real^N g:real^M->real^N.
        &0 < p /\ &0 < q /\ inv(p) + inv(q) = &1 /\
        f IN lspace s p /\ g IN lspace s q
        ==> (\x. lift(norm(f x) * norm(g x))) integrable_on s`,
  ("@binding:Multivariate/lpspaces.ml:228:4:LSPACE_INTEGRABLE_PRODUCT:0", {miz|!s p q (f:real^M->real^N) (g:real^M->real^N). (&0 < p /\
&0 < q /\
inv p + inv q = &1 /\
f IN lspace s p /\
g IN lspace s q
==> (\x. lift (norm (f x) * norm (g x))) integrable_on s)
proof
  forall s p q (f :real^M->real^N) (g :real^M->real^N).
      &0 < p /\
      &0 < q /\
      inv p + inv q = &1 /\
      ((f :real^M->real^N) measurable_on s /\
       (\x. lift (norm ((f :real^M->real^N) x) rpow p)) integrable_on s) /\
      (g :real^M->real^N) measurable_on s /\
      (\x. lift (norm ((g :real^M->real^N) x) rpow q)) integrable_on s
      ==> (\x.
               lift
               (norm ((f :real^M->real^N) x) *
                norm ((g :real^M->real^N) x))) integrable_on
          s [sufficient]
  proof
    let s be real^M->bool;
    let p q be real;
    let f g be real^M->real^N;
    assume &0 < p /\
    &0 < q /\
    inv p + inv q = &1 /\
    (f measurable_on s /\ (\x. lift (norm (f x) rpow p)) integrable_on s) /\
    g measurable_on s /\
    (\x. lift (norm (g x) rpow q)) integrable_on s [hyp];
    exists g'.
        (\x. lift (norm (f x) * norm (g x))) measurable_on s /\
        g' integrable_on s /\
        (forall x.
             x IN s
             ==> norm ((\x. lift (norm (f x) * norm (g x))) x) <=
                 drop (g' x)) [sufficient2]
    proof
      take \x. lift (norm (f x) rpow p / p) + lift (norm (g x) rpow q / q);
      (\x. lift (norm (f x) * norm (g x))) measurable_on s [branch]
      proof
        (\x. lift (norm (f x))) measurable_on s /\
        (\x. lift (norm (g x))) measurable_on s [sufficient6]
        proof
          thus (\x. lift (norm (f x))) measurable_on s by MATCH_MP_TAC MEASURABLE_ON_NORM, hyp;
          thus (\x. lift (norm (g x))) measurable_on s by MATCH_MP_TAC MEASURABLE_ON_NORM, hyp;
        end;
        (\x. drop (lift (norm (f x))) % lift (norm (g x))) measurable_on s [sufficient5] by MATCH_MP_TAC MEASURABLE_ON_DROP_MUL, sufficient6;
        (\x. norm (f x) % lift (norm (g x))) measurable_on s [sufficient4] by GEN_REWRITE_TAC ((o) ((o) LAND_CONV ABS_CONV) LAND_CONV) [GSYM LIFT_DROP], hyp, sufficient5;
      qed by REWRITE_TAC [LIFT_CMUL], sufficient4;
      (\x. lift (norm (f x) rpow p / p) + lift (norm (g x) rpow q / q)) integrable_on
      s [branch2]
      proof
        (\x. inv p % lift (norm (f x) rpow p)) integrable_on s /\
        (\x. inv q % lift (norm (g x) rpow q)) integrable_on s [sufficient9]
        proof
          thus (\x. inv p % lift (norm (f x) rpow p)) integrable_on s by MATCH_MP_TAC INTEGRABLE_CMUL, hyp;
          thus (\x. inv q % lift (norm (g x) rpow q)) integrable_on s by MATCH_MP_TAC INTEGRABLE_CMUL, hyp;
        end;
        (\x. lift (inv p * norm (f x) rpow p)) integrable_on s /\
        (\x. lift (inv q * norm (g x) rpow q)) integrable_on s [sufficient8] by REWRITE_TAC [LIFT_CMUL], sufficient9;
        (\x. lift (norm (f x) rpow p / p)) integrable_on s /\
        (\x. lift (norm (g x) rpow q / q)) integrable_on s [sufficient7] by REWRITE_TAC [ONCE_REWRITE_RULE [REAL_MUL_SYM] real_div], sufficient8;
      qed by MATCH_MP_TAC INTEGRABLE_ADD, sufficient7;
      forall x.
          x IN s
          ==> norm (lift (norm (f x) * norm (g x))) <=
              drop
              (lift (norm (f x) rpow p / p) + lift (norm (g x) rpow q / q)) [branch3]
      proof
        forall x.
            x IN s
            ==> norm (f x) * norm (g x) <=
                norm (f x) rpow p / p + norm (g x) rpow q / q [sufficient10]
        proof
          let x be real^M;
          assume x IN s [hyp2];
          &0 <= norm (f x) /\
          &0 <= norm (g x) /\
          &0 < p /\
          &0 < q /\
          inv p + inv q = &1 [sufficient11] by ASM_REWRITE_TAC [NORM_POS_LE], hyp, hyp2;
        qed by MATCH_MP_TAC YOUNG_INEQUALITY, sufficient11;
      qed by REWRITE_TAC [NORM_LIFT; REAL_ABS_MUL; REAL_ABS_NORM; LIFT_DROP; DROP_ADD], sufficient10;
      (\x. lift (norm (f x) * norm (g x))) measurable_on s /\
      (\x. lift (norm (f x) rpow p / p) + lift (norm (g x) rpow q / q)) integrable_on
      s /\
      (forall x.
           x IN s
           ==> norm (lift (norm (f x) * norm (g x))) <=
               drop
               (lift (norm (f x) rpow p / p) + lift (norm (g x) rpow q / q))) [sufficient3] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
    qed by REWRITE_TAC [], sufficient3;
  qed by MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient2;
qed by REWRITE_TAC [lspace; IN_ELIM_THM], sufficient;
|miz}));;

let LSPACE_1 = Miz3_inline.prove
 (`!f:real^M->real^N s. f IN lspace s (&1) <=> f absolutely_integrable_on s`,
  ("@binding:Multivariate/lpspaces.ml:252:4:LSPACE_1:0", {miz|!(f:real^M->real^N) s. (f IN lspace s (&1) <=> f absolutely_integrable_on s) by REWRITE_TAC [ABSOLUTELY_INTEGRABLE_MEASURABLE; lspace; IN_ELIM_THM; RPOW_POW; REAL_POW_1];
|miz}));;

let LSPACE_MONO = Miz3_inline.prove
 (`!f:real^M->real^N s p q.
        f IN lspace s q /\ measurable s /\ &0 < p /\ p <= q
        ==> f IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:257:4:LSPACE_MONO:0", {miz|!(f:real^M->real^N) (s:real^M->bool) (p:real) (q:real).
    (f:real^M->real^N) IN
    (lspace:(real^M->bool)->real->(real^M->real^N)->bool)
    (s:real^M->bool)
    (q:real) /\
    (measurable:(real^M->bool)->bool) (s:real^M->bool) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
    (real_le:real->real->bool) (p:real) (q:real)
    ==> (f:real^M->real^N) IN
        (lspace:(real^M->bool)->real->(real^M->real^N)->bool)
        (s:real^M->bool)
        (p:real) [1]
proof
  !(p:real) (q:real) (f:real^M->real^N) (s:real^M->bool).
      (real_le:real->real->bool) (p:real) (q:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (p:real)
      ==> (measurable:(real^M->bool)->bool) (s:real^M->bool)
      ==> (\(x:real^M).
               (lift:real->real^1)
               ((vector_norm:real^N->real)
                ((f:real^M->real^N) (x:real^M)) rpow
                (q:real))) integrable_on
          (s:real^M->bool)
      ==> (f:real^M->real^N) measurable_on (s:real^M->bool)
      ==> (f:real^M->real^N) measurable_on (s:real^M->bool) [2]
  proof
    let p q be real;
    let f be real^M->real^N;
    let s be real^M->bool;
    assume (real_le:real->real->bool) (p:real) (q:real) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (p:real) [4];
    assume (measurable:(real^M->bool)->bool) (s:real^M->bool) [5];
    assume (\(x:real^M).
                (lift:real->real^1)
                ((vector_norm:real^N->real)
                 ((f:real^M->real^N) (x:real^M)) rpow
                 (q:real))) integrable_on
           (s:real^M->bool) [6];
    assume (f:real^M->real^N) measurable_on (s:real^M->bool) [7];
  qed by ACCEPT_TAC,7;
  !(q:real) (p:real) (f:real^M->real^N) (s:real^M->bool).
      (real_le:real->real->bool) (p:real) (q:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (p:real)
      ==> (measurable:(real^M->bool)->bool) (s:real^M->bool)
      ==> (\(x:real^M).
               (lift:real->real^1)
               ((vector_norm:real^N->real)
                ((f:real^M->real^N) (x:real^M)) rpow
                (q:real))) integrable_on
          (s:real^M->bool)
      ==> (f:real^M->real^N) measurable_on (s:real^M->bool)
      ==> (\(x:real^M).
               (lift:real->real^1)
               ((vector_norm:real^N->real)
                ((f:real^M->real^N) (x:real^M)) rpow
                (p:real))) integrable_on
          (s:real^M->bool) [8]
  proof
    let q p be real;
    let f be real^M->real^N;
    let s be real^M->bool;
    assume (real_le:real->real->bool) (p:real) (q:real) [9];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (p:real) [10];
    assume (measurable:(real^M->bool)->bool) (s:real^M->bool) [11];
    assume (\(x:real^M).
                (lift:real->real^1)
                ((vector_norm:real^N->real)
                 ((f:real^M->real^N) (x:real^M)) rpow
                 (q:real))) integrable_on
           (s:real^M->bool) [12];
    assume (f:real^M->real^N) measurable_on (s:real^M->bool) [13];
    !(x:real^M).
    (x:real^M) IN (s:real^M->bool)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)1) [14]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMP_TAC [RPOW_POS_LE; NORM_POS_LE; REAL_POS]),13,12,11,10,9;
    !(x:real^M).
    (x:real^M) IN (s:real^M->bool)
    ==> (!(i:num).
       1 <= (i:num)
       ==> (i:num) <= (dimindex:(1->bool)->num) (:1)
       ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((lift:real->real^1) ((real_of_num:num->real)1)$(i:num))) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP; DIMINDEX_1; FORALL_1; GSYM drop; LIFT_DROP]),13,12,11,10,9,14;
    (!(x:real^M) (i:num).
    (x:real^M) IN (s:real^M->bool) /\
    1 <= (i:num) /\
    (i:num) <= (dimindex:(1->bool)->num) (:1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((\(x:real^M). (lift:real->real^1) ((real_of_num:num->real)1))
    (x:real^M)$
    (i:num))) /\
    (\(x:real^M). (lift:real->real^1) ((real_of_num:num->real)1)) integrable_on
    (s:real^M->bool) [16]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; INTEGRABLE_ON_CONST])),13,12,11,10,9,15;
    (\(x:real^M). (lift:real->real^1) ((real_of_num:num->real)1)) absolutely_integrable_on
    (s:real^M->bool) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE),13,12,11,10,9,16;
    !(x:real^M).
    (x:real^M) IN (s:real^M->bool)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (q:real)) [18]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMP_TAC [RPOW_POS_LE; NORM_POS_LE; REAL_POS]),13,12,11,10,9;
    !(x:real^M).
    (x:real^M) IN (s:real^M->bool)
    ==> (!(i:num).
       1 <= (i:num)
       ==> (i:num) <= (dimindex:(1->bool)->num) (:1)
       ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((lift:real->real^1)
            ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
             (q:real))$
            (i:num))) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP; DIMINDEX_1; FORALL_1; GSYM drop; LIFT_DROP]),13,12,11,10,9,18;
    (!(x:real^M) (i:num).
    (x:real^M) IN (s:real^M->bool) /\
    1 <= (i:num) /\
    (i:num) <= (dimindex:(1->bool)->num) (:1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((\(x:real^M).
         (lift:real->real^1)
         ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
          (q:real)))
    (x:real^M)$
    (i:num))) /\
    (\(x:real^M).
    (lift:real->real^1)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (q:real))) integrable_on
    (s:real^M->bool) [20]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; INTEGRABLE_ON_CONST])),13,12,11,10,9,19;
    (\(x:real^M).
    (lift:real->real^1)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (q:real))) absolutely_integrable_on
    (s:real^M->bool) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE),13,12,11,10,9,20;
    (\(x:real^M). (lift:real->real^1) ((real_of_num:num->real)1)) absolutely_integrable_on
    (s:real^M->bool) /\
    (\(x:real^M).
    (lift:real->real^1)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (q:real))) absolutely_integrable_on
    (s:real^M->bool) [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),13,12,11,10,9,17,21;
    (\(x:real^M).
    (lift:real->real^1)
    ((real_max:real->real->real) ((real_of_num:num->real)1)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (q:real)))) absolutely_integrable_on
    (s:real^M->bool) [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MAX_1),13,12,11,10,9,22;
    (\(x:real^M).
    (lift:real->real^1)
    ((real_max:real->real->real) ((real_of_num:num->real)1)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (q:real)))) integrable_on
    (s:real^M->bool) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE),13,12,11,10,9,23;
    !(x:real^M).
    (x:real^M) IN (s:real^M->bool)
    ==> (real_le:real->real->bool)
    ((vector_norm:real^1->real)
    ((lift:real->real^1)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (p:real))))
    ((drop:real^1->real)
    ((lift:real->real^1)
    ((real_max:real->real->real) ((real_of_num:num->real)1)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (q:real))))) [25]
    proof
      let x be real^M;
      (x:real^M) IN (s:real^M->bool)
      ==> (real_le:real->real->bool)
          ((vector_norm:real^1->real)
          ((lift:real->real^1)
          ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
           (p:real))))
          ((drop:real^1->real)
          ((lift:real->real^1)
          ((real_max:real->real->real) ((real_of_num:num->real)1)
          ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
           (q:real))))) [26]
      proof
        assume (x:real^M) IN (s:real^M->bool) [27];
        (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)))
        ==> (real_le:real->real->bool)
            ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
             (p:real))
            ((real_max:real->real->real) ((real_of_num:num->real)1)
            ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
             (q:real))) [28]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)1)
                 ((vector_norm:real^N->real)
                 ((f:real^M->real^N) (x:real^M))) [29];
          (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M))) /\
          (real_le:real->real->bool) (p:real) (q:real) [30]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),13,12,11,10,9,27,29;
          (real_le:real->real->bool)
          ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
           (p:real))
          ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
           (q:real)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RPOW_MONO_LE),13,12,11,10,9,27,29,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x <= y ==> x <= max z y"))),13,12,11,10,9,27,29,31;
        (real_le:real->real->bool)
        ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)))
        ((real_of_num:num->real)1)
        ==> (real_le:real->real->bool)
            ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
             (p:real))
            ((real_max:real->real->real) ((real_of_num:num->real)1)
            ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
             (q:real))) [32]
        proof
          assume (real_le:real->real->bool)
                 ((vector_norm:real^N->real)
                 ((f:real^M->real^N) (x:real^M)))
                 ((real_of_num:num->real)1) [33];
          (real_le:real->real->bool)
          ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)))
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (p:real) [34]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),13,12,11,10,9,27,33;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M))) /\
          (real_le:real->real->bool)
          ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)))
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (p:real) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_POS_LE]),13,12,11,10,9,27,33,34;
          (real_le:real->real->bool)
          ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
           (p:real))
          ((real_of_num:num->real)1) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RPOW_1_LE),13,12,11,10,9,27,33,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x <= y ==> x <= max y z"))),13,12,11,10,9,27,33,36;
        (real_le:real->real->bool)
        ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
         (p:real))
        ((real_max:real->real->real) ((real_of_num:num->real)1)
        ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
         (q:real))) [37] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (DISJ_CASES_TAC
  (ISPECL [parse_term "&1"; parse_term "norm((f:real^M->real^N) x)"]
     REAL_LE_TOTAL)),13,12,11,10,9,27,28,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_LIFT; LIFT_DROP; REAL_ABS_RPOW; REAL_ABS_NORM]),13,12,11,10,9,27,37;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),13,12,11,10,9,26;
    (\(x:real^M).
    (lift:real->real^1)
    ((real_max:real->real->real) ((real_of_num:num->real)1)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (q:real)))) integrable_on
    (s:real^M->bool) /\
    (!(x:real^M).
    (x:real^M) IN (s:real^M->bool)
    ==> (real_le:real->real->bool)
    ((vector_norm:real^1->real)
    ((lift:real->real^1)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (p:real))))
    ((drop:real^1->real)
    ((lift:real->real^1)
    ((real_max:real->real->real) ((real_of_num:num->real)1)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (q:real)))))) [38]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),13,12,11,10,9,24,25;
    (\(x:real^M).
    (lift:real->real^1)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (p:real))) measurable_on
    (s:real^M->bool) /\
    (\(x:real^M).
    (lift:real->real^1)
    ((real_max:real->real->real) ((real_of_num:num->real)1)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (q:real)))) integrable_on
    (s:real^M->bool) /\
    (!(x:real^M).
    (x:real^M) IN (s:real^M->bool)
    ==> (real_le:real->real->bool)
    ((vector_norm:real^1->real)
    ((\(x:real^M).
         (lift:real->real^1)
         ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
          (p:real)))
    (x:real^M)))
    ((drop:real^1->real)
    ((\(x:real^M).
         (lift:real->real^1)
         ((real_max:real->real->real) ((real_of_num:num->real)1)
         ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
          (q:real))))
    (x:real^M)))) [39]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MEASURABLE_ON_LIFT_RPOW; MEASURABLE_ON_NORM])),13,12,11,10,9,38;
    ?(g:real^M->real^1).
    (\(x:real^M).
    (lift:real->real^1)
    ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
    (p:real))) measurable_on
    (s:real^M->bool) /\
    (g:real^M->real^1) integrable_on (s:real^M->bool) /\
    (!(x:real^M).
    (x:real^M) IN (s:real^M->bool)
    ==> (real_le:real->real->bool)
       ((vector_norm:real^1->real)
       ((\(x:real^M).
             (lift:real->real^1)
             ((vector_norm:real^N->real)
              ((f:real^M->real^N) (x:real^M)) rpow
              (p:real)))
       (x:real^M)))
       ((drop:real^1->real) ((g:real^M->real^1) (x:real^M)))) [40]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "\\x. lift(max (&1) (norm((f:real^M->real^N) x) rpow q))"))),13,12,11,10,9,39;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE),13,12,11,10,9,40;
  !(f:real^M->real^N) (s:real^M->bool) (p:real) (q:real).
      ((f:real^M->real^N) measurable_on (s:real^M->bool) /\
       (\(x:real^M).
            (lift:real->real^1)
            ((vector_norm:real^N->real) ((f:real^M->real^N) (x:real^M)) rpow
             (q:real))) integrable_on
       (s:real^M->bool)) /\
      (measurable:(real^M->bool)->bool) (s:real^M->bool) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
      (real_le:real->real->bool) (p:real) (q:real)
      ==> (f:real^M->real^N) measurable_on (s:real^M->bool) /\
          (\(x:real^M).
               (lift:real->real^1)
               ((vector_norm:real^N->real)
                ((f:real^M->real^N) (x:real^M)) rpow
                (p:real))) integrable_on
          (s:real^M->bool) [41]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [lspace; IN_ELIM_THM]),41;
|miz}));;

let LSPACE_INCLUSION = Miz3_inline.prove
 (`!s p q. measurable s /\ &0 < p /\ p <= q
           ==> (lspace s q :(real^M->real^N)->bool) SUBSET (lspace s p)`,
  ("@binding:Multivariate/lpspaces.ml:282:4:LSPACE_INCLUSION:0", {miz|!s p q. (measurable s /\ &0 < p /\ p <= q
==> (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s q SUBSET
    (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p)
proof
  forall s p q.
      measurable s /\ &0 < p /\ p <= q
      ==> (forall (x :real^M->real^N).
               (x :real^M->real^N) IN lspace s q
               ==> (x :real^M->real^N) IN lspace s p) [sufficient]
  proof
    let s be real^M->bool;
    let p q be real;
    assume measurable s /\ &0 < p /\ p <= q [hyp];
    let x be real^M->real^N;
    assume x IN lspace s q [hyp2];
    exists q. x IN lspace s q /\ measurable s /\ &0 < p /\ p <= q [sufficient2] by (EXISTS_TAC `q:real` THEN ASM_REWRITE_TAC []), hyp, hyp2;
  qed by MATCH_MP_TAC LSPACE_MONO, sufficient2;
qed by REWRITE_TAC [SUBSET], sufficient;
|miz}));;

let LSPACE_SUBSET = Miz3_inline.prove
 (`!(f:real^M->real^N) s t p.
        f IN lspace t p /\ lebesgue_measurable s /\ s SUBSET t
        ==> f IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:289:4:LSPACE_SUBSET:0", {miz|!(f:real^M->real^N) s t p. (f IN lspace t p /\ lebesgue_measurable s /\ s SUBSET t
==> f IN lspace s p)
proof
  now [first]
    let p be real;
    let t s be real^M->bool;
    let f be real^M->real^N;
    assume f measurable_on t [hyp];
    assume (\x. lift (norm (f x) rpow p)) absolutely_integrable_on t [hyp2];
    assume lebesgue_measurable s [hyp3];
    assume s SUBSET t [hyp4];
    thus f measurable_on s by ASM_MESON_TAC
      [MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
      ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET], hyp, hyp2, hyp3, hyp4;
  end;
  now [second]
    let t s be real^M->bool;
    let f be real^M->real^N;
    let p be real;
    assume f measurable_on t [hyp5];
    assume (\x. lift (norm (f x) rpow p)) absolutely_integrable_on t [hyp6];
    assume lebesgue_measurable s [hyp7];
    assume s SUBSET t [hyp8];
    thus (\x. lift (norm (f x) rpow p)) absolutely_integrable_on s by ASM_MESON_TAC
      [MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
      ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET], hyp5, hyp6, hyp7, hyp8;
  end;
  forall (f :real^M->real^N) s t p.
      ((f :real^M->real^N) measurable_on t /\
       (\x. lift (norm ((f :real^M->real^N) x) rpow p)) absolutely_integrable_on
       t) /\
      lebesgue_measurable s /\
      s SUBSET t
      ==> (f :real^M->real^N) measurable_on s /\
          (\x. lift (norm ((f :real^M->real^N) x) rpow p)) absolutely_integrable_on
          s [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [LSPACE_ALT; IN_ELIM_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The corresponding seminorm; Hoelder and Minkowski inequalities.           *)
(* ------------------------------------------------------------------------- *)

let lnorm = new_definition
 `lnorm s p f = drop(integral s (\x. lift(norm(f x) rpow p))) rpow (inv p)`;;

let LNORM_0 = Miz3_inline.prove
 (`!s p. ~(p = &0) ==> lnorm s p (\x. vec 0) = &0`,
  ("@binding:Multivariate/lpspaces.ml:304:4:LNORM_0:0", {miz|!s p. (~(p = &0)
==> (lnorm :(real^?1829068->bool)->real->(real^?1829068->real^?1829073)->real)
    s
    p
    (\x. vec 0) =
    &0)
proof
  let s be real^?1829068->bool;
  let p be real;
  assume ~(p = &0) [hyp];
qed by ASM_REWRITE_TAC [lnorm; NORM_0; RPOW_ZERO; LIFT_NUM; INTEGRAL_0; DROP_VEC; REAL_INV_EQ_0], hyp;
|miz}));;

let LNORM_CONST = Miz3_inline.prove
  (`!s p c:real^N.
      measurable s /\ &0 < p
      ==> lnorm s p (\x:real^M. c) = measure s rpow (inv p) * norm c`,
  ("@binding:Multivariate/lpspaces.ml:310:4:LNORM_CONST:0", {miz|!(s:real^M->bool) p (c:real^N). (measurable s /\ &0 < p
==> lnorm s p (\x. c) = measure s rpow inv p * norm c)
proof
  forall (s :real^M->bool) p (c :real^N).
      measurable (s :real^M->bool) /\ &0 < p
      ==> (measure (s :real^M->bool) * norm (c :real^N) rpow p) rpow
          inv p =
          measure (s :real^M->bool) rpow inv p * norm (c :real^N) [sufficient] by SIMP_TAC [RPOW_RPOW; NORM_POS_LE; RPOW_MUL; REAL_MUL_RINV; REAL_LT_IMP_NZ; RPOW_POW; REAL_POW_1];
qed by SIMP_TAC [lnorm; INTEGRAL_CONST_GEN; DROP_CMUL; LIFT_DROP], sufficient;
|miz}));;

let LNORM_MONO = Miz3_inline.prove
 (`!f:real^M->real^N g:real^M->real^P s t p.
        &0 <= p /\ f IN lspace s p /\ g IN lspace s p /\
        negligible t /\ (!x. x IN s DIFF t ==> norm(f x) <= norm(g x))
        ==> lnorm s p f <= lnorm s p g`,
  ("@binding:Multivariate/lpspaces.ml:318:4:LNORM_MONO:0", {miz|!(f:real^M->real^N) (g:real^M->real^P) s t p. (&0 <= p /\
f IN lspace s p /\
g IN lspace s p /\
negligible t /\
(forall x. x IN s DIFF t ==> norm (f x) <= norm (g x))
==> lnorm s p f <= lnorm s p g)
proof
  forall (f :real^M->real^N) (g :real^M->real^P) s t p.
      &0 <= p /\
      ((f :real^M->real^N) measurable_on s /\
       (\x. lift (norm ((f :real^M->real^N) x) rpow p)) integrable_on s) /\
      ((g :real^M->real^P) measurable_on s /\
       (\x. lift (norm ((g :real^M->real^P) x) rpow p)) integrable_on s) /\
      negligible t /\
      (forall x.
           x IN s DIFF t
           ==> norm ((f :real^M->real^N) x) <=
               norm ((g :real^M->real^P) x))
      ==> drop
          (integral s (\x. lift (norm ((f :real^M->real^N) x) rpow p))) rpow
          inv p <=
          drop
          (integral s (\x. lift (norm ((g :real^M->real^P) x) rpow p))) rpow
          inv p [sufficient]
  proof
    let f be real^M->real^N;
    let g be real^M->real^P;
    let s t be real^M->bool;
    let p be real;
    assume &0 <= p /\
    (f measurable_on s /\ (\x. lift (norm (f x) rpow p)) integrable_on s) /\
    (g measurable_on s /\ (\x. lift (norm (g x) rpow p)) integrable_on s) /\
    negligible t /\
    (forall x. x IN s DIFF t ==> norm (f x) <= norm (g x)) [hyp];
    (\x. lift (norm (f x) rpow p)) integrable_on s /\
    (\x. lift (norm (g x) rpow p)) integrable_on s /\
    negligible t /\
    (forall x.
         x IN s DIFF t
         ==> drop ((\x. lift (norm (f x) rpow p)) x) <=
             drop ((\x. lift (norm (g x) rpow p)) x)) [sufficient6] by (ASM_REWRITE_TAC [LIFT_DROP] THEN ASM_SIMP_TAC [RPOW_LE2; NORM_POS_LE]), hyp;
    exists t.
        (\x. lift (norm (f x) rpow p)) integrable_on s /\
        (\x. lift (norm (g x) rpow p)) integrable_on s /\
        negligible t /\
        (forall x.
             x IN s DIFF t
             ==> drop ((\x. lift (norm (f x) rpow p)) x) <=
                 drop ((\x. lift (norm (g x) rpow p)) x)) [sufficient5] by EXISTS_TAC `t:real^M->bool`, hyp, sufficient6;
    drop (integral s (\x. lift (norm (f x) rpow p))) <=
    drop (integral s (\x. lift (norm (g x) rpow p))) [sufficient4] by MATCH_MP_TAC INTEGRAL_DROP_LE_AE, sufficient5;
    &0 <= drop (integral s (\x. lift (norm (f x) rpow p))) /\
    drop (integral s (\x. lift (norm (f x) rpow p))) <=
    drop (integral s (\x. lift (norm (g x) rpow p))) [sufficient3] by ASM_SIMP_TAC [INTEGRAL_DROP_POS; LIFT_DROP; RPOW_POS_LE; NORM_POS_LE], hyp, sufficient4;
    &0 <= drop (integral s (\x. lift (norm (f x) rpow p))) /\
    drop (integral s (\x. lift (norm (f x) rpow p))) <=
    drop (integral s (\x. lift (norm (g x) rpow p))) /\
    &0 <= inv p [sufficient2] by ASM_REWRITE_TAC [REAL_LE_INV_EQ], hyp, sufficient3;
  qed by MATCH_MP_TAC RPOW_LE2, sufficient2;
qed by REWRITE_TAC [lspace; lnorm; IN_ELIM_THM], sufficient;
|miz}));;

let LNORM_NEG = Miz3_inline.prove
 (`!s p f:real^M->real^N. lnorm s p (\x. --(f x)) = lnorm s p f`,
  ("@binding:Multivariate/lpspaces.ml:330:4:LNORM_NEG:0", {miz|!s p (f:real^M->real^N). (lnorm s p (\x. --f x) = lnorm s p f) by REWRITE_TAC [lnorm; NORM_NEG];
|miz}));;

let LNORM_MUL = Miz3_inline.prove
 (`!s p f c. f IN lspace s p /\ ~(p = &0)
             ==> lnorm s p (\x. c % f x) = abs(c) * lnorm s p f`,
  ("@binding:Multivariate/lpspaces.ml:334:4:LNORM_MUL:0", {miz|!s p (f:real^?1829277->real^?1829278) c. (f IN lspace s p /\ ~(p = &0)
==> lnorm s p (\x. c % f x) = abs c * lnorm s p f)
proof
  let s be real^?1829277->bool;
  let p be real;
  let f be real^?1829277->real^?1829278;
  let c be real;
  assume f IN lspace s p /\ ~(p = &0) [hyp];
  abs c rpow p rpow inv p = abs c [sufficient5] by (ASM_SIMP_TAC [RPOW_RPOW; REAL_ABS_POS; REAL_MUL_RINV] THEN REWRITE_TAC [RPOW_POW; REAL_POW_1]), hyp;
  (*) (abs c rpow p rpow inv p) = (*) (abs c) [sufficient4] by AP_TERM_TAC, sufficient5;
  abs c rpow p rpow inv p *
  drop (integral s (\x. lift (norm (f x) rpow p))) rpow inv p =
  abs c * drop (integral s (\x. lift (norm (f x) rpow p))) rpow inv p [sufficient3] by AP_THM_TAC, hyp, sufficient4;
  drop (abs c rpow p % integral s (\x. lift (norm (f x) rpow p))) rpow
  inv p =
  abs c * drop (integral s (\x. lift (norm (f x) rpow p))) rpow inv p [sufficient2] by REWRITE_TAC [DROP_CMUL; RPOW_MUL], sufficient3;
  drop (integral s (\x. abs c rpow p % lift (norm (f x) rpow p))) rpow
  inv p =
  abs c * drop (integral s (\x. lift (norm (f x) rpow p))) rpow inv p [sufficient] by ASM_SIMP_TAC [INTEGRAL_CMUL; LSPACE_IMP_INTEGRABLE], hyp, sufficient2;
qed by REWRITE_TAC [lnorm; NORM_MUL; RPOW_MUL; LIFT_CMUL], sufficient;
|miz}));;

let LNORM_EQ_0 = Miz3_inline.prove
 (`!s p f. ~(p = &0) /\ f IN lspace s p
           ==> (lnorm s p f = &0 <=>
                negligible {x | x IN s /\ ~(f x = vec 0)})`,
  ("@binding:Multivariate/lpspaces.ml:344:4:LNORM_EQ_0:0", {miz|!s p (f:real^?1829337->real^?1829376). (~(p = &0) /\ f IN lspace s p
==> (lnorm s p f = &0 <=> negligible {x | x IN s /\ ~(f x = vec 0)}))
proof
  forall s p (f :real^?1829337->real^?1829376).
      ~(p = &0) /\
      (f :real^?1829337->real^?1829376) measurable_on s /\
      (\x. lift (norm ((f :real^?1829337->real^?1829376) x) rpow p)) integrable_on
      s
      ==> (lnorm s p (f :real^?1829337->real^?1829376) = &0 <=>
           negligible
           {x | x IN s /\ ~((f :real^?1829337->real^?1829376) x = vec 0)}) [sufficient]
  proof
    let s be real^?1829337->bool;
    let p be real;
    let f be real^?1829337->real^?1829376;
    assume ~(p = &0) /\
    f measurable_on s /\
    (\x. lift (norm (f x) rpow p)) integrable_on s [hyp];
    (((!) :(real^?1829337->bool)->bool)
     (\(x :real^?1829337).
      ((((=) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((IN) :real^?1829337->(real^?1829337->bool)->bool)
            (x :real^?1829337)) (s :real^?1829337->bool)))
         (((~) :bool->bool)
          (((!) :(num->bool)->bool)
           (\(i :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (i :num)))
               ((((<=) :num->num->bool) (i :num))
                ((dimindex :(1->bool)->num) (UNIV :1->bool)))))
             ((((=) :real->real->bool)
               ((((rpow) :real->real->real)
                 ((vector_norm :real^?1829376->real)
                  ((f :real^?1829337->real^?1829376) (x :real^?1829337))))
                (p :real)))
              (((($) :real^1->num->real)
                ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num))))
               (i :num)))))))))
       ((((/\) :bool->bool->bool)
         ((((IN) :real^?1829337->(real^?1829337->bool)->bool)
           (x :real^?1829337)) (s :real^?1829337->bool)))
        (((~) :bool->bool)
         (((!) :(num->bool)->bool)
          (\(i :num).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((<=) :num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (i :num)))
              ((((<=) :num->num->bool) (i :num))
               ((dimindex :(?1829376->bool)->num) (UNIV :?1829376->bool)))))
            ((((=) :real->real->bool)
              (((($) :real^?1829376->num->real)
                ((f :real^?1829337->real^?1829376) (x :real^?1829337)))
               (i :num)))
             (((($) :real^?1829376->num->real)
               ((vec :num->real^?1829376) ((NUMERAL :num->num) (_0 :num))))
              (i :num))))))))))) [sufficient8] by (REWRITE_TAC [FORALL_1; DIMINDEX_1; VEC_COMPONENT] THEN ASM_REWRITE_TAC [RPOW_EQ_0; NORM_EQ_0; CART_EQ; VEC_COMPONENT]), hyp;
    (((!) :(real^?1829337->bool)->bool)
     (\(x :real^?1829337).
      ((((=) :bool->bool->bool)
        ((((IN) :real^?1829337->(real^?1829337->bool)->bool)
          (x :real^?1829337))
         ((GSPEC :(real^?1829337->bool)->real^?1829337->bool)
          (\(v :real^?1829337).
           (((?) :(real^?1829337->bool)->bool)
            (\(x :real^?1829337).
             ((((SETSPEC :real^?1829337->bool->real^?1829337->bool)
                (v :real^?1829337))
               ((((/\) :bool->bool->bool)
                 ((((IN) :real^?1829337->(real^?1829337->bool)->bool)
                   (x :real^?1829337)) (s :real^?1829337->bool)))
                (((~) :bool->bool)
                 ((((=) :real^1->real^1->bool)
                   (((lambda) :(num->real)->real^1)
                    (\(i :num).
                     ((((rpow) :real->real->real)
                       ((vector_norm :real^?1829376->real)
                        ((f :real^?1829337->real^?1829376)
                         (x :real^?1829337)))) (p :real)))))
                  ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num)))))))
              (x :real^?1829337))))))))
       ((((IN) :real^?1829337->(real^?1829337->bool)->bool)
         (x :real^?1829337))
        ((GSPEC :(real^?1829337->bool)->real^?1829337->bool)
         (\(v :real^?1829337).
          (((?) :(real^?1829337->bool)->bool)
           (\(x :real^?1829337).
            ((((SETSPEC :real^?1829337->bool->real^?1829337->bool)
               (v :real^?1829337))
              ((((/\) :bool->bool->bool)
                ((((IN) :real^?1829337->(real^?1829337->bool)->bool)
                  (x :real^?1829337)) (s :real^?1829337->bool)))
               (((~) :bool->bool)
                ((((=) :real^?1829376->real^?1829376->bool)
                  ((f :real^?1829337->real^?1829376) (x :real^?1829337)))
                 ((vec :num->real^?1829376)
                  ((NUMERAL :num->num) (_0 :num))))))) (x :real^?1829337)))))))))) [sufficient7] by SIMP_TAC [IN_ELIM_THM; CART_EQ; LAMBDA_BETA], hyp, sufficient8;
    ((((=) :(real^?1829337->bool)->(real^?1829337->bool)->bool)
      ((GSPEC :(real^?1829337->bool)->real^?1829337->bool)
       (\(v :real^?1829337).
        (((?) :(real^?1829337->bool)->bool)
         (\(x :real^?1829337).
          ((((SETSPEC :real^?1829337->bool->real^?1829337->bool)
             (v :real^?1829337))
            ((((/\) :bool->bool->bool)
              ((((IN) :real^?1829337->(real^?1829337->bool)->bool)
                (x :real^?1829337)) (s :real^?1829337->bool)))
             (((~) :bool->bool)
              ((((=) :real^1->real^1->bool)
                (((lambda) :(num->real)->real^1)
                 (\(i :num).
                  ((((rpow) :real->real->real)
                    ((vector_norm :real^?1829376->real)
                     ((f :real^?1829337->real^?1829376) (x :real^?1829337))))
                   (p :real)))))
               ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num)))))))
           (x :real^?1829337)))))))
     ((GSPEC :(real^?1829337->bool)->real^?1829337->bool)
      (\(v :real^?1829337).
       (((?) :(real^?1829337->bool)->bool)
        (\(x :real^?1829337).
         ((((SETSPEC :real^?1829337->bool->real^?1829337->bool)
            (v :real^?1829337))
           ((((/\) :bool->bool->bool)
             ((((IN) :real^?1829337->(real^?1829337->bool)->bool)
               (x :real^?1829337)) (s :real^?1829337->bool)))
            (((~) :bool->bool)
             ((((=) :real^?1829376->real^?1829376->bool)
               ((f :real^?1829337->real^?1829376) (x :real^?1829337)))
              ((vec :num->real^?1829376) ((NUMERAL :num->num) (_0 :num)))))))
          (x :real^?1829337))))))) [sufficient6] by GEN_REWRITE_TAC I [EXTENSION], hyp, sufficient7;
    ((((=) :bool->bool->bool)
      ((negligible :(real^?1829337->bool)->bool)
       ((GSPEC :(real^?1829337->bool)->real^?1829337->bool)
        (\(v :real^?1829337).
         (((?) :(real^?1829337->bool)->bool)
          (\(x :real^?1829337).
           ((((SETSPEC :real^?1829337->bool->real^?1829337->bool)
              (v :real^?1829337))
             ((((/\) :bool->bool->bool)
               ((((IN) :real^?1829337->(real^?1829337->bool)->bool)
                 (x :real^?1829337)) (s :real^?1829337->bool)))
              (((~) :bool->bool)
               ((((=) :real^1->real^1->bool)
                 (((lambda) :(num->real)->real^1)
                  (\(i :num).
                   ((((rpow) :real->real->real)
                     ((vector_norm :real^?1829376->real)
                      ((f :real^?1829337->real^?1829376)
                       (x :real^?1829337)))) (p :real)))))
                ((vec :num->real^1) ((NUMERAL :num->num) (_0 :num)))))))
            (x :real^?1829337))))))))
     ((negligible :(real^?1829337->bool)->bool)
      ((GSPEC :(real^?1829337->bool)->real^?1829337->bool)
       (\(v :real^?1829337).
        (((?) :(real^?1829337->bool)->bool)
         (\(x :real^?1829337).
          ((((SETSPEC :real^?1829337->bool->real^?1829337->bool)
             (v :real^?1829337))
            ((((/\) :bool->bool->bool)
              ((((IN) :real^?1829337->(real^?1829337->bool)->bool)
                (x :real^?1829337)) (s :real^?1829337->bool)))
             (((~) :bool->bool)
              ((((=) :real^?1829376->real^?1829376->bool)
                ((f :real^?1829337->real^?1829376) (x :real^?1829337)))
               ((vec :num->real^?1829376) ((NUMERAL :num->num) (_0 :num)))))))
           (x :real^?1829337)))))))) [sufficient5] by AP_TERM_TAC, sufficient6;
    ((\x. lift (norm (f x) rpow p)) has_integral vec 0) s <=>
    negligible {x | x IN s /\ ~(f x = vec 0)} [sufficient4] by SIMP_TAC
      [HAS_INTEGRAL_NEGLIGIBLE_EQ; lift; LAMBDA_BETA; NORM_POS_LE; RPOW_POS_LE], hyp, sufficient5;
    integral s (\x. lift (norm (f x) rpow p)) = vec 0 <=>
    negligible {x | x IN s /\ ~(f x = vec 0)} [sufficient3] by ASM_SIMP_TAC [INTEGRAL_EQ_HAS_INTEGRAL], hyp, sufficient4;
    drop (integral s (\x. lift (norm (f x) rpow p))) = &0 <=>
    negligible {x | x IN s /\ ~(f x = vec 0)} [sufficient2] by REWRITE_TAC [GSYM LIFT_EQ; LIFT_NUM; LIFT_DROP], sufficient3;
  qed by ASM_SIMP_TAC [lnorm; RPOW_EQ_0; REAL_INV_EQ_0], hyp, sufficient2;
qed by REWRITE_TAC [lspace; IN_ELIM_THM], sufficient;
|miz}));;

let LNORM_POS_LE = Miz3_inline.prove
 (`!s p f. f IN lspace s p ==> &0 <= lnorm s p f`,
  ("@binding:Multivariate/lpspaces.ml:359:4:LNORM_POS_LE:0", {miz|!s p (f:real^?1829397->real^?1829398). (f IN lspace s p ==> &0 <= lnorm s p f)
proof
  forall s p (f :real^?1829397->real^?1829398).
      (f :real^?1829397->real^?1829398) measurable_on s /\
      (\x. lift (norm ((f :real^?1829397->real^?1829398) x) rpow p)) integrable_on
      s
      ==> &0 <=
          drop
          (integral s
          (\x. lift (norm ((f :real^?1829397->real^?1829398) x) rpow p))) rpow
          inv p [sufficient]
  proof
    let s be real^?1829397->bool;
    let p be real;
    let f be real^?1829397->real^?1829398;
    assume f measurable_on s /\ (\x. lift (norm (f x) rpow p)) integrable_on s [hyp];
    (\x. lift (norm (f x) rpow p)) integrable_on s /\
    (forall x. x IN s ==> &0 <= drop ((\x. lift (norm (f x) rpow p)) x)) [sufficient3] by ASM_SIMP_TAC [LIFT_DROP; NORM_POS_LE; RPOW_POS_LE], hyp;
    &0 <= drop (integral s (\x. lift (norm (f x) rpow p))) [sufficient2] by MATCH_MP_TAC INTEGRAL_DROP_POS, sufficient3;
  qed by MATCH_MP_TAC RPOW_POS_LE, sufficient2;
qed by SIMP_TAC [lspace; IN_ELIM_THM; lnorm], sufficient;
|miz}));;

let LNORM_NORM = Miz3_inline.prove
 (`!s p f. lnorm s p (\x. lift(norm(f x))) = lnorm s p f`,
  ("@binding:Multivariate/lpspaces.ml:365:4:LNORM_NORM:0", {miz|!s p (f:real^?1829428->real^?1829440). (lnorm s p (\x. lift (norm (f x))) = lnorm s p f) by REWRITE_TAC [lnorm; NORM_LIFT; REAL_ABS_NORM];
|miz}));;

let LNORM_RPOW = Miz3_inline.prove
 (`!s p f:real^M->real^N.
        f IN lspace s p /\ ~(p = &0)
        ==> (lnorm s p f) rpow p =
            drop(integral s (\x. lift(norm(f x) rpow p)))`,
  ("@binding:Multivariate/lpspaces.ml:369:4:LNORM_RPOW:0", {miz|!s p (f:real^M->real^N). (f IN lspace s p /\ ~(p = &0)
==> lnorm s p f rpow p =
    drop (integral s (\x. lift (norm (f x) rpow p))))
proof
  let s be real^M->bool;
  let p be real;
  let f be real^M->real^N;
  assume f IN lspace s p /\ ~(p = &0) [hyp];
  drop (integral s (\x. lift (norm (f x) rpow p))) rpow inv p rpow p =
  drop (integral s (\x. lift (norm (f x) rpow p))) [sufficient] by ASM_SIMP_TAC [INTEGRAL_DROP_POS; LIFT_DROP; NORM_POS_LE; RPOW_RPOW; LSPACE_IMP_INTEGRABLE; RPOW_POS_LE; REAL_MUL_LINV; RPOW_POW; REAL_POW_1], hyp;
qed by REWRITE_TAC [lnorm], sufficient;
|miz}));;

let INTEGRAL_LNORM_RPOW = Miz3_inline.prove
 (`!s p f:real^M->real^N.
        f IN lspace s p /\ ~(p = &0)
        ==> integral s (\x. lift(norm(f x) rpow p)) =
            lift((lnorm s p f) rpow p)`,
  ("@binding:Multivariate/lpspaces.ml:379:4:INTEGRAL_LNORM_RPOW:0", {miz|!s p (f:real^M->real^N). (f IN lspace s p /\ ~(p = &0)
==> integral s (\x. lift (norm (f x) rpow p)) =
    lift (lnorm s p f rpow p)) by SIMP_TAC [GSYM DROP_EQ; LIFT_DROP; LNORM_RPOW];
|miz}));;

let HOELDER_INEQUALITY = Miz3_inline.prove
 (`!s p q f:real^M->real^N g:real^M->real^N.
        &0 < p /\ &0 < q /\ inv(p) + inv(q) = &1 /\
        f IN lspace s p /\ g IN lspace s q
        ==> drop(integral s (\x. lift(norm(f x) * norm(g x))))
              <= lnorm s p f * lnorm s q g`,
  ("@binding:Multivariate/lpspaces.ml:386:4:HOELDER_INEQUALITY:0", {miz|!s p q (f:real^M->real^N) (g:real^M->real^N). (&0 < p /\
&0 < q /\
inv p + inv q = &1 /\
f IN lspace s p /\
g IN lspace s q
==> drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
    lnorm s p f * lnorm s q g)
proof
  now [sufficient2]
    let p q be real;
    let f g be real^M->real^N;
    let s be real^M->bool;
    thus (&0 < p /\
     &0 < q /\
     inv p + inv q = &1 /\
     f IN lspace s p /\
     g IN lspace s q
     ==> (\x. lift (norm (f x) * norm (g x))) integrable_on s)
    ==> &0 < p /\
        &0 < q /\
        inv p + inv q = &1 /\
        f IN lspace s p /\
        g IN lspace s q
    ==> drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
        lnorm s p f * lnorm s q g
    proof
      now [sufficient3]
        assume &0 < p [hyp];
        assume &0 < q [hyp2];
        assume inv p + inv q = &1 [hyp3];
        assume f IN lspace s p [hyp4];
        assume g IN lspace s q [hyp5];
        thus (&0 < p /\
         &0 < q /\
         inv p + inv q = &1 /\
         f IN lspace s p /\
         g IN lspace s q
         ==> (\x. lift (norm (f x) * norm (g x))) integrable_on s)
        ==> drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
            lnorm s p f * lnorm s q g
        proof
          (\x. lift (norm (f x) * norm (g x))) integrable_on s
          ==> drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
              lnorm s p f * lnorm s q g [sufficient4]
          proof
            assume (\x. lift (norm (f x) * norm (g x))) integrable_on s [hyp6];
            &0 <= lnorm s p f /\ &0 <= lnorm s q g [first] by ASM_SIMP_TAC [LNORM_POS_LE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
            &0 <= lnorm s p f /\ &0 <= lnorm s q g
            ==> drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
                lnorm s p f * lnorm s q g [second]
            proof
              now [sufficient6]
                assume &0 < lnorm s p f [hyp7];
                assume &0 < lnorm s q g [hyp8];
                thus drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
                lnorm s p f * lnorm s q g
                proof
                  exists y.
                      drop
                      (integral s
                      (\x.
                           (inv (lnorm s p f) * inv (lnorm s q g)) %
                           lift (norm (f x) * norm (g x)))) <=
                      y /\
                      y <= &1 [sufficient13]
                  proof
                    take drop
                    (integral s
                    (\x.
                         lift
                         (norm (inv (lnorm s p f) % f x) rpow p / p +
                          norm (inv (lnorm s q g) % g x) rpow q / q)));
                    thus drop
                    (integral s
                    (\x.
                         (inv (lnorm s p f) * inv (lnorm s q g)) %
                         lift (norm (f x) * norm (g x)))) <=
                    drop
                    (integral s
                    (\x.
                         lift
                         (norm (inv (lnorm s p f) % f x) rpow p / p +
                          norm (inv (lnorm s q g) % g x) rpow q / q)))
                    proof
                      (\x.
                           lift
                           (norm (inv (lnorm s p f) % f x) rpow p / p +
                            norm (inv (lnorm s q g) % g x) rpow q / q)) integrable_on
                      s /\
                      (forall x.
                           x IN s
                           ==> drop
                               ((inv (lnorm s p f) * inv (lnorm s q g)) %
                                lift (norm (f x) * norm (g x))) <=
                               norm (inv (lnorm s p f) % f x) rpow p / p +
                               norm (inv (lnorm s q g) % g x) rpow q / q) [sufficient22]
                      proof
                        thus (\x.
                             lift
                             (norm (inv (lnorm s p f) % f x) rpow p / p +
                              norm (inv (lnorm s q g) % g x) rpow q / q)) integrable_on
                        s
                        proof
                          (\x. lift ((abs (inv (lnorm s p f)) rpow p * norm (f x) rpow p) / p)) integrable_on
                          s /\
                          (\x. lift ((abs (inv (lnorm s q g)) rpow q * norm (g x) rpow q) / q)) integrable_on
                          s [sufficient29] by (REWRITE_TAC [ONCE_REWRITE_RULE [REAL_MUL_SYM] real_div] THEN ASM_SIMP_TAC [LSPACE_IMP_INTEGRABLE; INTEGRABLE_CMUL; LIFT_CMUL]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
                          (\x. lift (norm (inv (lnorm s p f) % f x) rpow p / p)) integrable_on s /\
                          (\x. lift (norm (inv (lnorm s q g) % g x) rpow q / q)) integrable_on s [sufficient28] by REWRITE_TAC [NORM_MUL; RPOW_MUL], sufficient29;
                          (\x.
                               lift (norm (inv (lnorm s p f) % f x) rpow p / p) +
                               lift (norm (inv (lnorm s q g) % g x) rpow q / q)) integrable_on
                          s [sufficient27] by MATCH_MP_TAC INTEGRABLE_ADD, sufficient28;
                        qed by REWRITE_TAC [LIFT_ADD], sufficient27;
                        thus forall x.
                            x IN s
                            ==> drop
                                ((inv (lnorm s p f) * inv (lnorm s q g)) %
                                 lift (norm (f x) * norm (g x))) <=
                                norm (inv (lnorm s p f) % f x) rpow p / p +
                                norm (inv (lnorm s q g) % g x) rpow q / q
                        proof
                          forall x.
                              x IN s
                              ==> (inv (lnorm s p f) * norm (f x)) *
                                  inv (lnorm s q g) *
                                  norm (g x) <=
                                  (inv (lnorm s p f) * norm (f x)) rpow p / p +
                                  (inv (lnorm s q g) * norm (g x)) rpow q / q [sufficient25]
                          proof
                            let x be real^M;
                            assume x IN s [hyp9];
                            &0 <= inv (lnorm s p f) * norm (f x) /\
                            &0 <= inv (lnorm s q g) * norm (g x) /\
                            &0 < p /\
                            &0 < q /\
                            inv p + inv q = &1 [sufficient26] by ASM_SIMP_TAC [REAL_LE_MUL; NORM_POS_LE; LNORM_POS_LE; REAL_LE_INV_EQ], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                          qed by MATCH_MP_TAC YOUNG_INEQUALITY, sufficient26;
                          forall x.
                              x IN s
                              ==> (inv (lnorm s p f) * inv (lnorm s q g)) *
                                  norm (f x) *
                                  norm (g x) <=
                                  (inv (lnorm s p f) * norm (f x)) rpow p / p +
                                  (inv (lnorm s q g) * norm (g x)) rpow q / q [sufficient24] by ONCE_REWRITE_TAC
                            [REAL_ARITH `(a * b) * (c * d:real) = (a * c) * (b * d)`], sufficient25;
                          forall x.
                              x IN s
                              ==> (inv (lnorm s p f) * inv (lnorm s q g)) *
                                  norm (f x) *
                                  norm (g x) <=
                                  (inv (abs (lnorm s p f)) * norm (f x)) rpow p / p +
                                  (inv (abs (lnorm s q g)) * norm (g x)) rpow q / q [sufficient23] by ASM_SIMP_TAC [real_abs; LNORM_POS_LE; REAL_LT_IMP_NZ], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient24;
                        qed by REWRITE_TAC [DROP_CMUL; LIFT_DROP; NORM_MUL; REAL_ABS_INV], sufficient23;
                      end;
                      (\x.
                           (inv (lnorm s p f) * inv (lnorm s q g)) %
                           lift (norm (f x) * norm (g x))) integrable_on
                      s /\
                      (\x.
                           lift
                           (norm (inv (lnorm s p f) % f x) rpow p / p +
                            norm (inv (lnorm s q g) % g x) rpow q / q)) integrable_on
                      s /\
                      (forall x.
                           x IN s
                           ==> drop
                               ((\x.
                                     (inv (lnorm s p f) * inv (lnorm s q g)) %
                                     lift (norm (f x) * norm (g x)))
                               x) <=
                               drop
                               ((\x.
                                     lift
                                     (norm (inv (lnorm s p f) % f x) rpow p / p +
                                      norm (inv (lnorm s q g) % g x) rpow q / q))
                               x)) [sufficient21] by ASM_SIMP_TAC [LIFT_DROP; INTEGRABLE_CMUL], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient22;
                    qed by MATCH_MP_TAC INTEGRAL_DROP_LE, sufficient21;
                    thus drop
                    (integral s
                    (\x.
                         lift
                         (norm (inv (lnorm s p f) % f x) rpow p / p +
                          norm (inv (lnorm s q g) % g x) rpow q / q))) <=
                    &1
                    proof
                      (inv p * inv (lnorm s p f rpow p)) * lnorm s p f rpow p +
                      (inv q * inv (lnorm s q g rpow q)) * lnorm s q g rpow q <=
                      &1 [sufficient20] by (ASM_SIMP_TAC
                        [GSYM REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ; RPOW_POS_LT] THEN ASM_REWRITE_TAC [REAL_MUL_RID; REAL_LE_REFL]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
                      drop
                      ((inv p * inv (lnorm s p f rpow p)) % lift (lnorm s p f rpow p) +
                       (inv q * inv (lnorm s q g rpow q)) % lift (lnorm s q g rpow q)) <=
                      &1 [sufficient19] by REWRITE_TAC [DROP_ADD; DROP_CMUL; LIFT_DROP], sufficient20;
                      drop
                      ((inv p * inv (lnorm s p f rpow p)) %
                       integral s (\x. lift (norm (f x) rpow p)) +
                       (inv q * inv (lnorm s q g rpow q)) %
                       integral s (\x. lift (norm (g x) rpow q))) <=
                      &1 [sufficient18] by ASM_SIMP_TAC [INTEGRAL_LNORM_RPOW; REAL_LT_IMP_NZ], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient19;
                      drop
                      ((inv p * inv (abs (lnorm s p f)) rpow p) %
                       integral s (\x. lift (norm (f x) rpow p)) +
                       (inv q * inv (abs (lnorm s q g)) rpow q) %
                       integral s (\x. lift (norm (g x) rpow q))) <=
                      &1 [sufficient17] by ASM_SIMP_TAC [REAL_ARITH `&0 < x ==> abs x = x`; RPOW_INV], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient18;
                      drop
                      (integral s
                      (\x.
                           (inv p * abs (inv (lnorm s p f)) rpow p) %
                           lift (norm (f x) rpow p) +
                           (inv q * abs (inv (lnorm s q g)) rpow q) %
                           lift (norm (g x) rpow q))) <=
                      &1 [sufficient16] by ASM_SIMP_TAC
                        [INTEGRAL_ADD;
                        INTEGRABLE_CMUL;
                        INTEGRAL_CMUL;
                        LSPACE_IMP_INTEGRABLE;
                        REAL_ABS_INV], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient17;
                      drop
                      (integral s
                      (\x.
                           lift (inv p * abs (inv (lnorm s p f)) rpow p * norm (f x) rpow p) +
                           lift (inv q * abs (inv (lnorm s q g)) rpow q * norm (g x) rpow q))) <=
                      &1 [sufficient15] by REWRITE_TAC [LIFT_CMUL; VECTOR_MUL_ASSOC], sufficient16;
                      drop
                      (integral s
                      (\x.
                           lift ((abs (inv (lnorm s p f)) rpow p * norm (f x) rpow p) / p) +
                           lift ((abs (inv (lnorm s q g)) rpow q * norm (g x) rpow q) / q))) <=
                      &1 [sufficient14] by REWRITE_TAC [ONCE_REWRITE_RULE [REAL_MUL_SYM] real_div], sufficient15;
                    qed by REWRITE_TAC [LIFT_ADD; NORM_MUL; LIFT_CMUL; RPOW_MUL], sufficient14;
                  end;
                  drop
                  (integral s
                  (\x.
                       (inv (lnorm s p f) * inv (lnorm s q g)) %
                       lift (norm (f x) * norm (g x)))) <=
                  &1 [sufficient12] by MATCH_MP_TAC REAL_LE_TRANS, sufficient13;
                  drop
                  (integral s
                  (\x. inv (lnorm s p f * lnorm s q g) % lift (norm (f x) * norm (g x)))) <=
                  &1 [sufficient11] by REWRITE_TAC [REAL_INV_MUL], sufficient12;
                  drop
                  (inv (lnorm s p f * lnorm s q g) %
                   integral s (\x. lift (norm (f x) * norm (g x)))) <=
                  &1 [sufficient10] by ASM_SIMP_TAC [GSYM INTEGRAL_CMUL], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient11;
                  inv (lnorm s p f * lnorm s q g) *
                  drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
                  &1 [sufficient9] by REWRITE_TAC [GSYM DROP_CMUL], sufficient10;
                  drop (integral s (\x. lift (norm (f x) * norm (g x)))) /
                  (lnorm s p f * lnorm s q g) <=
                  &1 [sufficient8] by REWRITE_TAC [ONCE_REWRITE_RULE [REAL_MUL_SYM] real_div], sufficient9;
                  drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
                  &1 * lnorm s p f * lnorm s q g [sufficient7] by ASM_SIMP_TAC [GSYM REAL_LE_LDIV_EQ; REAL_LT_MUL], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient8;
                qed by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient7;
              end;
              &0 <= lnorm s p f
              ==> &0 <= lnorm s q g
              ==> drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
                  lnorm s p f * lnorm s q g [sufficient5] by REPEAT
                (thenl_
                   (then_
                      (GEN_REWRITE_TAC LAND_CONV
                         [REAL_ARITH `&0 <= x <=> x = &0 \/ &0 < x`])
                      (DISCH_THEN (DISJ_CASES_THEN2 MP_TAC ASSUME_TAC)))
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
                                                 (ASM_SIMP_TAC [LNORM_EQ_0; REAL_LT_IMP_NZ])
                                                 (REPEAT DISCH_TAC))
                                              (MATCH_MP_TAC
                                                 (REAL_ARITH
                                                    `&0 <= y /\ x = &0 ==> x <= y`)))
                                           (ASM_SIMP_TAC
                                              [REAL_LE_MUL;
                                              LNORM_POS_LE;
                                              GSYM LIFT_EQ;
                                              LIFT_DROP]))
                                        (ASM_SIMP_TAC [INTEGRAL_EQ_HAS_INTEGRAL; LIFT_NUM]))
                                     (SIMP_TAC
                                        [HAS_INTEGRAL_NEGLIGIBLE_EQ;
                                        lift;
                                        LAMBDA_BETA;
                                        NORM_POS_LE;
                                        REAL_LE_MUL]))
                                  (FIRST_X_ASSUM
                                     ((o) MATCH_MP_TAC
                                        (MATCH_MP
                                           (REWRITE_RULE [IMP_CONJ] NEGLIGIBLE_SUBSET)))))
                               (SIMP_TAC [CART_EQ; SUBSET; IN_ELIM_THM; LAMBDA_BETA]))
                            (REWRITE_TAC [DIMINDEX_1; FORALL_1; VEC_COMPONENT]))
                         (REWRITE_TAC [REAL_ENTIRE; CART_EQ; NORM_EQ_0; VEC_COMPONENT]))
                      (MESON_TAC []);
                   ALL_TAC]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient6;
            qed by REWRITE_TAC [IMP_CONJ], sufficient5;
          qed by SUBGOAL_THEN
            `&0 <= lnorm s p (f:real^M->real^N) /\
                          &0 <= lnorm s q (g:real^M->real^N)`
            MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, first, second;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient4;
      end;
    qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient3;
  end;
  (forall s p q (f :real^M->real^N) (g :real^M->real^N).
       &0 < p /\
       &0 < q /\
       inv p + inv q = &1 /\
       (f :real^M->real^N) IN lspace s p /\
       (g :real^M->real^N) IN lspace s q
       ==> (\x.
                lift
                (norm ((f :real^M->real^N) x) *
                 norm ((g :real^M->real^N) x))) integrable_on
           s)
  ==> (forall s p q (f :real^M->real^N) (g :real^M->real^N).
           &0 < p /\
           &0 < q /\
           inv p + inv q = &1 /\
           (f :real^M->real^N) IN lspace s p /\
           (g :real^M->real^N) IN lspace s q
           ==> drop
               (integral s
               (\x.
                    lift
                    (norm ((f :real^M->real^N) x) *
                     norm ((g :real^M->real^N) x)))) <=
               lnorm s p (f :real^M->real^N) *
               lnorm s q (g :real^M->real^N)) [sufficient] by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by MP_TAC LSPACE_INTEGRABLE_PRODUCT, sufficient;
|miz}));;

let HOELDER_INEQUALITY_FULL = Miz3_inline.prove
 (`!s p q f:real^M->real^N g:real^M->real^N.
        &0 < p /\ &0 < q /\ inv(p) + inv(q) = &1 /\
        f IN lspace s p /\ g IN lspace s q
        ==> (\x. lift(norm(f x) * norm(g x))) integrable_on s /\
            drop(integral s (\x. lift(norm(f x) * norm(g x))))
              <= lnorm s p f * lnorm s q g`,
  ("@binding:Multivariate/lpspaces.ml:448:4:HOELDER_INEQUALITY_FULL:0", {miz|!s p q (f:real^M->real^N) (g:real^M->real^N). (&0 < p /\
&0 < q /\
inv p + inv q = &1 /\
f IN lspace s p /\
g IN lspace s q
==> (\x. lift (norm (f x) * norm (g x))) integrable_on s /\
    drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
    lnorm s p f * lnorm s q g)
proof
  let s be real^M->bool;
  let p q be real;
  let f g be real^M->real^N;
  assume &0 < p /\
  &0 < q /\
  inv p + inv q = &1 /\
  f IN lspace s p /\
  g IN lspace s q [hyp];
  now [sufficient]
    assume (\x. lift (norm (f x) * norm (g x))) integrable_on s [hyp2];
    thus (\x. lift (norm (f x) * norm (g x))) integrable_on s /\
    drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
    lnorm s p f * lnorm s q g by ASM_SIMP_TAC [HOELDER_INEQUALITY], hyp, hyp2;
  end;
qed by FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP LSPACE_INTEGRABLE_PRODUCT)), hyp, sufficient;
|miz}));;

let LNORM_TRIANGLE = prove
 (`!s p f:real^M->real^N g:real^M->real^N.
        f IN lspace s p /\ g IN lspace s p /\ &1 <= p
        ==> lnorm s p (\x. f x + g x) <= lnorm s p f + lnorm s p g`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `p = &1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[lnorm;
      MESON[RPOW_POW; REAL_POW_1; REAL_INV_1] `x rpow (inv(&1)) = x`;
      GSYM DROP_ADD; GSYM INTEGRAL_ADD; LSPACE_IMP_INTEGRABLE] THEN
    MATCH_MP_TAC INTEGRAL_DROP_LE_MEASURABLE THEN
    ASM_SIMP_TAC[LSPACE_IMP_INTEGRABLE; INTEGRABLE_ADD] THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1; LIFT_DROP; DROP_ADD] THEN
    REWRITE_TAC[NORM_POS_LE; NORM_TRIANGLE] THEN
    MATCH_MP_TAC MEASURABLE_ON_NORM THEN MATCH_MP_TAC MEASURABLE_ON_ADD THEN
    RULE_ASSUM_TAC(REWRITE_RULE[lspace; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 < p` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lnorm s p (\x. (f:real^M->real^N) x + g x)` MP_TAC THENL
   [ASM_SIMP_TAC[LNORM_POS_LE; LSPACE_ADD; REAL_ARITH `&1 <= p ==> &0 <= p`];
    GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `&0 <= x <=> x = &0 \/ &0 < x`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[LNORM_POS_LE; REAL_LE_ADD]] THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
  EXISTS_TAC `lnorm s p (\x. (f:real^M->real^N) x + g x) rpow (p - &1)` THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM REAL_POW_1] THEN
  ASM_SIMP_TAC[GSYM RPOW_POW; GSYM RPOW_ADD] THEN
  ASM_SIMP_TAC[LSPACE_ADD; LNORM_RPOW; REAL_ARITH `p - &1 + &1 = p`;
               REAL_ARITH `&1 <= p ==> &0 <= p /\ ~(p = &0)`] THEN
  CONV_TAC(LAND_CONV(SUBS_CONV[REAL_ARITH `p = &1 + (p - &1)`])) THEN
  ASM_SIMP_TAC[RPOW_ADD_ALT; NORM_POS_LE; REAL_ARITH
   `&1 <= p ==> &1 + p - &1 = &0 ==> p - &1 = &0`] THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN
  MP_TAC(ISPECL
   [`s:real^M->bool`; `p:real`; `p / (p - &1)`;
    `\x. lift(norm((g:real^M->real^N) x))`;
    `\x. lift(norm((f:real^M->real^N)(x) + g(x)) rpow (p - &1))`]
        HOELDER_INEQUALITY_FULL) THEN
  MP_TAC(ISPECL
   [`s:real^M->bool`; `p:real`; `p / (p - &1)`;
    `\x. lift(norm((f:real^M->real^N) x))`;
    `\x. lift(norm((f:real^M->real^N)(x) + g(x)) rpow (p - &1))`]
        HOELDER_INEQUALITY_FULL) THEN
  ASM_SIMP_TAC[LSPACE_NORM; REAL_LT_DIV; REAL_SUB_LT;
               REAL_ARITH `&1 < p ==> &0 < p`;
               REAL_FIELD `&1 < p ==> inv(p) + inv(p / (p - &1)) = &1`] THEN
  MATCH_MP_TAC(TAUT
    `p /\ (q ==> r ==> s) ==> (p ==> q) ==> (p ==> r) ==> s`) THEN
  CONJ_TAC THENL
   [SIMP_TAC[lspace; IN_ELIM_THM; NORM_LIFT; REAL_ABS_NORM; REAL_ABS_RPOW;
             RPOW_RPOW; NORM_POS_LE] THEN
    ASM_SIMP_TAC[REAL_FIELD `&1 < p ==> (p - &1) * p / (p - &1) = p`] THEN
    ASM_SIMP_TAC[LSPACE_IMP_INTEGRABLE; LSPACE_ADD;
                 REAL_ARITH `&1 < p ==> &0 <= p`] THEN
    MATCH_MP_TAC MEASURABLE_ON_LIFT_RPOW THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    SUBGOAL_THEN `((\x. f x + g x):real^M->real^N) IN lspace s p` MP_TAC THENL
     [ASM_SIMP_TAC[LSPACE_ADD; REAL_ARITH `&1 < p ==> &0 <= p`];
      SIMP_TAC[lspace; IN_ELIM_THM; MEASURABLE_ON_NORM]];
    ALL_TAC] THEN
  REWRITE_TAC[NORM_LIFT; REAL_ABS_NORM; LNORM_NORM; REAL_ABS_RPOW] THEN
  MATCH_MP_TAC(TAUT
   `(p1 /\ p2 ==> b1 /\ b2 ==> c) ==> p1 /\ b1 ==> p2 /\ b2 ==> c`) THEN
  STRIP_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_ADD2) THEN
  ASM_SIMP_TAC[GSYM DROP_ADD; GSYM INTEGRAL_ADD] THEN
  SUBGOAL_THEN
   `lnorm s (p / (p - &1)) (\x. lift(norm (f x + g x) rpow (p - &1))) =
    lnorm s p (\x. (f:real^M->real^N) x + g x) rpow (p - &1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[lnorm] THEN
    ASM_SIMP_TAC[RPOW_RPOW; INTEGRAL_DROP_POS; LIFT_DROP; NORM_POS_LE;
                 NORM_LIFT; REAL_ABS_NORM; REAL_ABS_RPOW] THEN
    ASM_SIMP_TAC[REAL_FIELD `&1 < p ==> (p - &1) * p / (p - &1) = p`] THEN
    REWRITE_TAC[REAL_INV_DIV] THEN REWRITE_TAC[real_div] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN MATCH_MP_TAC(GSYM RPOW_RPOW) THEN
    MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    ASM_SIMP_TAC[LIFT_DROP; RPOW_POS_LE; NORM_POS_LE; LSPACE_IMP_INTEGRABLE;
                 LSPACE_ADD; REAL_ARITH `&1 < p ==> &0 <= p`];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `i2 <= i1 ==> i1 <= f * y + g * y ==> i2 <= y * (f + g)`) THEN
  MATCH_MP_TAC INTEGRAL_DROP_LE_MEASURABLE THEN
  ASM_SIMP_TAC[INTEGRABLE_ADD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURABLE_ON_LIFT_MUL THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC MEASURABLE_ON_LIFT_RPOW THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC]] THEN
    (SUBGOAL_THEN `((\x. f x + g x):real^M->real^N) IN lspace s p` MP_TAC THENL
      [ASM_SIMP_TAC[LSPACE_ADD; REAL_ARITH `&1 < p ==> &0 <= p`];
       SIMP_TAC[lspace; IN_ELIM_THM; MEASURABLE_ON_NORM]]);
    REWRITE_TAC[GSYM REAL_ADD_RDISTRIB; LIFT_DROP; DROP_ADD] THEN
    SIMP_TAC[NORM_TRIANGLE; REAL_LE_RMUL; NORM_POS_LE; RPOW_POS_LE;
             REAL_LE_MUL]]);;

let VSUM_LNORM = Miz3_inline.prove
 (`!s p f:A->real^M->real^N t.
        &1 <= p /\ FINITE t /\ (!i. i IN t ==> (f i) IN lspace s p)
        ==> lnorm s p (\x. vsum t (\i. f i x)) <= sum t (\i. lnorm s p (f i))`,
  ("@binding:Multivariate/lpspaces.ml:553:4:VSUM_LNORM:0", {miz|!s p (f:A->real^M->real^N) t. (&1 <= p /\ FINITE t /\ (forall i. i IN t ==> f i IN lspace s p)
==> lnorm s p (\x. vsum t (\i. f i x)) <= sum t (\i. lnorm s p (f i)))
proof
  forall s p.
      &1 <= p
      ==> (forall (f :A->real^M->real^N) t.
               FINITE t
               ==> (forall i.
                        i IN t ==> (f :A->real^M->real^N) i IN lspace s p)
               ==> lnorm s p
                   (\x. vsum t (\i. (f :A->real^M->real^N) i x)) <=
                   sum t (\i. lnorm s p ((f :A->real^M->real^N) i))) [sufficient]
  proof
    let s be real^M->bool;
    let p be real;
    assume &1 <= p [hyp];
    let f be A->real^M->real^N;
    now [sufficient4]
      let i be A;
      let u be A->bool;
      thus ((forall i. i IN u ==> f i IN lspace s p)
       ==> lnorm s p (\x. vsum u (\i. f i x)) <= sum u (\i. lnorm s p (f i))) /\
      ~(i IN u) /\
      FINITE u
      ==> (forall i'. i' IN i INSERT u ==> f i' IN lspace s p)
      ==> lnorm s p (\x. f i x + vsum u (\i. f i x)) <=
          lnorm s p (f i) + sum u (\i. lnorm s p (f i))
      proof
        now [sufficient6]
          assume forall i'. i' = i \/ i' IN u ==> f i' IN lspace s p [hyp2];
          thus ((forall i. i IN u ==> f i IN lspace s p)
           ==> lnorm s p (\x. vsum u (\i. f i x)) <= sum u (\i. lnorm s p (f i))) /\
          ~(i IN u) /\
          FINITE u
          ==> lnorm s p (\x. f i x + vsum u (\i. f i x)) <=
              lnorm s p (f i) + sum u (\i. lnorm s p (f i))
          proof
            now [sufficient8]
              assume ~(i IN u) /\ FINITE u [hyp3];
              thus lnorm s p (\x. vsum u (\i. f i x)) <= sum u (\i. lnorm s p (f i))
              ==> lnorm s p (\x. f i x + vsum u (\i. f i x)) <=
                  lnorm s p (f i) + sum u (\i. lnorm s p (f i))
              proof
                ((\x. f i x) IN lspace s p /\
                 (\x. vsum u (\i. f i x)) IN lspace s p /\
                 &1 <= p
                 ==> lnorm s p (\x. f i x + vsum u (\i. f i x)) <=
                     lnorm s p (\x. f i x) + lnorm s p (\x. vsum u (\i. f i x)))
                ==> lnorm s p (\x. f i x + vsum u (\i. f i x)) <=
                    lnorm s p (f i) + lnorm s p (\x. vsum u (\i. f i x)) [sufficient10] by ASM_SIMP_TAC
                  [ETA_AX; LSPACE_VSUM; REAL_ARITH `&1 <= p ==> &0 < p`], hyp, hyp2, hyp3;
                lnorm s p (\x. f i x + vsum u (\i. f i x)) <=
                lnorm s p (f i) + lnorm s p (\x. vsum u (\i. f i x)) [sufficient9] by W
                  ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) LNORM_TRIANGLE)) lhand)
                     snd), hyp, hyp2, hyp3, sufficient10;
              qed by MATCH_MP_TAC (REAL_ARITH `a <= x + y ==> y <= z ==> a <= x + z`), sufficient9;
            end;
            lnorm s p (\x. vsum u (\i. f i x)) <= sum u (\i. lnorm s p (f i)) /\
            ~(i IN u) /\
            FINITE u
            ==> lnorm s p (\x. f i x + vsum u (\i. f i x)) <=
                lnorm s p (f i) + sum u (\i. lnorm s p (f i)) [sufficient7] by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), hyp, hyp2, sufficient8;
          qed by ASM_SIMP_TAC [], hyp, hyp2, sufficient7;
        end;
        ((forall i. i IN u ==> f i IN lspace s p)
         ==> lnorm s p (\x. vsum u (\i. f i x)) <= sum u (\i. lnorm s p (f i))) /\
        ~(i IN u) /\
        FINITE u
        ==> (forall i'. i' = i \/ i' IN u ==> f i' IN lspace s p)
        ==> lnorm s p (\x. f i x + vsum u (\i. f i x)) <=
            lnorm s p (f i) + sum u (\i. lnorm s p (f i)) [sufficient5] by DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th)), hyp, sufficient6;
      qed by REWRITE_TAC [IN_INSERT], sufficient5;
    end;
    forall x t.
        ((forall i. i IN t ==> f i IN lspace s p)
         ==> lnorm s p (\x. vsum t (\i. f i x)) <=
             sum t (\i. lnorm s p (f i))) /\
        ~(x IN t) /\
        FINITE t
        ==> (forall i. i IN x INSERT t ==> f i IN lspace s p)
        ==> lnorm s p (\x'. f x x' + vsum t (\i. f i x')) <=
            lnorm s p (f x) + sum t (\i. lnorm s p (f i)) [sufficient3] by MAP_EVERY X_GEN_TAC [`i:A`; `u:A->bool`], hyp, sufficient4;
    ((forall i. i IN {} ==> f i IN lspace s p)
     ==> lnorm s p (\x. vsum {} (\i. f i x)) <=
         sum {} (\i. lnorm s p (f i))) /\
    (forall x t.
         ((forall i. i IN t ==> f i IN lspace s p)
          ==> lnorm s p (\x. vsum t (\i. f i x)) <=
              sum t (\i. lnorm s p (f i))) /\
         ~(x IN t) /\
         FINITE t
         ==> (forall i. i IN x INSERT t ==> f i IN lspace s p)
         ==> lnorm s p (\x'. vsum (x INSERT t) (\i. f i x')) <=
             sum (x INSERT t) (\i. lnorm s p (f i))) [sufficient2] by ASM_SIMP_TAC
      [SUM_CLAUSES;
      VSUM_CLAUSES;
      LNORM_0;
      REAL_LE_REFL;
      REAL_ARITH `&1 <= p ==> ~(p = &0)`], hyp, sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A Hoelder-based bound on integral, theorem 222 in Hardy-Littlewood-Polya  *)
(* ------------------------------------------------------------------------- *)

let HOELDER_BOUND = Miz3_inline.prove
 (`!(f:real^M->real^N) s p.
        &1 <= p /\ measurable s /\ f IN lspace s p
        ==> f absolutely_integrable_on s /\
            norm(integral s f) rpow p
            <= measure s rpow (p - &1) *
               norm(integral s (\x. lift(norm(f x) rpow p)))`,
  ("@binding:Multivariate/lpspaces.ml:574:4:HOELDER_BOUND:0", {miz|!(f:real^M->real^N) s p. (&1 <= p /\ measurable s /\ f IN lspace s p
==> f absolutely_integrable_on s /\
    norm (integral s f) rpow p <=
    measure s rpow (p - &1) *
    norm (integral s (\x. lift (norm (f x) rpow p))))
proof
  let f be real^M->real^N;
  let s be real^M->bool;
  let p be real;
  (p = &1 \/ &1 < p) /\ measurable s /\ f IN lspace s p
  ==> f absolutely_integrable_on s /\
      norm (integral s f) rpow p <=
      measure s rpow (p - &1) *
      norm (integral s (\x. lift (norm (f x) rpow p))) [sufficient]
  proof
    cases;
    suppose p = &1 [case_hyp];
      measurable s /\ f absolutely_integrable_on s
      ==> f absolutely_integrable_on s /\
          norm (integral s f) <=
          measure s pow 0 * norm (integral s (\x. lift (norm (f x)))) [sufficient3]
      proof
        assume measurable s /\ f absolutely_integrable_on s [hyp];
        norm (integral s f) <= drop (integral s (\x. lift (norm (f x)))) [sufficient6] by MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_LE, hyp;
        norm (integral s f) <= abs (drop (integral s (\x. lift (norm (f x))))) [sufficient5] by MATCH_MP_TAC (REAL_ARITH `x <= a ==> x <= abs a`), sufficient6;
        norm (integral s f) <= norm (integral s (\x. lift (norm (f x)))) [sufficient4] by REWRITE_TAC [NORM_1], sufficient5;
      qed by ASM_REWRITE_TAC [real_pow; REAL_MUL_LID], case_hyp, hyp, sufficient4;
      measurable s /\ f IN lspace s (&1)
      ==> f absolutely_integrable_on s /\
          norm (integral s f) rpow &1 <=
          measure s rpow (&1 - &1) *
          norm (integral s (\x. lift (norm (f x) rpow &1))) [sufficient2] by REWRITE_TAC [LSPACE_1; RPOW_POW; REAL_POW_1; REAL_SUB_REFL], sufficient3;
    qed by ASM_REWRITE_TAC [], case_hyp, sufficient2;
    suppose ~(p = &1) [case_hyp2];
      &1 < p /\ measurable s /\ f IN lspace s p
      ==> f absolutely_integrable_on s /\
          norm (integral s f) rpow p <=
          measure s rpow (p - &1) *
          norm (integral s (\x. lift (norm (f x) rpow p))) [sufficient7]
      proof
        assume &1 < p /\ measurable s /\ f IN lspace s p [hyp2];
        f absolutely_integrable_on s /\
        (f absolutely_integrable_on s
         ==> norm (integral s f) rpow p <=
             measure s rpow (p - &1) *
             norm (integral s (\x. lift (norm (f x) rpow p)))) [sufficient8]
        proof
          thus f absolutely_integrable_on s
          proof
            exists q. f IN lspace s q /\ measurable s /\ &0 < &1 /\ &1 <= q [sufficient22]
            proof
              take p;
            qed by (ASM_SIMP_TAC [] THEN ASM_REAL_ARITH_TAC), case_hyp2, hyp2;
            f IN lspace s (&1) [sufficient21] by MATCH_MP_TAC LSPACE_MONO, sufficient22;
          qed by REWRITE_TAC [GSYM LSPACE_1], sufficient21;
          thus f absolutely_integrable_on s
          ==> norm (integral s f) rpow p <=
              measure s rpow (p - &1) *
              norm (integral s (\x. lift (norm (f x) rpow p)))
          proof
            assume f absolutely_integrable_on s [hyp3];
            &0 < p / (p - &1) /\ inv (p / (p - &1)) + inv p = &1 [first]
            proof
              thus &0 < p / (p - &1)
              proof
                &1 < p ==> &0 < p /\ &0 < p - &1 [sufficient13] by CONV_TAC REAL_FIELD, case_hyp2, hyp2, hyp3;
                &0 < p /\ &0 < p - &1 [sufficient12] by MATCH_MP_TAC, sufficient13, hyp2;
              qed by MATCH_MP_TAC REAL_LT_DIV, sufficient12;
              thus inv (p / (p - &1)) + inv p = &1
              proof
                &1 < p ==> inv (p / (p - &1)) + inv p = &1 [sufficient11] by CONV_TAC REAL_FIELD, case_hyp2, hyp2, hyp3;
              qed by MATCH_MP_TAC, sufficient11, hyp2;
            end;
            (\x.
                 lift ((norm :real^N->real) (basis 1) * (norm :real^N->real) (f x))) integrable_on
            s /\
            drop
            (integral s
            (\x.
                 lift ((norm :real^N->real) (basis 1) * (norm :real^N->real) (f x)))) <=
            (measure s rpow inv (p / (p - &1)) * (norm :real^N->real) (basis 1)) *
            lnorm s p f
            ==> (norm :real^N->real) (integral s f) rpow p <=
                measure s rpow (p - &1) *
                norm (integral s (\x. lift ((norm :real^N->real) (f x) rpow p))) [second]
            proof
              now [sufficient15]
                assume (\x. lift (norm (f x))) integrable_on s [hyp4];
                thus drop (integral s (\x. lift (norm (f x)))) <=
                measure s rpow inv (p / (p - &1)) * lnorm s p f
                ==> norm (integral s f) rpow p <=
                    measure s rpow (p - &1) *
                    norm (integral s (\x. lift (norm (f x) rpow p)))
                proof
                  norm (integral s f) rpow p <=
                  drop (integral s (\x. lift (norm (f x)))) rpow p /\
                  measure s rpow (p - &1) *
                  drop (integral s (\x. lift (norm (f x) rpow p))) <=
                  measure s rpow (p - &1) *
                  norm (integral s (\x. lift (norm (f x) rpow p))) [sufficient18]
                  proof
                    thus norm (integral s f) rpow p <=
                    drop (integral s (\x. lift (norm (f x)))) rpow p
                    proof
                      &0 <= norm (integral s f) /\
                      norm (integral s f) <= drop (integral s (\x. lift (norm (f x)))) /\
                      &0 <= p [sufficient20] by ASM_SIMP_TAC [NORM_POS_LE; REAL_ARITH `&1 < p ==> &0 <= p`; ABSOLUTELY_INTEGRABLE_LE], case_hyp2, hyp2, hyp3, hyp4;
                    qed by MATCH_MP_TAC RPOW_LE2, sufficient20;
                    thus measure s rpow (p - &1) *
                    drop (integral s (\x. lift (norm (f x) rpow p))) <=
                    measure s rpow (p - &1) *
                    norm (integral s (\x. lift (norm (f x) rpow p)))
                    proof
                      &0 <= measure s rpow (p - &1) /\
                      drop (integral s (\x. lift (norm (f x) rpow p))) <=
                      norm (integral s (\x. lift (norm (f x) rpow p))) [sufficient19] by (ASM_SIMP_TAC [MEASURE_POS_LE; RPOW_POS_LE] THEN REWRITE_TAC [NORM_1; REAL_ABS_LE]), case_hyp2, hyp2, hyp3, hyp4;
                    qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient19;
                  end;
                  drop (integral s (\x. lift (norm (f x)))) rpow p <=
                  measure s rpow (p - &1) *
                  drop (integral s (\x. lift (norm (f x) rpow p)))
                  ==> norm (integral s f) rpow p <=
                      measure s rpow (p - &1) *
                      norm (integral s (\x. lift (norm (f x) rpow p))) [sufficient17] by MATCH_MP_TAC
                    (REAL_ARITH `a':real <= a /\ b <= b' ==> a <= b ==> a' <= b'`), sufficient18;
                  (&0 <= drop (integral s (\x. lift (norm (f x)))) /\ &0 <= p
                   ==> drop (integral s (\x. lift (norm (f x)))) rpow p <=
                       (measure s rpow inv (p / (p - &1)) * lnorm s p f) rpow p)
                  ==> norm (integral s f) rpow p <=
                      measure s rpow (p - &1) *
                      norm (integral s (\x. lift (norm (f x) rpow p))) [sufficient16] by ASM_SIMP_TAC
                    [RPOW_MUL;
                    RPOW_RPOW;
                    MEASURE_POS_LE;
                    LNORM_RPOW;
                    REAL_ARITH `&1 < p ==> &0 <= p /\ ~(p = &0)`;
                    REAL_FIELD `&1 < p ==> inv(p / (p - &1)) * p = p - &1`;
                    INTEGRAL_DROP_POS;
                    LIFT_DROP;
                    NORM_POS_LE], case_hyp2, hyp2, hyp3, hyp4, sufficient17;
                qed by DISCH_THEN
                  ((o) ((o) MP_TAC (SPEC `p:real`))
                     (MATCH_MP
                        (REWRITE_RULE
                           [TAUT `p /\ q /\ r ==> s <=> q ==> p /\ r ==> s`]
                           RPOW_LE2))), case_hyp2, hyp2, hyp3, hyp4, sufficient16;
              end;
              (\x. lift (norm (f x))) integrable_on s /\
              drop (integral s (\x. lift (norm (f x)))) <=
              measure s rpow inv (p / (p - &1)) * lnorm s p f
              ==> norm (integral s f) rpow p <=
                  measure s rpow (p - &1) *
                  norm (integral s (\x. lift (norm (f x) rpow p))) [sufficient14] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), case_hyp2, hyp2, hyp3, sufficient15;
            qed by REWRITE_TAC [NORM_BASIS_1; REAL_MUL_RID; REAL_MUL_LID], sufficient14;
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((real_lt :real->real->bool)
                    ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
                   (((real_div :real->real->real) (p :real))
                    (((real_sub :real->real->real) (p :real))
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 ((((=) :real->real->bool)
                   (((real_add :real->real->real)
                     ((real_inv :real->real)
                      (((real_div :real->real->real) (p :real))
                       (((real_sub :real->real->real) (p :real))
                        ((real_of_num :num->real)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                    ((real_inv :real->real) (p :real))))
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((((/\) :bool->bool->bool)
                 ((((integrable_on) :(real^M->real^1)->(real^M->bool)->bool)
                   (\(x :real^M).
                    ((lift :real->real^1)
                     (((real_mul :real->real->real)
                       ((vector_norm :real^N->real)
                        ((basis :num->real^N)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((vector_norm :real^N->real)
                       ((f :real^M->real^N) (x :real^M))))))) (s :real^M->bool)))
                (((real_le :real->real->bool)
                  ((drop :real^1->real)
                   (((integral :(real^M->bool)->(real^M->real^1)->real^1)
                     (s :real^M->bool))
                    (\(x :real^M).
                     ((lift :real->real^1)
                      (((real_mul :real->real->real)
                        ((vector_norm :real^N->real)
                         ((basis :num->real^N)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((vector_norm :real^N->real)
                        ((f :real^M->real^N) (x :real^M)))))))))
                 (((real_mul :real->real->real)
                   (((real_mul :real->real->real)
                     ((((rpow) :real->real->real)
                       ((measure :(real^M->bool)->real) (s :real^M->bool)))
                      ((real_inv :real->real)
                       (((real_div :real->real->real) (p :real))
                        (((real_sub :real->real->real) (p :real))
                         ((real_of_num :num->real)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                    ((vector_norm :real^N->real)
                     ((basis :num->real^N)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((((lnorm :(real^M->bool)->real->(real^M->real^N)->real)
                     (s :real^M->bool)) (p :real)) (f :real^M->real^N)))))))
             (((real_le :real->real->bool)
               ((((rpow) :real->real->real)
                 ((vector_norm :real^N->real)
                  (((integral :(real^M->bool)->(real^M->real^N)->real^N)
                    (s :real^M->bool)) (f :real^M->real^N)))) (p :real)))
              (((real_mul :real->real->real)
                ((((rpow) :real->real->real)
                  ((measure :(real^M->bool)->real) (s :real^M->bool)))
                 (((real_sub :real->real->real) (p :real))
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((vector_norm :real^1->real)
                (((integral :(real^M->bool)->(real^M->real^1)->real^1)
                  (s :real^M->bool))
                 (\(x :real^M).
                  ((lift :real->real^1)
                   ((((rpow) :real->real->real)
                     ((vector_norm :real^N->real)
                      ((f :real^M->real^N) (x :real^M)))) (p :real))))))))) [sufficient10] by ANTS_TAC, case_hyp2, hyp2, hyp3, first, second;
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((real_lt :real->real->bool)
                    ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
                   (((real_div :real->real->real) (p :real))
                    (((real_sub :real->real->real) (p :real))
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 ((((/\) :bool->bool->bool)
                   (((real_lt :real->real->bool)
                     ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
                    (p :real)))
                  ((((/\) :bool->bool->bool)
                    ((((=) :real->real->bool)
                      (((real_add :real->real->real)
                        ((real_inv :real->real)
                         (((real_div :real->real->real) (p :real))
                          (((real_sub :real->real->real) (p :real))
                           ((real_of_num :num->real)
                            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                       ((real_inv :real->real) (p :real))))
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(real^M->real^N)->((real^M->real^N)->bool)->bool)
                       (\(x :real^M).
                        ((basis :num->real^N)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((lspace :(real^M->bool)->real->(real^M->real^N)->bool)
                        (s :real^M->bool))
                       (((real_div :real->real->real) (p :real))
                        (((real_sub :real->real->real) (p :real))
                         ((real_of_num :num->real)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                    ((((IN) :(real^M->real^N)->((real^M->real^N)->bool)->bool)
                      (f :real^M->real^N))
                     (((lspace :(real^M->bool)->real->(real^M->real^N)->bool)
                       (s :real^M->bool)) (p :real))))))))
               ((((/\) :bool->bool->bool)
                 ((((integrable_on) :(real^M->real^1)->(real^M->bool)->bool)
                   (\(x :real^M).
                    ((lift :real->real^1)
                     (((real_mul :real->real->real)
                       ((vector_norm :real^N->real)
                        ((\(x :real^M).
                          ((basis :num->real^N)
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                         (x :real^M))))
                      ((vector_norm :real^N->real)
                       ((f :real^M->real^N) (x :real^M))))))) (s :real^M->bool)))
                (((real_le :real->real->bool)
                  ((drop :real^1->real)
                   (((integral :(real^M->bool)->(real^M->real^1)->real^1)
                     (s :real^M->bool))
                    (\(x :real^M).
                     ((lift :real->real^1)
                      (((real_mul :real->real->real)
                        ((vector_norm :real^N->real)
                         ((\(x :real^M).
                           ((basis :num->real^N)
                            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                          (x :real^M))))
                       ((vector_norm :real^N->real)
                        ((f :real^M->real^N) (x :real^M)))))))))
                 (((real_mul :real->real->real)
                   ((((lnorm :(real^M->bool)->real->(real^M->real^N)->real)
                      (s :real^M->bool))
                     (((real_div :real->real->real) (p :real))
                      (((real_sub :real->real->real) (p :real))
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (\(x :real^M).
                     ((basis :num->real^N)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((((lnorm :(real^M->bool)->real->(real^M->real^N)->real)
                     (s :real^M->bool)) (p :real)) (f :real^M->real^N)))))))
             (((real_le :real->real->bool)
               ((((rpow) :real->real->real)
                 ((vector_norm :real^N->real)
                  (((integral :(real^M->bool)->(real^M->real^N)->real^N)
                    (s :real^M->bool)) (f :real^M->real^N)))) (p :real)))
              (((real_mul :real->real->real)
                ((((rpow) :real->real->real)
                  ((measure :(real^M->bool)->real) (s :real^M->bool)))
                 (((real_sub :real->real->real) (p :real))
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((vector_norm :real^1->real)
                (((integral :(real^M->bool)->(real^M->real^1)->real^1)
                  (s :real^M->bool))
                 (\(x :real^M).
                  ((lift :real->real^1)
                   ((((rpow) :real->real->real)
                     ((vector_norm :real^N->real)
                      ((f :real^M->real^N) (x :real^M)))) (p :real))))))))) [sufficient9] by ASM_SIMP_TAC
              [LSPACE_CONST; LNORM_CONST; REAL_ARITH `&1 < p ==> &0 < p`], case_hyp2, hyp2, hyp3, sufficient10;
          qed by MP_TAC
            (ISPECL
               [`s:real^M->bool`;
               `p / (p - &1)`;
               `p:real`;
               `(\x. basis 1):real^M->real^N`;
               `f:real^M->real^N`] HOELDER_INEQUALITY_FULL), case_hyp2, hyp2, hyp3, sufficient9;
        end;
      qed by MATCH_MP_TAC (TAUT `p /\ (p ==> q) ==> p /\ q`), sufficient8;
    qed by ASM_REWRITE_TAC [], case_hyp2, sufficient7;
  end;
qed by REWRITE_TAC [REAL_ARITH `&1 <= p <=> p = &1 \/ &1 < p`], sufficient;
|miz}));;

(* ========================================================================= *)
(* The complex L^2 inner product (f|g) = INT f cnj(g) on an arbitrary set.   *)
(* A companion to lspace / lnorm above (which are real-valued): for complex- *)
(* valued functions this is the natural sesquilinear pairing, with Cauchy-   *)
(* Schwarz obtained from HOELDER_INEQUALITY at p = q = 2.                    *)
(* ========================================================================= *)

let lproduct = new_definition
 `lproduct (s:real^N->bool) (f:real^N->complex) (g:real^N->complex) =
    integral s (\x. f x * cnj(g x))`;;

(* ------------------------------------------------------------------------- *)
(* Conjugate symmetry:  (f|g) = cnj(g|f)  (integrand assumed integrable).    *)
(* ------------------------------------------------------------------------- *)

let LPRODUCT_SYM = Miz3_inline.prove
 (`!s (f:real^N->complex) g.
     (\x. f x * cnj(g x)) integrable_on s
     ==> lproduct s f g = cnj(lproduct s g f)`,
  ("@binding:Multivariate/lpspaces.ml:635:4:LPRODUCT_SYM:0", {miz|!(s:real^N->bool) f g. ((\x. f x * cnj (g x)) integrable_on s
==> lproduct s f g = cnj (lproduct s g f))
proof
  let s be real^N->bool;
  let f g be real^N->real^2;
  assume (\x. f x * cnj (g x)) integrable_on s [hyp];
  (\x. g x * cnj (f x)) = (\x. cnj (f x * cnj (g x))) [first] by REWRITE_TAC [FUN_EQ_THM; CNJ_MUL; CNJ_CNJ; COMPLEX_MUL_SYM];
  integral s (\x. f x * cnj (g x)) =
  cnj (integral s (\x. cnj (f x * cnj (g x)))) [second]
  proof
    integral s (\x. cnj (f x * cnj (g x))) =
    cnj (integral s (\x. f x * cnj (g x)))
    ==> integral s (\x. f x * cnj (g x)) =
        cnj (integral s (\x. cnj (f x * cnj (g x)))) [sufficient3] by (DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [CNJ_CNJ]), hyp;
    ((\x. f x * cnj (g x)) integrable_on s /\ linear cnj
     ==> integral s (cnj o (\x. f x * cnj (g x))) =
         cnj (integral s (\x. f x * cnj (g x))))
    ==> integral s (\x. f x * cnj (g x)) =
        cnj (integral s (\x. cnj (f x * cnj (g x)))) [sufficient2] by ASM_REWRITE_TAC [LINEAR_CNJ; o_DEF], hyp, sufficient3;
  qed by MP_TAC
    (ISPECL
       [`\x. (f:real^N->complex) x * cnj(g x)`;
       `s:real^N->bool`;
       `cnj`] INTEGRAL_LINEAR), hyp, sufficient2;
  integral s (\x. f x * cnj (g x)) =
  cnj (integral s (\x. g x * cnj (f x))) [sufficient] by SUBGOAL_THEN
    `(\x. (g:real^N->complex) x * cnj(f x)) = (\x. cnj(f x * cnj(g x)))`
    SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [lproduct], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cx(drop .) commutes with the integral of a real^1-valued integrand.       *)
(* (Reusable bridge: real-valued integral -> its complex embedding.)         *)
(* ------------------------------------------------------------------------- *)

let CXDROP_LINEAR = Miz3_inline.prove
 (`linear (\y:real^1. Cx(drop y))`,
  ("@binding:Multivariate/lpspaces.ml:654:4:CXDROP_LINEAR:0", {miz|linear (\y. Cx (drop y)) by REWRITE_TAC [linear; DROP_ADD; DROP_CMUL; COMPLEX_CMUL; CX_ADD; CX_MUL];
|miz}));;

let CX_DROP_INTEGRAL = Miz3_inline.prove
 (`!s (gg:real^N->real^1). gg integrable_on s
     ==> integral s (\x. Cx(drop(gg x))) = Cx(drop(integral s gg))`,
  ("@binding:Multivariate/lpspaces.ml:659:4:CX_DROP_INTEGRAL:0", {miz|!(s:real^N->bool) gg. (gg integrable_on s
==> integral s (\x. Cx (drop (gg x))) = Cx (drop (integral s gg)))
proof
  let s be real^N->bool;
  let gg be real^N->real^1;
  assume gg integrable_on s [hyp];
  (gg integrable_on s /\ linear (\y. Cx (drop y))
   ==> integral s ((\y. Cx (drop y)) o gg) =
       (\y. Cx (drop y)) (integral s gg))
  ==> integral s (\x. Cx (drop (gg x))) = Cx (drop (integral s gg)) [sufficient] by ASM_REWRITE_TAC [CXDROP_LINEAR; o_DEF], hyp;
qed by MP_TAC
  (ISPECL
     [`gg:real^N->real^1`;
     `s:real^N->bool`;
     `\y:real^1. Cx(drop y)`] INTEGRAL_LINEAR), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Self inner product:  (f|f) = Cx(INT |f|^2)  (real, nonneg).               *)
(* ------------------------------------------------------------------------- *)

let LPRODUCT_SELF = Miz3_inline.prove
 (`!s (f:real^N->complex).
     (\x. lift(norm(f x) pow 2)) integrable_on s
     ==> lproduct s f f = Cx(drop(integral s (\x. lift(norm(f x) pow 2))))`,
  ("@binding:Multivariate/lpspaces.ml:671:4:LPRODUCT_SELF:0", {miz|!(s:real^N->bool) f. ((\x. lift (norm (f x) pow 2)) integrable_on s
==> lproduct s f f =
    Cx (drop (integral s (\x. lift (norm (f x) pow 2)))))
proof
  let s be real^N->bool;
  let f be real^N->real^2;
  assume (\x. lift (norm (f x) pow 2)) integrable_on s [hyp];
  (\x. f x * cnj (f x)) = (\x. Cx (drop (lift (norm (f x) pow 2)))) [first] by REWRITE_TAC [FUN_EQ_THM; LIFT_DROP; COMPLEX_MUL_CNJ; CX_POW];
  integral s (\x. Cx (drop (lift (norm (f x) pow 2)))) =
  Cx (drop (integral s (\x. lift (norm (f x) pow 2)))) [second] by ASM_SIMP_TAC [CX_DROP_INTEGRAL], hyp;
  integral s (\x. f x * cnj (f x)) =
  Cx (drop (integral s (\x. lift (norm (f x) pow 2)))) [sufficient] by SUBGOAL_THEN
    `(\x. (f:real^N->complex) x * cnj(f x)) =
                  (\x. Cx(drop(lift(norm(f x) pow 2))))`
    SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [lproduct], sufficient;
|miz}));;

(* Self inner product against the norm:  (f|f) = Cx(||f||_2^2).  The bridge   *)
(* tying lproduct to lnorm (via LNORM_RPOW), specialised to p = 2.           *)
let LPRODUCT_SELF_LNORM = Miz3_inline.prove
 (`!s (f:real^N->complex). f IN lspace s (&2)
     ==> lproduct s f f = Cx((lnorm s (&2) f) pow 2)`,
  ("@binding:Multivariate/lpspaces.ml:683:4:LPRODUCT_SELF_LNORM:0", {miz|!(s:real^N->bool) f. (f IN lspace s (&2) ==> lproduct s f f = Cx (lnorm s (&2) f pow 2))
proof
  let s be real^N->bool;
  let f be real^N->real^2;
  assume f IN lspace s (&2) [hyp];
  (\x. lift (norm (f x) pow 2)) integrable_on s [fact]
  proof
    f measurable_on s /\ (\x. lift (norm (f x) rpow &2)) integrable_on s [fact2] by REWRITE_RULE [lspace; IN_ELIM_THM], hyp;
    f measurable_on s /\ (\x. lift (norm (f x) rpow &2)) integrable_on s
    ==> (\x. lift (norm (f x) pow 2)) integrable_on s [sufficient6] by SIMP_TAC [RPOW_POW];
  qed by MATCH_MP_TAC, sufficient6, fact2;
  lnorm s (&2) f pow 2 = drop (integral s (\x. lift (norm (f x) pow 2)))
  ==> drop (integral s (\x. lift (norm (f x) pow 2))) =
      lnorm s (&2) f pow 2 [sufficient5] by (DISCH_THEN ((o) SUBST1_TAC SYM) THEN REFL_TAC), hyp, fact;
  lnorm s (&2) f rpow &2 =
  drop (integral s (\x. lift (norm (f x) rpow &2)))
  ==> drop (integral s (\x. lift (norm (f x) pow 2))) =
      lnorm s (&2) f pow 2 [sufficient4] by REWRITE_TAC [RPOW_POW], sufficient5;
  (f IN lspace s (&2) /\ ~(&2 = &0)
   ==> lnorm s (&2) f rpow &2 =
       drop (integral s (\x. lift (norm (f x) rpow &2))))
  ==> drop (integral s (\x. lift (norm (f x) pow 2))) =
      lnorm s (&2) f pow 2 [sufficient3] by ASM_REWRITE_TAC [REAL_ARITH `~(&2 = &0)`], hyp, fact, sufficient4;
  drop (integral s (\x. lift (norm (f x) pow 2))) = lnorm s (&2) f pow 2 [sufficient2] by MP_TAC
    (ISPECL
       [`s:real^N->bool`;
       `&2`;
       `f:real^N->complex`] LNORM_RPOW), hyp, fact, sufficient3;
  Cx (drop (integral s (\x. lift (norm (f x) pow 2)))) =
  Cx (lnorm s (&2) f pow 2) [sufficient] by AP_TERM_TAC, sufficient2;
qed by ASM_SIMP_TAC [LPRODUCT_SELF], hyp, fact, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complex Cauchy-Schwarz:  |(f|g)| <= ||f||_2 ||g||_2  (f,g in L^2).        *)
(* Chains through the real-valued HOELDER_INEQUALITY (p=q=2) above via       *)
(* norm(INT .) <= INT norm(.) and norm(f cnj g) = ||f|| ||g||.               *)
(* ------------------------------------------------------------------------- *)

let LPRODUCT_CAUCHY_SCHWARZ = Miz3_inline.prove
 (`!s (f:real^N->complex) g.
     f IN lspace s (&2) /\ g IN lspace s (&2) /\
     (\x. f x * cnj(g x)) integrable_on s
     ==> norm(lproduct s f g) <= lnorm s (&2) f * lnorm s (&2) g`,
  ("@binding:Multivariate/lpspaces.ml:702:4:LPRODUCT_CAUCHY_SCHWARZ:0", {miz|!(s:real^N->bool) f g. (f IN lspace s (&2) /\
g IN lspace s (&2) /\
(\x. f x * cnj (g x)) integrable_on s
==> norm (lproduct s f g) <= lnorm s (&2) f * lnorm s (&2) g)
proof
  let s be real^N->bool;
  let f g be real^N->real^2;
  assume f IN lspace s (&2) /\
  g IN lspace s (&2) /\
  (\x. f x * cnj (g x)) integrable_on s [hyp];
  exists y.
      norm (integral s (\x. f x * cnj (g x))) <= y /\
      y <= lnorm s (&2) f * lnorm s (&2) g [sufficient2]
  proof
    take drop (integral s (\x. lift (norm (f x) * norm (g x))));
    thus norm (integral s (\x. f x * cnj (g x))) <=
    drop (integral s (\x. lift (norm (f x) * norm (g x))))
    proof
      (\x. lift (norm (f x) * norm (g x))) integrable_on s /\
      (forall x.
           x IN s
           ==> norm (f x * cnj (g x)) <=
               drop (lift (norm (f x) * norm (g x)))) [sufficient5]
      proof
        thus (\x. lift (norm (f x) * norm (g x))) integrable_on s
        proof
          (&0 < &2 /\
           &0 < &2 /\
           inv (&2) + inv (&2) = &1 /\
           f IN lspace s (&2) /\
           g IN lspace s (&2)
           ==> (\x. lift (norm (f x) * norm (g x))) integrable_on s)
          ==> (\x. lift (norm (f x) * norm (g x))) integrable_on s [sufficient6] by (ASM_REWRITE_TAC [] THEN CONV_TAC REAL_RAT_REDUCE_CONV), hyp;
        qed by MP_TAC
          (ISPECL
             [`s:real^N->bool`;
             `&2`;
             `&2`;
             `f:real^N->complex`;
             `g:real^N->complex`] LSPACE_INTEGRABLE_PRODUCT), hyp, sufficient6;
        thus forall x.
            x IN s
            ==> norm (f x * cnj (g x)) <= drop (lift (norm (f x) * norm (g x)))
        proof
          let x be real^N;
          assume x IN s [hyp2];
        qed by REWRITE_TAC [LIFT_DROP; COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; REAL_LE_REFL];
      end;
      (\x. f x * cnj (g x)) integrable_on s /\
      (\x. lift (norm (f x) * norm (g x))) integrable_on s /\
      (forall x.
           x IN s
           ==> norm ((\x. f x * cnj (g x)) x) <=
               drop ((\x. lift (norm (f x) * norm (g x))) x)) [sufficient4] by ASM_REWRITE_TAC [], hyp, sufficient5;
    qed by MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL, sufficient4;
    thus drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
    lnorm s (&2) f * lnorm s (&2) g
    proof
      (&0 < &2 /\
       &0 < &2 /\
       inv (&2) + inv (&2) = &1 /\
       f IN lspace s (&2) /\
       g IN lspace s (&2)
       ==> drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
           lnorm s (&2) f * lnorm s (&2) g)
      ==> drop (integral s (\x. lift (norm (f x) * norm (g x)))) <=
          lnorm s (&2) f * lnorm s (&2) g [sufficient3] by (ASM_REWRITE_TAC [] THEN CONV_TAC REAL_RAT_REDUCE_CONV), hyp;
    qed by MP_TAC
      (ISPECL
         [`s:real^N->bool`;
         `&2`;
         `&2`;
         `f:real^N->complex`;
         `g:real^N->complex`] HOELDER_INEQUALITY), hyp, sufficient3;
  end;
  norm (integral s (\x. f x * cnj (g x))) <=
  lnorm s (&2) f * lnorm s (&2) g [sufficient] by MATCH_MP_TAC REAL_LE_TRANS, sufficient2;
qed by REWRITE_TAC [lproduct], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Right-conjugate-linearity of the pairing:  scaling the second argument    *)
(* by a complex constant pulls out its conjugate; summing the second         *)
(* argument over a finite family distributes.                                *)
(* ------------------------------------------------------------------------- *)

let LPRODUCT_RMUL = Miz3_inline.prove
 (`!s (f:real^N->complex) (h:real^N->complex) c.
     (\x. f x * cnj(h x)) integrable_on s
     ==> lproduct s f (\x. c * h x) = cnj c * lproduct s f h`,
  ("@binding:Multivariate/lpspaces.ml:734:4:LPRODUCT_RMUL:0", {miz|!(s:real^N->bool) f h c. ((\x. f x * cnj (h x)) integrable_on s
==> lproduct s f (\x. c * h x) = cnj c * lproduct s f h)
proof
  let s be real^N->bool;
  let f h be real^N->real^2;
  let c be real^2;
  assume (\x. f x * cnj (h x)) integrable_on s [hyp];
  (\x. f x * cnj (c * h x)) = (\x. cnj c * f x * cnj (h x)) [first] by (REWRITE_TAC [FUN_EQ_THM; CNJ_MUL] THEN CONV_TAC COMPLEX_RING), hyp;
  integral s (\x. cnj c * f x * cnj (h x)) =
  cnj c * integral s (\x. f x * cnj (h x)) [second] by ASM_SIMP_TAC [INTEGRAL_COMPLEX_LMUL], hyp;
  integral s (\x. f x * cnj (c * h x)) =
  cnj c * integral s (\x. f x * cnj (h x)) [sufficient] by SUBGOAL_THEN
    `(\x. (f:real^N->complex) x * cnj(c * h x)) =
                  (\x. cnj c * (f x * cnj(h x)))`
    SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [lproduct], sufficient;
|miz}));;

let LPRODUCT_RSUM = Miz3_inline.prove
 (`!s (f:real^N->complex) (g:A->real^N->complex) k.
     FINITE k /\ (!i. i IN k ==> (\x. f x * cnj(g i x)) integrable_on s)
     ==> lproduct s f (\x. vsum k (\i. g i x)) =
         vsum k (\i. lproduct s f (g i))`,
  ("@binding:Multivariate/lpspaces.ml:745:4:LPRODUCT_RSUM:0", {miz|!s f (g:A->real^N->real^2) k. (FINITE k /\
(forall i. i IN k ==> (\x. f x * cnj (g i x)) integrable_on s)
==> lproduct s f (\x. vsum k (\i. g i x)) =
    vsum k (\i. lproduct s f (g i)))
proof
  let s be real^N->bool;
  let f be real^N->real^2;
  let g be A->real^N->real^2;
  let k be A->bool;
  assume FINITE k /\
  (forall i. i IN k ==> (\x. f x * cnj (g i x)) integrable_on s) [hyp];
  (\x. f x * cnj (vsum k (\i. g i x))) =
  (\x. vsum k (\i. f x * cnj (g i x))) [first]
  proof
    forall x.
        f x * cnj (vsum k (\i. g i x)) = vsum k (\i. f x * cnj (g i x)) [sufficient2]
    proof
      let x be real^N;
    qed by ASM_SIMP_TAC [CNJ_VSUM; GSYM VSUM_COMPLEX_LMUL], hyp;
  qed by REWRITE_TAC [FUN_EQ_THM], sufficient2;
  integral s (\x. vsum k (\i. f x * cnj (g i x))) =
  vsum k (\i. integral s (\x. f x * cnj (g i x))) [second]
  proof
    (FINITE k /\
     (forall a. a IN k ==> (\x. f x * cnj (g a x)) integrable_on s)
     ==> integral s (\x. vsum k (\a. f x * cnj (g a x))) =
         vsum k (\a. integral s (\x. f x * cnj (g a x))))
    ==> integral s (\x. vsum k (\i. f x * cnj (g i x))) =
        vsum k (\i. integral s (\x. f x * cnj (g i x))) [sufficient3] by ASM_REWRITE_TAC [], hyp;
  qed by MP_TAC
    (BETA_RULE
       (ISPECL
          [`\(i:A) (x:real^N). (f:real^N->complex) x * cnj(g i x)`;
          `s:real^N->bool`;
          `k:A->bool`] INTEGRAL_VSUM)), hyp, sufficient3;
  integral s (\x. f x * cnj (vsum k (\i. g i x))) =
  vsum k (\i. integral s (\x. f x * cnj (g i x))) [sufficient] by SUBGOAL_THEN
    `(\x. (f:real^N->complex) x * cnj(vsum k (\i. (g:A->real^N->complex) i x))) =
      (\x. vsum k (\i. f x * cnj(g i x)))`
    SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [lproduct], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Left-linearity (first argument), the duals of LPRODUCT_RMUL/RSUM.  All    *)
(* four together give full sesquilinearity.                                  *)
(* ------------------------------------------------------------------------- *)

let LPRODUCT_LMUL = Miz3_inline.prove
 (`!s (f:real^N->complex) (g:real^N->complex) c.
     (\x. f x * cnj(g x)) integrable_on s
     ==> lproduct s (\x. c * f x) g = c * lproduct s f g`,
  ("@binding:Multivariate/lpspaces.ml:767:4:LPRODUCT_LMUL:0", {miz|!(s:real^N->bool) f g c. ((\x. f x * cnj (g x)) integrable_on s
==> lproduct s (\x. c * f x) g = c * lproduct s f g)
proof
  let s be real^N->bool;
  let f g be real^N->real^2;
  let c be real^2;
  assume (\x. f x * cnj (g x)) integrable_on s [hyp];
  (\x. (c * f x) * cnj (g x)) = (\x. c * f x * cnj (g x)) [first] by (REWRITE_TAC [FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING), hyp;
  integral s (\x. c * f x * cnj (g x)) =
  c * integral s (\x. f x * cnj (g x)) [second] by ASM_SIMP_TAC [INTEGRAL_COMPLEX_LMUL], hyp;
  integral s (\x. (c * f x) * cnj (g x)) =
  c * integral s (\x. f x * cnj (g x)) [sufficient] by SUBGOAL_THEN
    `(\x. (c * (f:real^N->complex) x) * cnj(g x)) =
                  (\x. c * (f x * cnj(g x)))`
    SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [lproduct], sufficient;
|miz}));;

let LPRODUCT_LSUM = Miz3_inline.prove
 (`!s (g:A->real^N->complex) (h:real^N->complex) k.
     FINITE k /\ (!i. i IN k ==> (\x. g i x * cnj(h x)) integrable_on s)
     ==> lproduct s (\x. vsum k (\i. g i x)) h =
         vsum k (\i. lproduct s (g i) h)`,
  ("@binding:Multivariate/lpspaces.ml:778:4:LPRODUCT_LSUM:0", {miz|!s (g:A->real^N->real^2) h k. (FINITE k /\
(forall i. i IN k ==> (\x. g i x * cnj (h x)) integrable_on s)
==> lproduct s (\x. vsum k (\i. g i x)) h =
    vsum k (\i. lproduct s (g i) h))
proof
  let s be real^N->bool;
  let g be A->real^N->real^2;
  let h be real^N->real^2;
  let k be A->bool;
  assume FINITE k /\
  (forall i. i IN k ==> (\x. g i x * cnj (h x)) integrable_on s) [hyp];
  (\x. vsum k (\i. g i x) * cnj (h x)) =
  (\x. vsum k (\i. g i x * cnj (h x))) [first]
  proof
    forall x.
        vsum k (\i. g i x) * cnj (h x) = vsum k (\i. g i x * cnj (h x)) [sufficient2]
    proof
      let x be real^N;
    qed by ASM_SIMP_TAC [GSYM VSUM_COMPLEX_RMUL], hyp;
  qed by REWRITE_TAC [FUN_EQ_THM], sufficient2;
  integral s (\x. vsum k (\i. g i x * cnj (h x))) =
  vsum k (\i. integral s (\x. g i x * cnj (h x))) [second]
  proof
    (FINITE k /\
     (forall a. a IN k ==> (\x. g a x * cnj (h x)) integrable_on s)
     ==> integral s (\x. vsum k (\a. g a x * cnj (h x))) =
         vsum k (\a. integral s (\x. g a x * cnj (h x))))
    ==> integral s (\x. vsum k (\i. g i x * cnj (h x))) =
        vsum k (\i. integral s (\x. g i x * cnj (h x))) [sufficient3] by ASM_REWRITE_TAC [], hyp;
  qed by MP_TAC
    (BETA_RULE
       (ISPECL
          [`\(i:A) (x:real^N). (g:A->real^N->complex) i x * cnj(h x)`;
          `s:real^N->bool`;
          `k:A->bool`] INTEGRAL_VSUM)), hyp, sufficient3;
  integral s (\x. vsum k (\i. g i x) * cnj (h x)) =
  vsum k (\i. integral s (\x. g i x * cnj (h x))) [sufficient] by SUBGOAL_THEN
    `(\x. vsum k (\i. (g:A->real^N->complex) i x) * cnj(h x)) =
      (\x. vsum k (\i. g i x * cnj(h x)))`
    SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [lproduct], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* L^p is closed under complex-scalar multiplication and under conjugation;  *)
(* conjugation preserves measurability (on any set, via the zero-extension   *)
(* bridge MEASURABLE_ON_UNIV); and the product f cnj(g) of two L^2 functions *)
(* is integrable.                                                            *)
(* ------------------------------------------------------------------------- *)

let LSPACE_COMPLEX_LMUL = Miz3_inline.prove
 (`!(h:real^N->complex) (c:complex) p.
     h IN lspace (:real^N) p ==> (\x. c * h x) IN lspace (:real^N) p`,
  ("@binding:Multivariate/lpspaces.ml:802:4:LSPACE_COMPLEX_LMUL:0", {miz|!h c p. (h IN lspace (:real^N) p ==> (\x. c * h x) IN lspace (:real^N) p)
proof
  let h be real^N->real^2;
  let c be real^2;
  let p be real;
  h measurable_on (:real^N) /\
  (\x. lift (norm (h x) rpow p)) integrable_on (:real^N)
  ==> (\x. c * h x) measurable_on (:real^N) /\
      (\x. lift (norm (c * h x) rpow p)) integrable_on (:real^N) [sufficient]
  proof
    assume h measurable_on (:real^N) /\
    (\x. lift (norm (h x) rpow p)) integrable_on (:real^N) [hyp];
    thus (\x. c * h x) measurable_on (:real^N)
    proof
      (\x. c) measurable_on (:real^N) /\ h measurable_on (:real^N) [sufficient2] by ASM_REWRITE_TAC [MEASURABLE_ON_CONST], hyp;
    qed by MATCH_MP_TAC MEASURABLE_ON_COMPLEX_MUL, sufficient2;
    thus (\x. lift (norm (c * h x) rpow p)) integrable_on (:real^N)
    proof
      (\x. lift (norm (c * h x) rpow p)) =
      (\x. norm c rpow p % lift (norm (h x) rpow p)) [first] by REWRITE_TAC [FUN_EQ_THM; COMPLEX_NORM_MUL; RPOW_MUL; LIFT_CMUL];
      (\x. norm c rpow p % lift (norm (h x) rpow p)) integrable_on (:real^N) [second] by MATCH_MP_TAC INTEGRABLE_CMUL, hyp;
    qed by SUBGOAL_THEN
      `(\x. lift(norm((c:complex) * h x) rpow p)) =
        (\x. (norm c rpow p) % lift(norm((h:real^N->complex) x) rpow p))`
      SUBST1_TAC, hyp, first, second;
  end;
qed by REWRITE_TAC [lspace; IN_ELIM_THM], sufficient;
|miz}));;

(* Conjugation preserves measurability on an ARBITRARY set s (not just the   *)
(* whole space): reduce to the zero-extension via MEASURABLE_ON_UNIV, using  *)
(* cnj(vec 0) = vec 0, then apply whole-space conjugation-measurability.     *)
let MEASURABLE_ON_CNJ = Miz3_inline.prove
 (`!(g:real^N->complex) s. g measurable_on s
     ==> (\x. cnj(g x)) measurable_on s`,
  ("@binding:Multivariate/lpspaces.ml:819:4:MEASURABLE_ON_CNJ:0", {miz|!(g:real^N->real^2) s. (g measurable_on s ==> (\x. cnj (g x)) measurable_on s)
proof
  let g be real^N->real^2;
  let s be real^N->bool;
  assume g measurable_on s [hyp];
  (\x. if x IN s then cnj (g x) else vec 0) =
  cnj o (\x. if x IN s then g x else vec 0) [first]
  proof
    forall x.
        (if x IN s then cnj (g x) else vec 0) =
        cnj (if x IN s then g x else vec 0) [sufficient3]
    proof
      let x be real^N;
      cases;
      suppose x IN s [case_hyp];
      qed by REWRITE_TAC, case_hyp;
      suppose ~(x IN s) [case_hyp2];
      qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [COMPLEX_VEC_0; CNJ_CX]), hyp, case_hyp2;
    end;
  qed by REWRITE_TAC [FUN_EQ_THM; o_THM], sufficient3;
  cnj o (\x. if x IN s then g x else vec 0) measurable_on (:real^N) [second]
  proof
    linear cnj [sufficient6] by REWRITE_TAC [LINEAR_CNJ];
    cnj continuous_on (:real^2) [sufficient5] by MATCH_MP_TAC LINEAR_CONTINUOUS_ON, sufficient6;
    (\x. if x IN s then g x else vec 0) measurable_on (:real^N) /\
    cnj continuous_on (:real^2) [sufficient4] by ASM_REWRITE_TAC [MEASURABLE_ON_UNIV], hyp, sufficient5;
  qed by MATCH_MP_TAC MEASURABLE_ON_COMPOSE_CONTINUOUS, sufficient4;
  (\x. if x IN s then cnj (g x) else vec 0) measurable_on (:real^N) [sufficient2] by SUBGOAL_THEN
    `(\x. if x IN s then cnj((g:real^N->complex) x) else vec 0) =
      cnj o (\x. if x IN s then g x else vec 0)`
    SUBST1_TAC, hyp, first, second;
  (\x. if x IN s then (\x. cnj (g x)) x else vec 0) measurable_on
  (:real^N) [sufficient] by REWRITE_TAC [], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM MEASURABLE_ON_UNIV], sufficient;
|miz}));;

let L2_CNJ_PRODUCT_INTEGRABLE = Miz3_inline.prove
 (`!s (f:real^N->complex) (g:real^N->complex).
     f IN lspace s (&2) /\ g IN lspace s (&2)
     ==> (\x. f x * cnj(g x)) integrable_on s`,
  ("@binding:Multivariate/lpspaces.ml:834:4:L2_CNJ_PRODUCT_INTEGRABLE:0", {miz|!(s:real^N->bool) (f:real^N->real^2) (g:real^N->real^2).
    (f:real^N->real^2) IN
    (lspace:(real^N->bool)->real->(real^N->real^2)->bool)
    (s:real^N->bool)
    ((real_of_num:num->real)2) /\
    (g:real^N->real^2) IN
    (lspace:(real^N->bool)->real->(real^N->real^2)->bool)
    (s:real^N->bool)
    ((real_of_num:num->real)2)
    ==> (\(x:real^N).
             (complex_mul:real^2->real^2->real^2)
             ((f:real^N->real^2) (x:real^N))
             ((cnj:real^2->real^2) ((g:real^N->real^2) (x:real^N)))) integrable_on
        (s:real^N->bool) [1]
proof
  !(f:real^N->real^2) (g:real^N->real^2) (s:real^N->bool).
      (g:real^N->real^2) IN
      (lspace:(real^N->bool)->real->(real^N->real^2)->bool)
      (s:real^N->bool)
      ((real_of_num:num->real)2)
      ==> (f:real^N->real^2) IN
          (lspace:(real^N->bool)->real->(real^N->real^2)->bool)
          (s:real^N->bool)
          ((real_of_num:num->real)2)
      ==> (\(x:real^N).
               (complex_mul:real^2->real^2->real^2)
               ((f:real^N->real^2) (x:real^N))
               ((cnj:real^2->real^2) ((g:real^N->real^2) (x:real^N)))) integrable_on
          (s:real^N->bool) [2]
  proof
    let f g be real^N->real^2;
    let s be real^N->bool;
    assume (g:real^N->real^2) IN
           (lspace:(real^N->bool)->real->(real^N->real^2)->bool)
           (s:real^N->bool)
           ((real_of_num:num->real)2) [3];
    assume (f:real^N->real^2) IN
           (lspace:(real^N->bool)->real->(real^N->real^2)->bool)
           (s:real^N->bool)
           ((real_of_num:num->real)2) [4];
    (g:real^N->real^2) measurable_on (s:real^N->bool) /\
    (\(x:real^N).
    (lift:real->real^1)
    ((vector_norm:real^2->real) ((g:real^N->real^2) (x:real^N)) rpow
    (real_of_num:num->real)2)) integrable_on
    (s:real^N->bool)
    ==> (f:real^N->real^2) measurable_on (s:real^N->bool) /\
    (\(x:real^N).
    (lift:real->real^1)
    ((vector_norm:real^2->real) ((f:real^N->real^2) (x:real^N)) rpow
    (real_of_num:num->real)2)) integrable_on
    (s:real^N->bool)
    ==> (f:real^N->real^2) measurable_on (s:real^N->bool) [5]
    proof
      assume (g:real^N->real^2) measurable_on (s:real^N->bool) /\
             (\(x:real^N).
                  (lift:real->real^1)
                  ((vector_norm:real^2->real)
                   ((g:real^N->real^2) (x:real^N)) rpow
                   (real_of_num:num->real)2)) integrable_on
             (s:real^N->bool) [6];
      assume (f:real^N->real^2) measurable_on (s:real^N->bool) /\
             (\(x:real^N).
                  (lift:real->real^1)
                  ((vector_norm:real^2->real)
                   ((f:real^N->real^2) (x:real^N)) rpow
                   (real_of_num:num->real)2)) integrable_on
             (s:real^N->bool) [7];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),7,6;
    (f:real^N->real^2) measurable_on (s:real^N->bool) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [lspace; IN_ELIM_THM])),4,3,5;
    (g:real^N->real^2) measurable_on (s:real^N->bool) /\
    (\(x:real^N).
    (lift:real->real^1)
    ((vector_norm:real^2->real) ((g:real^N->real^2) (x:real^N)) rpow
    (real_of_num:num->real)2)) integrable_on
    (s:real^N->bool)
    ==> (f:real^N->real^2) measurable_on (s:real^N->bool) /\
    (\(x:real^N).
    (lift:real->real^1)
    ((vector_norm:real^2->real) ((f:real^N->real^2) (x:real^N)) rpow
    (real_of_num:num->real)2)) integrable_on
    (s:real^N->bool)
    ==> (g:real^N->real^2) measurable_on (s:real^N->bool) [9]
    proof
      assume (g:real^N->real^2) measurable_on (s:real^N->bool) /\
             (\(x:real^N).
                  (lift:real->real^1)
                  ((vector_norm:real^2->real)
                   ((g:real^N->real^2) (x:real^N)) rpow
                   (real_of_num:num->real)2)) integrable_on
             (s:real^N->bool) [10];
      assume (f:real^N->real^2) measurable_on (s:real^N->bool) /\
             (\(x:real^N).
                  (lift:real->real^1)
                  ((vector_norm:real^2->real)
                   ((f:real^N->real^2) (x:real^N)) rpow
                   (real_of_num:num->real)2)) integrable_on
             (s:real^N->bool) [11];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),11,10;
    (g:real^N->real^2) measurable_on (s:real^N->bool) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [lspace; IN_ELIM_THM])),4,3,9;
    (\(x:real^N). (cnj:real^2->real^2) ((g:real^N->real^2) (x:real^N))) measurable_on
    (s:real^N->bool) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MEASURABLE_ON_CNJ),4,3,12;
    (f:real^N->real^2) measurable_on (s:real^N->bool) /\
    (\(x:real^N). (cnj:real^2->real^2) ((g:real^N->real^2) (x:real^N))) measurable_on
    (s:real^N->bool) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,8,13;
    (\(x:real^N).
    (complex_mul:real^2->real^2->real^2) ((f:real^N->real^2) (x:real^N))
    ((cnj:real^2->real^2) ((g:real^N->real^2) (x:real^N)))) measurable_on
    (s:real^N->bool) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MEASURABLE_ON_COMPLEX_MUL),4,3,14;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)2) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)2) /\
    (real_add:real->real->real)
    ((real_inv:real->real) ((real_of_num:num->real)2))
    ((real_inv:real->real) ((real_of_num:num->real)2)) =
    (real_of_num:num->real)1 /\
    (f:real^N->real^2) IN
    (lspace:(real^N->bool)->real->(real^N->real^2)->bool) (s:real^N->bool)
    ((real_of_num:num->real)2) /\
    (g:real^N->real^2) IN
    (lspace:(real^N->bool)->real->(real^N->real^2)->bool) (s:real^N->bool)
    ((real_of_num:num->real)2)
    ==> (\(x:real^N).
    (lift:real->real^1)
    ((real_mul:real->real->real)
     ((vector_norm:real^2->real) ((f:real^N->real^2) (x:real^N)))
    ((vector_norm:real^2->real) ((g:real^N->real^2) (x:real^N))))) integrable_on
    (s:real^N->bool))
    ==> (\(x:real^N).
    (lift:real->real^1)
    ((real_mul:real->real->real)
    ((vector_norm:real^2->real) ((f:real^N->real^2) (x:real^N)))
    ((vector_norm:real^2->real) ((g:real^N->real^2) (x:real^N))))) integrable_on
    (s:real^N->bool) [16] by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [REAL_ARITH (parse_term "&0 < &2");
  REAL_ARITH (parse_term "inv(&2)+inv(&2)= &1")]),4,3;
    (\(x:real^N).
    (lift:real->real^1)
    ((real_mul:real->real->real)
    ((vector_norm:real^2->real) ((f:real^N->real^2) (x:real^N)))
    ((vector_norm:real^2->real) ((g:real^N->real^2) (x:real^N))))) integrable_on
    (s:real^N->bool) [17] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "s:real^N->bool";
     parse_term "&2";
     parse_term "&2";
     parse_term "f:real^N->complex";
     parse_term "g:real^N->complex"] LSPACE_INTEGRABLE_PRODUCT)),4,3,16;
    !(x:real^N).
    (x:real^N) IN (s:real^N->bool)
    ==> (real_le:real->real->bool)
    ((vector_norm:real^2->real)
    ((\(x:real^N).
        (complex_mul:real^2->real^2->real^2)
        ((f:real^N->real^2) (x:real^N))
        ((cnj:real^2->real^2) ((g:real^N->real^2) (x:real^N))))
    (x:real^N)))
    ((drop:real^1->real)
    ((\(x:real^N).
        (lift:real->real^1)
        ((real_mul:real->real->real)
         ((vector_norm:real^2->real) ((f:real^N->real^2) (x:real^N)))
        ((vector_norm:real^2->real) ((g:real^N->real^2) (x:real^N)))))
    (x:real^N))) [18]
    proof
      let x be real^N;
      (x:real^N) IN (s:real^N->bool)
      ==> (real_le:real->real->bool)
          ((vector_norm:real^2->real)
          ((\(x:real^N).
                (complex_mul:real^2->real^2->real^2)
                ((f:real^N->real^2) (x:real^N))
                ((cnj:real^2->real^2) ((g:real^N->real^2) (x:real^N))))
          (x:real^N)))
          ((drop:real^1->real)
          ((\(x:real^N).
                (lift:real->real^1)
                ((real_mul:real->real->real)
                 ((vector_norm:real^2->real)
                 ((f:real^N->real^2) (x:real^N)))
                ((vector_norm:real^2->real)
                ((g:real^N->real^2) (x:real^N)))))
          (x:real^N))) [19]
      proof
        assume (x:real^N) IN (s:real^N->bool) [20];
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LIFT_DROP; COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; REAL_LE_REFL])),4,3,20;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC)),4,3,19;
    (\(x:real^N).
    (complex_mul:real^2->real^2->real^2) ((f:real^N->real^2) (x:real^N))
    ((cnj:real^2->real^2) ((g:real^N->real^2) (x:real^N)))) measurable_on
    (s:real^N->bool) /\
    (\(x:real^N).
    (lift:real->real^1)
    ((real_mul:real->real->real)
    ((vector_norm:real^2->real) ((f:real^N->real^2) (x:real^N)))
    ((vector_norm:real^2->real) ((g:real^N->real^2) (x:real^N))))) integrable_on
    (s:real^N->bool) /\
    (!(x:real^N).
    (x:real^N) IN (s:real^N->bool)
    ==> (real_le:real->real->bool)
    ((vector_norm:real^2->real)
    ((\(x:real^N).
         (complex_mul:real^2->real^2->real^2)
         ((f:real^N->real^2) (x:real^N))
         ((cnj:real^2->real^2) ((g:real^N->real^2) (x:real^N))))
    (x:real^N)))
    ((drop:real^1->real)
    ((\(x:real^N).
         (lift:real->real^1)
         ((real_mul:real->real->real)
          ((vector_norm:real^2->real) ((f:real^N->real^2) (x:real^N)))
         ((vector_norm:real^2->real) ((g:real^N->real^2) (x:real^N)))))
    (x:real^N)))) [21]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 3 (REPEAT CONJ_TAC)),4,3,15,17,18;
    ?(g':real^N->real^1).
    (\(x:real^N).
    (complex_mul:real^2->real^2->real^2) ((f:real^N->real^2) (x:real^N))
    ((cnj:real^2->real^2) ((g:real^N->real^2) (x:real^N)))) measurable_on
    (s:real^N->bool) /\
    (g':real^N->real^1) integrable_on (s:real^N->bool) /\
    (!(x:real^N).
    (x:real^N) IN (s:real^N->bool)
    ==> (real_le:real->real->bool)
       ((vector_norm:real^2->real)
       ((\(x:real^N).
             (complex_mul:real^2->real^2->real^2)
             ((f:real^N->real^2) (x:real^N))
             ((cnj:real^2->real^2) ((g:real^N->real^2) (x:real^N))))
       (x:real^N)))
       ((drop:real^1->real) ((g':real^N->real^1) (x:real^N)))) [22]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x:real^N. lift(norm((f:real^N->complex) x) * norm((g:real^N->complex) x))"))),4,3,21;
    (\(x:real^N).
    (complex_mul:real^2->real^2->real^2) ((f:real^N->real^2) (x:real^N))
    ((cnj:real^2->real^2) ((g:real^N->real^2) (x:real^N)))) absolutely_integrable_on
    (s:real^N->bool) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE),4,3,22;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE),4,3,23;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let LSPACE_CNJ = Miz3_inline.prove
 (`!(f:real^N->complex) s. f IN lspace s (&2)
     ==> (\x. cnj(f x)) IN lspace s (&2)`,
  ("@binding:Multivariate/lpspaces.ml:854:4:LSPACE_CNJ:0", {miz|!(f:real^N->real^2) (s:real^N->bool).
    (f:real^N->real^2) IN
    (lspace:(real^N->bool)->real->(real^N->real^2)->bool)
    (s:real^N->bool)
    ((real_of_num:num->real)2)
    ==> (\(x:real^N).
             (cnj:real^2->real^2) ((f:real^N->real^2) (x:real^N))) IN
        (lspace:(real^N->bool)->real->(real^N->real^2)->bool)
        (s:real^N->bool)
        ((real_of_num:num->real)2) [1]
proof
  !(f:real^N->real^2) (s:real^N->bool).
      (\(x:real^N).
           (lift:real->real^1)
           ((vector_norm:real^2->real) ((f:real^N->real^2) (x:real^N)) rpow
            (real_of_num:num->real)2)) integrable_on
      (s:real^N->bool)
      ==> (f:real^N->real^2) measurable_on (s:real^N->bool)
      ==> (\(x:real^N).
               (cnj:real^2->real^2) ((f:real^N->real^2) (x:real^N))) measurable_on
          (s:real^N->bool) [2]
  proof
    let f be real^N->real^2;
    let s be real^N->bool;
    assume (\(x:real^N).
                (lift:real->real^1)
                ((vector_norm:real^2->real)
                 ((f:real^N->real^2) (x:real^N)) rpow
                 (real_of_num:num->real)2)) integrable_on
           (s:real^N->bool) [3];
    assume (f:real^N->real^2) measurable_on (s:real^N->bool) [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [MEASURABLE_ON_CNJ; COMPLEX_NORM_CNJ]),4,3;
  !(f:real^N->real^2) (s:real^N->bool).
      (\(x:real^N).
           (lift:real->real^1)
           ((vector_norm:real^2->real) ((f:real^N->real^2) (x:real^N)) rpow
            (real_of_num:num->real)2)) integrable_on
      (s:real^N->bool)
      ==> (f:real^N->real^2) measurable_on (s:real^N->bool)
      ==> (\(x:real^N).
               (lift:real->real^1)
               ((vector_norm:real^2->real)
                ((cnj:real^2->real^2) ((f:real^N->real^2) (x:real^N))) rpow
                (real_of_num:num->real)2)) integrable_on
          (s:real^N->bool) [5]
  proof
    let f be real^N->real^2;
    let s be real^N->bool;
    assume (\(x:real^N).
                (lift:real->real^1)
                ((vector_norm:real^2->real)
                 ((f:real^N->real^2) (x:real^N)) rpow
                 (real_of_num:num->real)2)) integrable_on
           (s:real^N->bool) [6];
    assume (f:real^N->real^2) measurable_on (s:real^N->bool) [7];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [MEASURABLE_ON_CNJ; COMPLEX_NORM_CNJ]),7,6;
  !(f:real^N->real^2) (s:real^N->bool).
      (f:real^N->real^2) measurable_on (s:real^N->bool) /\
      (\(x:real^N).
           (lift:real->real^1)
           ((vector_norm:real^2->real) ((f:real^N->real^2) (x:real^N)) rpow
            (real_of_num:num->real)2)) integrable_on
      (s:real^N->bool)
      ==> (\(x:real^N).
               (cnj:real^2->real^2) ((f:real^N->real^2) (x:real^N))) measurable_on
          (s:real^N->bool) /\
          (\(x:real^N).
               (lift:real->real^1)
               ((vector_norm:real^2->real)
                ((cnj:real^2->real^2) ((f:real^N->real^2) (x:real^N))) rpow
                (real_of_num:num->real)2)) integrable_on
          (s:real^N->bool) [8]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [lspace; IN_ELIM_THM]),8;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Left-subtractivity of the inner product: <a|c> - <b|c> = <a-b|c>.         *)
(* ------------------------------------------------------------------------- *)

let LPRODUCT_LSUB = Miz3_inline.prove
 (`!(a:real^N->complex) b c (s:real^N->bool).
     a IN lspace s (&2) /\ b IN lspace s (&2) /\ c IN lspace s (&2)
     ==> lproduct s a c - lproduct s b c =
         lproduct s (\x. a x - b x) c`,
  ("@binding:Multivariate/lpspaces.ml:864:4:LPRODUCT_LSUB:0", {miz|!(a:real^N->real^2) b c s. (a IN lspace s (&2) /\ b IN lspace s (&2) /\ c IN lspace s (&2)
==> lproduct s a c - lproduct s b c = lproduct s (\x. a x - b x) c)
proof
  let a b c be real^N->real^2;
  let s be real^N->bool;
  assume a IN lspace s (&2) /\ b IN lspace s (&2) /\ c IN lspace s (&2) [hyp];
  (\x. a x * cnj (c x)) integrable_on s
  ==> integral s (\x. a x * cnj (c x)) - integral s (\x. b x * cnj (c x)) =
      integral s (\x. (a x - b x) * cnj (c x)) [sufficient3]
  proof
    assume (\x. a x * cnj (c x)) integrable_on s [hyp2];
    (\x. b x * cnj (c x)) integrable_on s
    ==> integral s (\x. a x * cnj (c x)) - integral s (\x. b x * cnj (c x)) =
        integral s (\x. (a x - b x) * cnj (c x)) [sufficient5]
    proof
      assume (\x. b x * cnj (c x)) integrable_on s [hyp3];
      forall x.
          x IN s
          ==> (\x. a x * cnj (c x) - b x * cnj (c x)) x =
              (\x. (a x - b x) * cnj (c x)) x [sufficient7]
      proof
        let x be real^N;
        assume x IN s [hyp4];
      qed by (REWRITE_TAC [] THEN SIMPLE_COMPLEX_ARITH_TAC), hyp, hyp2, hyp3, hyp4;
      integral s (\x. a x * cnj (c x) - b x * cnj (c x)) =
      integral s (\x. (a x - b x) * cnj (c x)) [sufficient6] by MATCH_MP_TAC INTEGRAL_EQ, sufficient7;
    qed by ASM_SIMP_TAC [GSYM INTEGRAL_SUB], hyp, hyp2, hyp3, sufficient6;
    (b IN lspace s (&2) /\ c IN lspace s (&2)
     ==> (\x. b x * cnj (c x)) integrable_on s)
    ==> integral s (\x. a x * cnj (c x)) - integral s (\x. b x * cnj (c x)) =
        integral s (\x. (a x - b x) * cnj (c x)) [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient5;
  qed by MP_TAC
    (ISPECL
       [`s:real^N->bool`;
       `b:real^N->complex`;
       `c:real^N->complex`] L2_CNJ_PRODUCT_INTEGRABLE), hyp, hyp2, sufficient4;
  (a IN lspace s (&2) /\ c IN lspace s (&2)
   ==> (\x. a x * cnj (c x)) integrable_on s)
  ==> integral s (\x. a x * cnj (c x)) - integral s (\x. b x * cnj (c x)) =
      integral s (\x. (a x - b x) * cnj (c x)) [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
  integral s (\x. a x * cnj (c x)) - integral s (\x. b x * cnj (c x)) =
  integral s (\x. (a x - b x) * cnj (c x)) [sufficient] by MP_TAC
    (ISPECL
       [`s:real^N->bool`;
       `a:real^N->complex`;
       `c:real^N->complex`] L2_CNJ_PRODUCT_INTEGRABLE), hyp, sufficient2;
qed by REWRITE_TAC [lproduct], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Continuity of the inner product under L^2 convergence in the first slot:  *)
(* if gn ---> g in L^2 norm (all in L^2) and h is a fixed L^2 function, then *)
(* <gn|h> ---> <g|h>.  The workhorse for extending bilinear identities from  *)
(* a dense class to all of L^2.                                              *)
(* ------------------------------------------------------------------------- *)

let LPRODUCT_L2LIM = Miz3_inline.prove
 (`!(gn:num->real^N->complex) (g:real^N->complex) (h:real^N->complex)
     (s:real^N->bool).
     (!n. gn n IN lspace s (&2)) /\ g IN lspace s (&2) /\
     h IN lspace s (&2) /\
     (!e. &0 < e ==> ?M. !n. n >= M
          ==> lnorm s (&2) (\x. gn n x - g x) < e)
     ==> ((\n. lproduct s (gn n) h) --> lproduct s g h)
         sequentially`,
  ("@binding:Multivariate/lpspaces.ml:885:4:LPRODUCT_L2LIM:0", {miz|!(gn:num->real^N->real^2) g h s. ((forall n. gn n IN lspace s (&2)) /\
g IN lspace s (&2) /\
h IN lspace s (&2) /\
(forall e.
     &0 < e
     ==> (exists M.
              forall n. n >= M ==> lnorm s (&2) (\x. gn n x - g x) < e))
==> ((\n. lproduct s (gn n) h) --> lproduct s g h) sequentially)
proof
  let gn be num->real^N->real^2;
  let g h be real^N->real^2;
  let s be real^N->bool;
  assume (forall n. gn n IN lspace s (&2)) /\
  g IN lspace s (&2) /\
  h IN lspace s (&2) /\
  (forall e.
       &0 < e
       ==> (exists M.
                forall n. n >= M ==> lnorm s (&2) (\x. gn n x - g x) < e)) [hyp];
  forall n. gn n IN lspace s (&2) [part] by MESON_TAC, hyp;
  g IN lspace s (&2) [part2] by MESON_TAC, hyp;
  h IN lspace s (&2) [part3] by MESON_TAC, hyp;
  forall e.
      &0 < e
      ==> (exists M.
               forall n. n >= M ==> lnorm s (&2) (\x. gn n x - g x) < e) [part4] by MESON_TAC, hyp;
  forall e.
      &0 < e
      ==> (exists N.
               forall n.
                   N <= n
                   ==> norm (lproduct s (gn n) h - lproduct s g h) < e) [sufficient]
  proof
    let e be real;
    assume &0 < e [hyp2];
    &0 <= lnorm s (&2) h [fact] by ASM_SIMP_TAC [LNORM_POS_LE], part3;
    &0 < lnorm s (&2) h + &1 [fact2] by ASM_REAL_ARITH_TAC, part, part2, part3, part4, hyp2, fact;
    &0 < e / (lnorm s (&2) h + &1)
    ==> (exists M.
             forall n.
                 n >= M
                 ==> lnorm s (&2) (\x. gn n x - g x) <
                     e / (lnorm s (&2) h + &1)) [fact3] by SPEC `e / (lnorm s (&2) (h:real^N->complex) + &1)`, part4;
    (exists M.
         forall n.
             n >= M
             ==> lnorm s (&2) (\x. gn n x - g x) <
                 e / (lnorm s (&2) h + &1))
    ==> (exists N.
             forall n.
                 N <= n ==> norm (lproduct s (gn n) h - lproduct s g h) < e) [sufficient3]
    proof
      assume exists M.
          forall n.
              n >= M
              ==> lnorm s (&2) (\x. gn n x - g x) < e / (lnorm s (&2) h + &1) [given];
      consider M such that forall n.
          n >= M
          ==> lnorm s (&2) (\x. gn n x - g x) < e / (lnorm s (&2) h + &1) [given_fact] by MESON_TAC, given;
      take M;
      let n be num;
      assume M <= n [hyp3];
      lproduct s (gn n) h - lproduct s g h = lproduct s (\x. gn n x - g x) h [first]
      proof
        gn n IN lspace s (&2) /\ g IN lspace s (&2) /\ h IN lspace s (&2) [sufficient4] by ASM_REWRITE_TAC [ETA_AX], part, part2, part3, hyp2, fact, fact2, given_fact, hyp3;
      qed by MATCH_MP_TAC LPRODUCT_LSUB, sufficient4;
      norm (lproduct s (\x. gn n x - g x) h) < e [second]
      proof
        exists y. norm (lproduct s (\x. gn n x - g x) h) <= y /\ y < e [sufficient5]
        proof
          take lnorm s (&2) (\x. gn n x - g x) * lnorm s (&2) h;
          thus norm (lproduct s (\x. gn n x - g x) h) <=
          lnorm s (&2) (\x. gn n x - g x) * lnorm s (&2) h
          proof
            (\x. gn n x - g x) IN lspace s (&2) /\
            (\x. (gn n x - g x) * cnj (h x)) integrable_on s [sufficient13]
            proof
              thus (\x. gn n x - g x) IN lspace s (&2)
              proof
                &0 <= &2 /\ (\x. gn n x) IN lspace s (&2) /\ g IN lspace s (&2) [sufficient15] by ASM_REWRITE_TAC [REAL_POS; ETA_AX], part, part2, part3, hyp2, fact, fact2, given_fact, hyp3;
              qed by MATCH_MP_TAC LSPACE_SUB, sufficient15;
              thus (\x. (gn n x - g x) * cnj (h x)) integrable_on s
              proof
                (\x. gn n x - g x) IN lspace s (&2) /\ h IN lspace s (&2) [sufficient14] by ASM_SIMP_TAC [LSPACE_SUB; REAL_POS; ETA_AX], part, part2, part3, hyp2, fact, fact2, given_fact, hyp3;
              qed by MATCH_MP_TAC L2_CNJ_PRODUCT_INTEGRABLE, sufficient14;
            end;
            (\x. gn n x - g x) IN lspace s (&2) /\
            h IN lspace s (&2) /\
            (\x. (\x. gn n x - g x) x * cnj (h x)) integrable_on s [sufficient12] by ASM_REWRITE_TAC [], part, part2, part3, hyp2, fact, fact2, given_fact, hyp3, sufficient13;
          qed by MATCH_MP_TAC LPRODUCT_CAUCHY_SCHWARZ, sufficient12;
          thus lnorm s (&2) (\x. gn n x - g x) * lnorm s (&2) h < e
          proof
            exists y.
                lnorm s (&2) (\x. gn n x - g x) * lnorm s (&2) h <= y /\ y < e [sufficient6]
            proof
              take lnorm s (&2) (\x. gn n x - g x) * (lnorm s (&2) h + &1);
              thus lnorm s (&2) (\x. gn n x - g x) * lnorm s (&2) h <=
              lnorm s (&2) (\x. gn n x - g x) * (lnorm s (&2) h + &1)
              proof
                &0 <= lnorm s (&2) (\x. gn n x - g x) /\
                lnorm s (&2) h <= lnorm s (&2) h + &1 [sufficient10]
                proof
                  thus &0 <= lnorm s (&2) (\x. gn n x - g x)
                  proof
                    (\x. gn n x - g x) IN lspace s (&2) [sufficient11] by ASM_SIMP_TAC [LSPACE_SUB; REAL_POS; ETA_AX], part, part2, part3, hyp2, fact, fact2, given_fact, hyp3;
                  qed by MATCH_MP_TAC LNORM_POS_LE, sufficient11;
                  thus lnorm s (&2) h <= lnorm s (&2) h + &1 by ASM_REAL_ARITH_TAC;
                end;
              qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient10;
              thus lnorm s (&2) (\x. gn n x - g x) * (lnorm s (&2) h + &1) < e
              proof
                e = e / (lnorm s (&2) h + &1) * (lnorm s (&2) h + &1) [first2] by ASM_SIMP_TAC [REAL_DIV_RMUL; REAL_LT_IMP_NZ], part, part2, part3, hyp2, fact, fact2, given_fact, hyp3;
                lnorm s (&2) (\x. gn n x - g x) * (lnorm s (&2) h + &1) <
                e / (lnorm s (&2) h + &1) * (lnorm s (&2) h + &1) [second2]
                proof
                  n >= M [sufficient9] by ASM_REWRITE_TAC [GE], part, part2, part3, hyp2, fact, fact2, hyp3;
                  lnorm s (&2) (\x. gn n x - g x) < e / (lnorm s (&2) h + &1) [sufficient8] by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, hyp2, fact, fact2, given_fact, hyp3, sufficient9;
                  lnorm s (&2) (\x. gn n x - g x) < e / (lnorm s (&2) h + &1) /\
                  &0 < lnorm s (&2) h + &1 [sufficient7] by ASM_REWRITE_TAC [], part, part2, part3, hyp2, fact, fact2, given_fact, hyp3, sufficient8;
                qed by MATCH_MP_TAC REAL_LT_RMUL, sufficient7;
              qed by SUBGOAL_THEN
                `e = (e / (lnorm s (&2) (h:real^N->complex) + &1)) *
                                      (lnorm s (&2) h + &1)`
                SUBST1_TAC, part, part2, part3, hyp2, fact, fact2, given_fact, hyp3, first2, second2;
            end;
          qed by MATCH_MP_TAC REAL_LET_TRANS, sufficient6;
        end;
      qed by MATCH_MP_TAC REAL_LET_TRANS, sufficient5;
    qed by SUBGOAL_THEN
      `lproduct s (gn n) h - lproduct s g h =
        lproduct s (\x. (gn:num->real^N->complex) n x - g x) h`
      SUBST1_TAC, part, part2, part3, hyp2, fact, fact2, given_fact, hyp3, first, second;
    (&0 < e / (lnorm s (&2) h + &1)
     ==> (exists M.
              forall n.
                  n >= M
                  ==> lnorm s (&2) (\x. gn n x - g x) <
                      e / (lnorm s (&2) h + &1)))
    ==> (exists N.
             forall n.
                 N <= n ==> norm (lproduct s (gn n) h - lproduct s g h) < e) [sufficient2] by ASM_SIMP_TAC [REAL_LT_DIV], part, part2, part3, hyp2, fact, fact2, sufficient3;
  qed by MATCH_MP_TAC, sufficient2, fact3;
qed by REWRITE_TAC [LIM_SEQUENTIALLY; dist], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Continuity of the inner product in the SECOND slot: mn -> m in L^2        *)
(* (with d a fixed L^2 function) ==> <d|mn> -> <d|m>.  Via conjugate         *)
(* symmetry (LPRODUCT_SYM) and first-slot continuity (LPRODUCT_L2LIM).       *)
(* ------------------------------------------------------------------------- *)

let LPRODUCT_L2LIM_RSLOT = Miz3_inline.prove
 (`!(mn:num->real^N->complex) (m:real^N->complex) (d:real^N->complex)
     (s:real^N->bool).
     (!n. mn n IN lspace s (&2)) /\ m IN lspace s (&2) /\
     d IN lspace s (&2) /\
     (!e. &0 < e ==> ?M. !n. n >= M
          ==> lnorm s (&2) (\x. mn n x - m x) < e)
     ==> ((\n. lproduct s d (mn n)) --> lproduct s d m)
         sequentially`,
  ("@binding:Multivariate/lpspaces.ml:939:4:LPRODUCT_L2LIM_RSLOT:0", {miz|!(mn:num->real^N->real^2) m d s. ((forall n. mn n IN lspace s (&2)) /\
m IN lspace s (&2) /\
d IN lspace s (&2) /\
(forall e.
     &0 < e
     ==> (exists M.
              forall n. n >= M ==> lnorm s (&2) (\x. mn n x - m x) < e))
==> ((\n. lproduct s d (mn n)) --> lproduct s d m) sequentially)
proof
  let mn be num->real^N->real^2;
  let m d be real^N->real^2;
  let s be real^N->bool;
  assume (forall n. mn n IN lspace s (&2)) /\
  m IN lspace s (&2) /\
  d IN lspace s (&2) /\
  (forall e.
       &0 < e
       ==> (exists M.
                forall n. n >= M ==> lnorm s (&2) (\x. mn n x - m x) < e)) [hyp];
  (\n. lproduct s d (mn n)) = (\n. cnj (lproduct s (mn n) d)) [first]
  proof
    now [sufficient2]
      let k be num;
      thus lproduct s d (mn k) = cnj (lproduct s (mn k) d)
      proof
        d IN lspace s (&2) /\ (\x. mn k x) IN lspace s (&2) [sufficient4] by ASM_SIMP_TAC [ETA_AX], hyp;
        (\x. d x * cnj (mn k x)) integrable_on s [sufficient3] by MATCH_MP_TAC L2_CNJ_PRODUCT_INTEGRABLE, sufficient4;
      qed by MATCH_MP_TAC LPRODUCT_SYM, sufficient3;
    end;
    forall x. lproduct s d (mn x) = cnj (lproduct s (mn x) d) [sufficient] by X_GEN_TAC `k:num`, hyp, sufficient2;
  qed by REWRITE_TAC [FUN_EQ_THM], sufficient;
  ((\n. cnj (lproduct s (mn n) d)) --> lproduct s d m) sequentially [second]
  proof
    lproduct s d m = cnj (lproduct s m d) [first2]
    proof
      d IN lspace s (&2) /\ m IN lspace s (&2) [sufficient6] by ASM_SIMP_TAC [ETA_AX], hyp;
      (\x. d x * cnj (m x)) integrable_on s [sufficient5] by MATCH_MP_TAC L2_CNJ_PRODUCT_INTEGRABLE, sufficient6;
    qed by MATCH_MP_TAC LPRODUCT_SYM, sufficient5;
    ((\n. cnj (lproduct s (mn n) d)) --> cnj (lproduct s m d)) sequentially [second2]
    proof
      ((\n. lproduct s (mn n) d) --> lproduct s m d) sequentially [sufficient7] by MATCH_MP_TAC LPRODUCT_L2LIM, hyp;
    qed by REWRITE_TAC [LIM_CNJ], sufficient7;
  qed by SUBGOAL_THEN
    `lproduct s d m = cnj(lproduct s (m:real^N->complex) d)`
    SUBST1_TAC, hyp, first2, second2;
qed by SUBGOAL_THEN
  `(\n. lproduct s d (mn n)) =
    (\n. cnj(lproduct s ((mn:num->real^N->complex) n) d))`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Completeness (Riesz-Fischer).                                             *)
(* ------------------------------------------------------------------------- *)

let LSPACE_SUMMABLE_UNIV = prove
 (`!f:num->real^M->real^N p s.
        &1 <= p /\
        (!i. f i IN lspace s p) /\
        real_summable (:num) (\i. lnorm s p (f i))
        ==> ?g. g IN lspace s p /\
                !e. &0 < e  ==> eventually
                                  (\n. lnorm s p (\x. vsum (0..n) (\i. f i x) -
                                                      g(x)) < e)
                                  sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM REAL_SUMS_INFSUM]) THEN
  ABBREV_TAC `M = real_infsum (:num) (\i. lnorm s p (f i:real^M->real^N))` THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `g = \n x:real^M. vsum(0..n) (\i. lift(norm(f i x:real^N)))` THEN
  SUBGOAL_THEN `!n:num. lnorm s p (g n:real^M->real^1) <= M` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "g" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_LNORM o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; LSPACE_NORM; ETA_AX] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
    REWRITE_TAC[LNORM_NORM] THEN EXPAND_TAC "M" THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SET_RULE `s = UNIV INTER s`] THEN
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM THEN
    ASM_SIMP_TAC[LNORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n:num. (g n:real^M->real^1) IN lspace s p` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC LSPACE_VSUM THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[FINITE_NUMSEG]] THEN
    ASM_SIMP_TAC[LSPACE_NORM; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n:num x:real^M. &0 <= drop(g n x)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "g" THEN
    SIMP_TAC[DROP_VSUM; FINITE_NUMSEG; LIFT_DROP] THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    REWRITE_TAC[o_DEF; LIFT_DROP; NORM_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\i:num x:real^M. lift(drop(g i x) rpow p)`; `s:real^M->bool`]
        BEPPO_LEVI_MONOTONE_CONVERGENCE_INCREASING) THEN
  REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [MATCH_MP_TAC(TAUT `b /\ a /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN
      SIMP_TAC[DROP_VSUM; FINITE_NUMSEG] THEN
      MATCH_MP_TAC RPOW_LE2 THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
        REWRITE_TAC[o_DEF; LIFT_DROP; NORM_POS_LE];
        SIMP_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_LE_ADDR] THEN
        REWRITE_TAC[o_DEF; LIFT_DROP; NORM_POS_LE];
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k x. drop((g:num->real^M->real^1) k x) = norm(g k x)`
     (fun th -> REWRITE_TAC[th])
    THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[NORM_REAL; GSYM drop] THEN
      ASM_REWRITE_TAC[real_abs];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LSPACE_IMP_INTEGRABLE; ETA_AX] THEN
    REWRITE_TAC[bounded] THEN EXISTS_TAC `M rpow p` THEN
      REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `n:num` THEN
      DISCH_THEN(K ALL_TAC) THEN
    ASM_SIMP_TAC[INTEGRAL_LNORM_RPOW; ETA_AX;
                 REAL_ARITH `&1 <= p ==> ~(p = &0)`] THEN
    REWRITE_TAC[NORM_LIFT; REAL_ABS_RPOW] THEN
    MATCH_MP_TAC RPOW_LE2 THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 <= p ==> &0 <= p`] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= x /\ x <= a ==> &0 <= abs x /\ abs x <= a`) THEN
    ASM_SIMP_TAC[LNORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`hp:real^M->real^1`; `k:real^M->bool`] THEN
  STRIP_TAC THEN
  ABBREV_TAC `h:real^M->real^1 = \x. lift(drop(hp x) rpow (inv p))` THEN
  SUBGOAL_THEN
   `!x. x IN s DIFF k ==> ((\i. g i x) --> ((h:real^M->real^1) x)) sequentially`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`lift o (\x. x rpow (inv p)) o drop`;
      `sequentially`; `\i. lift(drop((g:num->real^M->real^1) i x) rpow p)`;
      `(hp:real^M->real^1) x`]
        LIM_CONTINUOUS_FUNCTION) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM LIFT_DROP] THEN
      REWRITE_TAC[GSYM REAL_CONTINUOUS_CONTINUOUS_ATREAL] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_AT_RPOW THEN
      REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[o_DEF; LIFT_DROP] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_MUL_RINV;
                 REAL_ARITH `&1 <= p ==> ~(p = &0)`] THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1; LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN s DIFF k ==> summable (:num) (\i. (f:num->real^M->real^N) i x)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
    REWRITE_TAC[summable] THEN EXISTS_TAC `(h:real^M->real^1) x` THEN
    REWRITE_TAC[sums; INTER_UNIV] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FUN_EQ_THM]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[summable] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:real^M->real^N` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!n x. x IN s DIFF k
          ==> norm(vsum (0..n) (\i. (f:num->real^M->real^N) i x)) <= drop(h x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VSUM_NORM_TRIANGLE THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM LIFT_DROP] THEN
    SIMP_TAC[LIFT_SUM; FINITE_NUMSEG] THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_DROP_LBOUND) THEN
    EXISTS_TAC `\n. vsum (0..n)
                   (\i. lift(norm((f:num->real^M->real^N) i x)))` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[FUN_EQ_THM]) THEN ASM_SIMP_TAC[IN_DIFF];
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `n:num` THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      SIMP_TAC[DROP_VSUM; FINITE_NUMSEG; o_DEF; LIFT_DROP] THEN
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      REWRITE_TAC[SUBSET; IN_NUMSEG; NORM_POS_LE; FINITE_NUMSEG] THEN
      UNDISCH_TAC `n:num <= m` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN s DIFF k ==> norm((l:real^M->real^N) x) <= drop(h x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
    EXISTS_TAC `\n. vsum ((:num) INTER (0..n))
                         (\i. (f:num->real^M->real^N) i x)` THEN
    ASM_SIMP_TAC[IN_DIFF; GSYM sums; TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_SIMP_TAC[INTER_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REWRITE_TAC[lspace; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURABLE_ON_LIMIT THEN
      EXISTS_TAC `\n x. vsum (0..n) (\i. (f:num->real^M->real^N) i x)` THEN
      EXISTS_TAC `k:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[SET_RULE `0..n = UNIV INTER (0..n)`] THEN
      ASM_REWRITE_TAC[GSYM sums] THEN GEN_TAC THEN
      REWRITE_TAC[INTER_UNIV] THEN MATCH_MP_TAC MEASURABLE_ON_VSUM THEN
      RULE_ASSUM_TAC(REWRITE_RULE[lspace; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG];
      DISCH_TAC] THEN
    MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
    EXISTS_TAC
     `\x. if x IN k then lift(norm(l x:real^N) rpow p)
          else (hp:real^M->real^1) x` THEN
    ASM_SIMP_TAC[MEASURABLE_ON_LIFT_RPOW; MEASURABLE_ON_NORM; ETA_AX;
                 REAL_ARITH `&1 <= p ==> &0 < p`] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(hp:real^M->real^1) integrable_on s` THEN
      MATCH_MP_TAC INTEGRABLE_SPIKE THEN
      EXISTS_TAC `k:real^M->bool` THEN ASM_SIMP_TAC[IN_DIFF];
      REWRITE_TAC[NORM_LIFT; REAL_ABS_RPOW; REAL_ABS_NORM] THEN
      GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[LIFT_DROP; REAL_LE_REFL] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `drop(h(x:real^M)) rpow p` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE; IN_DIFF] THEN
        ASM_REAL_ARITH_TAC;
        EXPAND_TAC "h" THEN REWRITE_TAC[LIFT_DROP] THEN
        MATCH_MP_TAC(REAL_ARITH `x = y pow 1 ==> x <= y`) THEN
        MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC `drop(hp(x:real^M)) rpow (inv p * p)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_RPOW THEN
          MATCH_MP_TAC(ISPEC `sequentially` LIM_DROP_LBOUND) THEN
          EXISTS_TAC `\k. lift(drop((g:num->real^M->real^1) k x) rpow p)` THEN
          ASM_SIMP_TAC[IN_DIFF; TRIVIAL_LIMIT_SEQUENTIALLY] THEN
          ASM_SIMP_TAC[LIFT_DROP; RPOW_POS_LE; EVENTUALLY_TRUE];
          ASM_SIMP_TAC[REAL_MUL_LINV; REAL_ARITH `&1 <= p ==> ~(p = &0)`] THEN
          REWRITE_TAC[RPOW_POW]]]];
    DISCH_TAC] THEN
  SUBGOAL_THEN `!x:real^M. x IN s DIFF k ==> &0 <= drop(h x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LE_TRANS; NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^M. x IN s DIFF k ==> &0 <= drop(hp x)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_DROP_LBOUND) THEN
    EXISTS_TAC `\k. lift(drop((g:num->real^M->real^1) k x) rpow p)` THEN
    ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; LIFT_DROP; RPOW_POS_LE] THEN
    REWRITE_TAC[EVENTUALLY_TRUE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n x. lift(norm(vsum (0..n) (\i. (f:num->real^M->real^N) i x) - l x)
                    rpow p)`;
    `(\x. vec 0):real^M->real^1`;
    `\x:real^M. &2 rpow p % lift(drop(h x) rpow p)`;
    `s DIFF k:real^M->bool`]
   DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[lnorm; INTEGRAL_0; REAL_INTEGRAL_0; INTEGRABLE_0] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] INTEGRABLE_SPIKE_SET) THEN
      EXISTS_TAC `s:real^M->bool` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          NEGLIGIBLE_SUBSET)) THEN SET_TAC[];
        MATCH_MP_TAC LSPACE_IMP_INTEGRABLE THEN
        MATCH_MP_TAC LSPACE_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC LSPACE_VSUM THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG] THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC INTEGRABLE_CMUL THEN EXPAND_TAC "h" THEN
      REWRITE_TAC[LIFT_DROP] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] INTEGRABLE_SPIKE) THEN
      EXISTS_TAC `hp:real^M->real^1` THEN
      EXISTS_TAC `{}:real^M->bool` THEN
      ASM_SIMP_TAC[DIFF_EMPTY; NEGLIGIBLE_EMPTY; RPOW_RPOW] THEN
      ASM_SIMP_TAC[REAL_MUL_LINV; REAL_ARITH `&1 <= p ==> ~(p = &0)`] THEN
      REWRITE_TAC[LIFT_DROP; RPOW_POW; REAL_POW_1] THEN
      UNDISCH_TAC `(hp:real^M->real^1) integrable_on s` THEN
      MATCH_MP_TAC INTEGRABLE_SPIKE_SET THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        NEGLIGIBLE_SUBSET)) THEN SET_TAC[];
      REWRITE_TAC[DROP_CMUL; GSYM RPOW_MUL; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_REAL; GSYM drop] THEN
      REWRITE_TAC[REAL_ABS_NORM; LIFT_DROP; REAL_ABS_RPOW] THEN
      MATCH_MP_TAC RPOW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MATCH_MP_TAC(NORM_ARITH
       `norm(x:real^N) <= a /\ norm(y) <= a ==> norm(x - y) <= &2 * a`) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:real^M` THEN STRIP_TAC THEN
      MATCH_MP_TAC LIM_NULL_RPOW THEN
      CONJ_TAC THENL [REWRITE_TAC[o_DEF]; ASM_REAL_ARITH_TAC] THEN
      REWRITE_TAC[GSYM LIM_NULL_NORM] THEN REWRITE_TAC[GSYM LIM_NULL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[sums; INTER_UNIV]) THEN
      ASM_SIMP_TAC[]];
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o LAND_CONV o ABS_CONV)
     [GSYM LIFT_DROP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ; o_DEF] LIM_NULL_RPOW)) THEN
    DISCH_THEN(MP_TAC o SPEC `inv p:real`) THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[tendsto; DIST_0; NORM_REAL; GSYM drop; LIFT_DROP] THEN
    MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    SUBGOAL_THEN
     `!f:real^M->real^1. integral (s DIFF k) f = integral s f`
    MP_TAC THENL [ALL_TAC; SIMP_TAC[REAL_ARITH `abs(x) < e ==> x < e`]] THEN
    GEN_TAC THEN MATCH_MP_TAC INTEGRAL_SPIKE_SET THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      NEGLIGIBLE_SUBSET)) THEN SET_TAC[]]);;

let LSPACE_SUMMABLE = prove
 (`!f:num->real^M->real^N p s t.
        &1 <= p /\
        (!i. i IN t ==> f i IN lspace s p) /\
        real_summable t (\i. lnorm s p (f i))
        ==> ?g. g IN lspace s p /\
                ((\n. lnorm s p (\x. vsum (t INTER (0..n)) (\i. f i x) - g x))
                 ---> &0) sequentially`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_SUMMABLE_RESTRICT] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
    [`(\n:num x. if n IN t then f n x else vec 0):num->real^M->real^N`;
     `p:real`; `s:real^M->bool`] LSPACE_SUMMABLE_UNIV) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `(i:num) IN t` THEN
      ASM_SIMP_TAC[LSPACE_0; ETA_AX; REAL_ARITH `&1 <= p ==> ~(p = &0)`];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [real_summable]) THEN
      REWRITE_TAC[real_summable] THEN MATCH_MP_TAC MONO_EXISTS THEN
      GEN_TAC THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[ETA_AX; LNORM_0; REAL_ARITH `&1 <= p ==> ~(p = &0)`]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:real^M->real^N` THEN
    ASM_CASES_TAC `(g:real^M->real^N) IN lspace s p` THEN
    ASM_REWRITE_TAC[tendsto_real] THEN
    MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[REAL_SUB_RZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x = y ==> x < e ==> abs y < e`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LNORM_POS_LE THEN MATCH_MP_TAC LSPACE_SUB THEN
      ASM_SIMP_TAC[REAL_ARITH `&1 <= p ==> &0 <= p`] THEN
      MATCH_MP_TAC LSPACE_VSUM THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; REAL_ARITH `&1 <= p ==> &0 < p`] THEN
      X_GEN_TAC `i:num` THEN ASM_CASES_TAC `(i:num) IN t` THEN
      ASM_SIMP_TAC[ETA_AX; LSPACE_0; REAL_ARITH `&1 <= p ==> ~(p = &0)`];
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `x:real^M` THEN REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN
      REWRITE_TAC[SET_RULE `s INTER t = {x | x IN t /\ x IN s}`]]]);;

let RIESZ_FISCHER = prove
 (`!f:num->real^M->real^N p s.
        &1 <= p /\ (!n. (f n) IN lspace s p) /\
        (!e. &0 < e
             ==> ?N. !m n. m >= N /\ n >= N
                           ==> lnorm s p (\x. f m x - f n x) < e)
        ==> ?g. g IN lspace s p /\
                !e. &0 < e
                    ==> ?N. !n. n >= N
                                ==> lnorm s p (\x. f n x - g x) < e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?k:num->num.
        (!n. k n < k (SUC n)) /\
        (!n. lnorm s p ((\x. f (k(SUC n)) x - f (k n) x):real^M->real^N)
             < inv(&2 pow n))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN `n:num` o SPEC `inv(&2 pow n)`) THEN
    REWRITE_TAC[REAL_LT_INV_EQ; REAL_LT_POW2; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num->num`) THEN
    MP_TAC(prove_recursive_functions_exist num_RECURSION
     `k 0 = N 0 /\
      !n. k(SUC n) = MAX (k n + 1) (MAX (N n) (N(SUC n)))`) THEN
    MATCH_MP_TAC MONO_EXISTS THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_RULE `n < MAX (n + 1) m`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ARITH_TAC; SPEC_TAC(`n:num`,`n:num`)] THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n x. f (k(SUC n)) x - (f:num->real^M->real^N) (k n) x`;
    `p:real`; `s:real^M->bool`] LSPACE_SUMMABLE_UNIV) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[LSPACE_SUB; ETA_AX; REAL_ARITH `&1 <= p ==> &0 <= p`] THEN
    MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\n. inv(&2) pow n` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_GP THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[GSYM REAL_INV_POW] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x < y ==> abs x <= y`) THEN
      ASM_SIMP_TAC[LNORM_POS_LE; LSPACE_SUB; ETA_AX;
                   REAL_ARITH `&1 <= p ==> &0 <= p`]];
    DISCH_THEN(X_CHOOSE_THEN `g:real^M->real^N` MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "*")) THEN
    EXISTS_TAC `\x. (g:real^M->real^N) x + f (k 0:num) x` THEN
    ASM_SIMP_TAC[LSPACE_ADD; ETA_AX; REAL_ARITH `&1 <= p ==> &0 <= p`] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    REMOVE_THEN "*" (MP_TAC o SPEC `e / &2`) THEN
    ASM_REWRITE_TAC[REAL_HALF; EVENTUALLY_SEQUENTIALLY] THEN
    REWRITE_TAC[ADD1; VSUM_DIFFS_ALT; LE_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "+")) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
    ASM_REWRITE_TAC[REAL_HALF; GE] THEN
    DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
    EXISTS_TAC `MAX N1 N2` THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[ARITH_RULE `MAX N1 N2 <= n <=> N1 <= n /\ N2 <= n`] THEN
    STRIP_TAC THEN REMOVE_THEN "+" (MP_TAC o SPEC `n:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k(n + 1):num`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `n + 1` THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; SPEC_TAC(`n + 1`,`m:num`)] THEN
      INDUCT_TAC THEN REWRITE_TAC[LE_0] THEN
      MATCH_MP_TAC(ARITH_RULE
       `m <= k m /\ k m < k(SUC m) ==> SUC m <= k(SUC m)`) THEN
      ASM_REWRITE_TAC[];
      REPEAT DISCH_TAC THEN
      ONCE_REWRITE_TAC[VECTOR_ARITH
       `f n x - (g x + f (k 0) x):real^N =
        (f (k (n + 1)) x - f (k 0) x - g x) +
        --(f (k (n + 1)) x - f n x)`] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) LNORM_TRIANGLE o lhand o snd) THEN
      ASM_SIMP_TAC[LSPACE_SUB; LSPACE_NEG; ETA_AX;
                    REAL_ARITH `&1 <= p ==> &0 <= p`] THEN
      MATCH_MP_TAC(REAL_ARITH
       `x < e / &2 /\ y < e / &2 ==> z <= x + y ==> z < e`) THEN
      ASM_SIMP_TAC[LNORM_NEG; LSPACE_SUB; ETA_AX;
                   REAL_ARITH `&1 <= p ==> &0 <= p`]]]);;

(* ------------------------------------------------------------------------- *)
(* A sort of dominated convergence theorem for L_p spaces.                   *)
(* ------------------------------------------------------------------------- *)

let LSPACE_DOMINATED_CONVERGENCE = prove
 (`!f:num->real^M->real^N g h:real^M->real^N s p k.
        &0 < p /\
        (!n. (f n) IN lspace s p) /\ h IN lspace s p /\
        (!n x. x IN s ==> norm(f n x) <= norm(h x)) /\
        negligible k /\
        (!x. x IN s DIFF k ==> ((\n. f n x) --> g(x)) sequentially)
        ==> g IN lspace s p /\
            ((\n. lnorm s p (\x. f n x - g x)) ---> &0) sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\n x. lift(norm((f:num->real^M->real^N) n x) rpow p)`;
    `\x. lift(norm((g:real^M->real^N) x) rpow p)`;
    `\x. lift(norm((h:real^M->real^N) x) rpow p)`;
    `s DIFF k:real^M->bool`] DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP LSPACE_IMP_INTEGRABLE o SPEC `k:num`) THEN
      MATCH_MP_TAC INTEGRABLE_SPIKE_SET THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          NEGLIGIBLE_SUBSET)) THEN SET_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP LSPACE_IMP_INTEGRABLE) THEN
      MATCH_MP_TAC INTEGRABLE_SPIKE_SET THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          NEGLIGIBLE_SUBSET)) THEN SET_TAC[];
      MAP_EVERY X_GEN_TAC [`k:num`; `x:real^M`] THEN
      REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
      REWRITE_TAC[NORM_LIFT; REAL_ABS_RPOW; REAL_ABS_NORM; LIFT_DROP] THEN
      MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE];
      X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o ISPEC
       `(lift o (\x. x rpow p) o  drop) o (lift o (norm:real^N->real))` o
         MATCH_MP(REWRITE_RULE[IMP_CONJ_ALT] LIM_CONTINUOUS_FUNCTION)) THEN
      ASM_SIMP_TAC[o_THM; DROP_VEC; RPOW_ZERO; REAL_LT_IMP_NZ; LIFT_NUM] THEN
      REWRITE_TAC[o_THM; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM LIFT_DROP] THEN
      REWRITE_TAC[GSYM REAL_CONTINUOUS_CONTINUOUS_ATREAL] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_AT_RPOW THEN
      REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC];
    STRIP_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REWRITE_TAC[lspace; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURABLE_ON_LIMIT THEN
      EXISTS_TAC `f:num->real^M->real^N` THEN
      EXISTS_TAC `k:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[lspace; IN_ELIM_THM]) THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE
       [TAUT `a ==> b ==> c <=> b ==> a ==> c`] INTEGRABLE_SPIKE_SET)) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        NEGLIGIBLE_SUBSET)) THEN SET_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN s DIFF k
        ==> norm((g:real^M->real^N) x) <= norm((h:real^M->real^N) x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^M` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
    EXISTS_TAC `\n. (f:num->real^M->real^N) n x` THEN
    ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_DIFF]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n x. lift(norm((f:num->real^M->real^N) n x - g x) rpow p)`;
    `(\x. vec 0):real^M->real^1`;
    `\x. lift(norm(&2 % (h:real^M->real^N) x) rpow p)`;
    `s DIFF k:real^M->bool`] DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN
      SUBGOAL_THEN `(\x. (f:num->real^M->real^N) k x - g x) IN lspace s p`
      MP_TAC THENL
       [ASM_SIMP_TAC[LSPACE_SUB; REAL_LT_IMP_LE; ETA_AX]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP LSPACE_IMP_INTEGRABLE) THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRABLE_SPIKE_SET THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          NEGLIGIBLE_SUBSET)) THEN SET_TAC[];
      REWRITE_TAC[NORM_MUL; RPOW_MUL; LIFT_CMUL] THEN
      MATCH_MP_TAC INTEGRABLE_CMUL THEN
      UNDISCH_TAC `(h:real^M->real^N) IN lspace s p` THEN
      DISCH_THEN(MP_TAC o MATCH_MP LSPACE_IMP_INTEGRABLE) THEN
      MATCH_MP_TAC INTEGRABLE_SPIKE_SET THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          NEGLIGIBLE_SUBSET)) THEN SET_TAC[];
      MAP_EVERY X_GEN_TAC [`k:num`; `x:real^M`] THEN
      REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
      REWRITE_TAC[NORM_LIFT; REAL_ABS_RPOW; REAL_ABS_NORM; LIFT_DROP] THEN
      MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC(NORM_ARITH
        `norm(x:real^N) <= norm(z) /\ norm(y) <= norm z
         ==> norm(x - y) <= norm(&2 % z:real^N)`) THEN
      ASM_SIMP_TAC[IN_DIFF];
      X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `!x. x IN s DIFF k
            ==> ((\n. (f:num->real^M->real^N) n x) --> g x) sequentially` THEN
      DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [LIM_NULL] THEN
      DISCH_THEN(MP_TAC o ISPEC
       `(lift o (\x. x rpow p) o  drop) o (lift o (norm:real^N->real))` o
         MATCH_MP(REWRITE_RULE[IMP_CONJ_ALT] LIM_CONTINUOUS_FUNCTION)) THEN
      ASM_SIMP_TAC[o_THM; DROP_VEC; RPOW_ZERO; REAL_LT_IMP_NZ; LIFT_NUM] THEN
      ASM_SIMP_TAC[NORM_0; RPOW_ZERO; REAL_LT_IMP_NZ; LIFT_DROP; LIFT_NUM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM LIFT_DROP] THEN
      REWRITE_TAC[GSYM REAL_CONTINUOUS_CONTINUOUS_ATREAL] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_AT_RPOW THEN
      REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[INTEGRAL_0; TENDSTO_REAL; lnorm; o_DEF; LIFT_DROP; LIFT_NUM] THEN
  DISCH_THEN(MP_TAC o ISPEC `lift o (\x. x rpow inv p) o  drop` o
     MATCH_MP(REWRITE_RULE[IMP_CONJ_ALT] LIM_CONTINUOUS_FUNCTION)) THEN
  ASM_SIMP_TAC[o_THM; DROP_VEC; RPOW_ZERO; REAL_LT_IMP_NZ; LIFT_NUM] THEN
  ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ; LIFT_NUM] THEN ANTS_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM LIFT_DROP] THEN
    REWRITE_TAC[GSYM REAL_CONTINUOUS_CONTINUOUS_ATREAL] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_AT_RPOW THEN
    REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] LIM_TRANSFORM) THEN
  MATCH_MP_TAC LIM_EVENTUALLY THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
  X_GEN_TAC `k:num` THEN REWRITE_TAC[VECTOR_SUB_EQ] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC INTEGRAL_SPIKE_SET THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          NEGLIGIBLE_SUBSET)) THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Approximation of functions in L_p by bounded ones and continuous ones,    *)
(* and (for bounded domain sets) by purely polynomial ones.                  *)
(* ------------------------------------------------------------------------- *)

let LSPACE_APPROXIMATE_BOUNDED = prove
 (`!f:real^M->real^N s p e.
        &0 < p /\ measurable s /\ f IN lspace s p /\ &0 < e
        ==> ?g. g IN lspace s p /\
                bounded (IMAGE g s) /\
                lnorm s p (\x. f x - g x) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(\n x. (lambda i. max (--(&n)) (min (&n) ((f:real^M->real^N)(x)$i))))
     :num->real^M->real^N`;
    `f:real^M->real^N`;
    `f:real^M->real^N`;
    `s:real^M->bool`; `p:real`; `{}:real^M->bool`]
        LSPACE_DOMINATED_CONVERGENCE) THEN
  ASM_REWRITE_TAC[NEGLIGIBLE_EMPTY] THEN
  MATCH_MP_TAC(TAUT
   `b /\ c /\ a /\ (a /\ d ==> e)
    ==> (a /\ b /\ c ==> d) ==> e`) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NORM_LE_COMPONENTWISE THEN
    SIMP_TAC[LAMBDA_BETA] THEN REAL_ARITH_TAC;
    X_GEN_TAC `x:real^M` THEN REWRITE_TAC[DIFF_EMPTY] THEN DISCH_TAC THEN
    MATCH_MP_TAC LIM_EVENTUALLY THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    MP_TAC(ISPEC
      `sup(IMAGE (\i. abs((f:real^M->real^N) x$i)) (1..dimindex(:N)))`
      REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
    SIMP_TAC[REAL_SUP_LE_FINITE; FINITE_NUMSEG; NUMSEG_EMPTY;
             NOT_LT; DIMINDEX_GE_1; FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
    SIMP_TAC[FORALL_IN_IMAGE; IN_NUMSEG; CART_EQ; LAMBDA_BETA] THEN
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `abs(x) <= n ==> max (--n) (min n x) = x`) THEN
    ASM_MESON_TAC[REAL_OF_NUM_LE; REAL_LE_TRANS];
    X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`s:real^M->bool`; `p:real`; `vec n:real^N`] LSPACE_CONST) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(f:real^M->real^N) IN lspace s p` THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE
     [TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`] LSPACE_MIN)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`s:real^M->bool`; `p:real`; `--vec n:real^N`] LSPACE_CONST) THEN
    ASM_REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE
     [TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`] LSPACE_MAX)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[] `x = y ==> x IN s ==> y IN s`) THEN
    SIMP_TAC[FUN_EQ_THM; CART_EQ; LAMBDA_BETA; VEC_COMPONENT;
             VECTOR_NEG_COMPONENT] THEN REAL_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (MP_TAC o SPEC `n:num`)) THEN
    REWRITE_TAC[LE_REFL; REAL_SUB_RZERO] THEN DISCH_TAC THEN
    EXISTS_TAC
     `(\x. (lambda i. max (-- &n) (min (&n) ((f:real^M->real^N) x$i))))
      :real^M->real^N` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[bounded; FORALL_IN_IMAGE] THEN
      EXISTS_TAC `&(dimindex(:N)) * &n` THEN
      X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      W(MP_TAC o PART_MATCH lhand NORM_LE_L1 o lhand o snd) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
      GEN_REWRITE_TAC
        (RAND_CONV o LAND_CONV o RAND_CONV) [GSYM CARD_NUMSEG_1] THEN
      MATCH_MP_TAC SUM_BOUND THEN
      SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; LAMBDA_BETA] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `abs(x) < e ==> x < e`) THEN
      ONCE_REWRITE_TAC[GSYM LNORM_NEG] THEN
      ASM_REWRITE_TAC[VECTOR_NEG_SUB]]]);;

let LSPACE_APPROXIMATE_CONTINUOUS =  prove
 (`!f:real^M->real^N s p e.
        &1 <= p /\ measurable s /\ f IN lspace s p /\ &0 < e
        ==> ?g. g continuous_on (:real^M) /\
                g IN lspace s p /\
                lnorm s p (\x. f x - g x) < e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (REAL_ARITH `&1 <= p ==> &0 < p`)) THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `s:real^M->bool`; `p:real`; `e / &2`]
        LSPACE_APPROXIMATE_BOUNDED) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real^M->real^N` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BOUNDED_POS]) THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?k g. negligible k /\
          (!n. g n continuous_on (:real^M)) /\
          (!n x. x IN s ==> norm(g n x:real^N) <= norm(B % vec 1:real^N)) /\
          (!x. x IN (s DIFF k)  ==> ((\n. g n x) --> h x) sequentially)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(h:real^M->real^N) measurable_on s` MP_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[lspace; IN_ELIM_THM]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[measurable_on] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `k:real^M->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `g:num->real^M->real^N` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(\n x. lambda i. max (--B) (min B (((g n x):real^N)$i))):
                num->real^M->real^N` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      MP_TAC(ISPECL [`(:real^M)`; `(lambda i. B):real^N`]
                CONTINUOUS_ON_CONST) THEN
      REWRITE_TAC[IMP_IMP] THEN
      DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_ON_MIN) THEN
      MP_TAC(ISPECL [`(:real^M)`; `(lambda i. --B):real^N`]
                CONTINUOUS_ON_CONST) THEN
      REWRITE_TAC[IMP_IMP] THEN
      DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_ON_MAX) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      SIMP_TAC[FUN_EQ_THM; CART_EQ; LAMBDA_BETA];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NORM_LE_COMPONENTWISE THEN
      SIMP_TAC[LAMBDA_BETA; VEC_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REAL_ARITH_TAC;
      X_GEN_TAC `x:real^M` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[LIM_SEQUENTIALLY] THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `ee:real` THEN
      MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
      MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(NORM_ARITH
       `norm(c - a:real^N) <= norm(b - a)
        ==> dist(b,a) < ee ==> dist(c,a) < ee`) THEN
      MATCH_MP_TAC NORM_LE_COMPONENTWISE THEN
      SIMP_TAC[LAMBDA_BETA; VECTOR_SUB_COMPONENT] THEN
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP NORM_BOUND_COMPONENT_LE) THEN
      DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ((g:num->real^M->real^N) n) IN lspace s p` ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC(INST_TYPE [`:N`,`:P`] LSPACE_BOUNDED_MEASURABLE) THEN
    EXISTS_TAC `(\x. B % vec 1):real^M->real^N` THEN
    ASM_SIMP_TAC[LSPACE_CONST] THEN
    ONCE_REWRITE_TAC[GSYM MEASURABLE_ON_UNIV] THEN
    MATCH_MP_TAC(REWRITE_RULE[lebesgue_measurable; indicator]
        MEASURABLE_ON_RESTRICT) THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON; ETA_AX] THEN
    MATCH_MP_TAC INTEGRABLE_IMP_MEASURABLE THEN
    ASM_REWRITE_TAC[GSYM MEASURABLE_INTEGRABLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:num->real^M->real^N`; `h:real^M->real^N`;
    `(\x. B % vec 1):real^M->real^N`;
    `s:real^M->bool`; `p:real`; `k:real^M->bool`]
        LSPACE_DOMINATED_CONVERGENCE) THEN
  ASM_SIMP_TAC[LSPACE_CONST] THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (MP_TAC o SPEC `n:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  EXISTS_TAC `(g:num->real^M->real^N) n` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x. f x - (g:num->real^M->real^N) n x) =
    (\x. (f x - h x) + --(g n x - h x))`
  SUBST1_TAC THENL [SIMP_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LNORM_TRIANGLE o lhand o snd) THEN
  ASM_SIMP_TAC[LSPACE_SUB; ETA_AX; REAL_LT_IMP_LE; LSPACE_NEG] THEN
  MATCH_MP_TAC(REAL_ARITH
   `y < e / &2 /\ z < e / &2 ==> x <= y + z ==> x < e`) THEN
  ASM_SIMP_TAC[LNORM_NEG; REAL_ARITH `abs x < e ==> x < e`]);;

let LSPACE_APPROXIMATE_VECTOR_POLYNOMIAL_FUNCTION = prove
 (`!f:real^M->real^N s p e.
        &1 <= p /\ bounded s /\ measurable s /\ f IN lspace s p /\ &0 < e
        ==> ?g. vector_polynomial_function g /\
                g IN lspace s p /\
                lnorm s p (\x. f x - g x) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:real^M->real^N`; `s:real^M->bool`; `p:real`; `e / &2`]
        LSPACE_APPROXIMATE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; REAL_HALF] THEN
  X_GEN_TAC `g:real^M->real^N` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^M->real^N`; `closure s:real^M->bool`;
                 `e / &2 / (measure(s:real^M->bool) rpow (inv p) + &1)`]
        STONE_WEIERSTRASS_VECTOR_POLYNOMIAL_FUNCTION) THEN
  ASM_REWRITE_TAC[REAL_HALF; COMPACT_CLOSURE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[REAL_HALF] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < x + &1`) THEN
      ASM_SIMP_TAC[RPOW_POS_LE; MEASURE_POS_LE]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:real^M->real^N` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC LSPACE_BOUNDED_MEASURABLE_SIMPLE THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
                 MEASURABLE_IMP_LEBESGUE_MEASURABLE;
                 CONTINUOUS_ON_VECTOR_POLYNOMIAL_FUNCTION] THEN
    MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `IMAGE (h:real^M->real^N) (closure s)` THEN
    SIMP_TAC[IMAGE_SUBSET; CLOSURE_SUBSET] THEN
    MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN
    MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_VECTOR_POLYNOMIAL_FUNCTION; COMPACT_CLOSURE];
    DISCH_TAC] THEN
  TRANS_TAC REAL_LET_TRANS
   `lnorm s p (\x. (f:real^M->real^N) x - g x) +
    lnorm s p (\x. g x - h x)` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) LNORM_TRIANGLE o rand o snd) THEN
    ASM_SIMP_TAC[LSPACE_SUB; REAL_ARITH `&1 <= p ==> &0 <= p`] THEN
    REWRITE_TAC[VECTOR_ARITH `(f - g) + (g - h):real^N = f - h`];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `x < e / &2 ==> y <= e / &2 ==> x + y < e`))] THEN
  TRANS_TAC REAL_LE_TRANS
   `lnorm (s:real^M->bool) p
          (\x. lift(e / &2 / (measure s rpow inv p + &1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LNORM_MONO THEN EXISTS_TAC `{}:real^M->bool` THEN
    REWRITE_TAC[NEGLIGIBLE_EMPTY; DIFF_EMPTY] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LSPACE_SUB; LSPACE_CONST; REAL_ARITH `&1 <= p ==> &0 <= p`;
                 NORM_LIFT; REAL_ARITH `x < y ==> x <= abs y`;
                 REWRITE_RULE[SUBSET] CLOSURE_SUBSET];
    ASM_SIMP_TAC[LNORM_CONST; REAL_ARITH `&1 <= p ==> &0 < p`] THEN
    REWRITE_TAC[NORM_LIFT; REAL_ABS_DIV; REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[REAL_ARITH
      `&0 < e ==> x * abs e / &2 / y = (x * e / &2) / y`] THEN
    ASM (CONV_TAC o GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 4)
     [MEASURE_POS_LE; RPOW_POS_LE; REAL_LE_LDIV_EQ;
      REAL_ARITH `abs x = if &0 < x then x else --x`;
      REAL_ARITH `&0 <= x ==> &0 < x + &1`] THEN
    REWRITE_TAC[REAL_ARITH `m * e / &2 <= e / &2 * n <=> e * m <= e * n`] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN REAL_ARITH_TAC]);;

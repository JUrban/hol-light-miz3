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

let LSPACE_MAX = Miz3_inline.prove
 (`!s p k f:real^M->real^N g:real^M->real^N.
      f IN lspace s p /\ g IN lspace s p /\ &0 < p
      ==> ((\x. lambda i. max (f x$i) (g x$i)):real^M->real^N) IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:128:4:LSPACE_MAX:0", {miz|!s p (k :?1828358) f g.
    f IN (lspace s p :(real^M->real^N)->bool) /\
    g IN (lspace s p :(real^M->real^N)->bool) /\
    real_lt (real_of_num 0) p
    ==> (\x. lambda i. real_max (f x$i) (g x$i)) IN
        (lspace s p :(real^M->real^N)->bool) [1]
proof
  !p f g s.
      real_lt (real_of_num 0) p
      ==> (\(x :real^M).
               lift (vector_norm (g (x :real^M) :real^N) rpow p)) integrable_on
          s
      ==> g measurable_on s
      ==> (\(x :real^M).
               lift (vector_norm (f (x :real^M) :real^N) rpow p)) integrable_on
          s
      ==> f measurable_on s
      ==> (\(x :real^M).
               ((lambda i.
                     real_max ((f (x :real^M) :real^N)$i)
                     ((g (x :real^M) :real^N)$i)) :real^N)) measurable_on
          s [2]
  proof
    let p be real;
    let f g be real^M->real^N;
    let s be real^M->bool;
    assume real_lt (real_of_num 0) p [3];
    assume (\x. lift (vector_norm (g x) rpow p)) integrable_on s [4];
    assume g measurable_on s [5];
    assume (\x. lift (vector_norm (f x) rpow p)) integrable_on s [6];
    assume f measurable_on s [7];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [MEASURABLE_ON_MAX]),7,6,5,4,3;
  !f g p s.
      real_lt (real_of_num 0) p
      ==> (\(x :real^M).
               lift
               ((vector_norm :real^N->real) (g (x :real^M)) rpow p)) integrable_on
          s
      ==> g measurable_on s
      ==> (\(x :real^M).
               lift
               ((vector_norm :real^N->real) (f (x :real^M)) rpow p)) integrable_on
          s
      ==> f measurable_on s
      ==> (\(x :real^M).
               lift
               ((vector_norm :real^N->real)
                (lambda i.
                     real_max (f (x :real^M)$i) (g (x :real^M)$i)) rpow
                p)) integrable_on
          s [8]
  proof
    let f g be real^M->real^N;
    let p be real;
    let s be real^M->bool;
    assume real_lt (real_of_num 0) p [9];
    assume (\x. lift (vector_norm (g x) rpow p)) integrable_on s [10];
    assume g measurable_on s [11];
    assume (\x. lift (vector_norm (f x) rpow p)) integrable_on s [12];
    assume f measurable_on s [13];
    !x. x IN s ==> real_le (real_of_num 0) (vector_norm (f x) rpow p) [14]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMP_TAC [RPOW_POS_LE; NORM_POS_LE]),13,12,11,10,9;
    !x.
    x IN s
    ==> (!i.
       1 <= i
       ==> i <= dimindex (:1)
       ==> real_le (real_of_num 0) (lift (vector_norm (f x) rpow p)$i)) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP; DIMINDEX_1; FORALL_1; GSYM drop; LIFT_DROP]),13,12,11,10,9,14;
    !x i.
    x IN s /\ 1 <= i /\ i <= dimindex (:1)
    ==> real_le (real_of_num 0) (lift (vector_norm (f x) rpow p)$i) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),13,12,11,10,9,15;
    (!x i.
    x IN s /\ 1 <= i /\ i <= dimindex (:1)
    ==> real_le (real_of_num 0) ((\x. lift (vector_norm (f x) rpow p)) x$i)) /\
    (\x. lift (vector_norm (f x) rpow p)) integrable_on s [17]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),13,12,11,10,9,16;
    (\x. lift (vector_norm (f x) rpow p)) absolutely_integrable_on s [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE),13,12,11,10,9,17;
    !x. x IN s ==> real_le (real_of_num 0) (vector_norm (g x) rpow p) [19]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMP_TAC [RPOW_POS_LE; NORM_POS_LE]),13,12,11,10,9;
    !x.
    x IN s
    ==> (!i.
       1 <= i
       ==> i <= dimindex (:1)
       ==> real_le (real_of_num 0) (lift (vector_norm (g x) rpow p)$i)) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP; DIMINDEX_1; FORALL_1; GSYM drop; LIFT_DROP]),13,12,11,10,9,19;
    !x i.
    x IN s /\ 1 <= i /\ i <= dimindex (:1)
    ==> real_le (real_of_num 0) (lift (vector_norm (g x) rpow p)$i) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),13,12,11,10,9,20;
    (!x i.
    x IN s /\ 1 <= i /\ i <= dimindex (:1)
    ==> real_le (real_of_num 0) ((\x. lift (vector_norm (g x) rpow p)) x$i)) /\
    (\x. lift (vector_norm (g x) rpow p)) integrable_on s [22]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),13,12,11,10,9,21;
    (\x. lift (vector_norm (g x) rpow p)) absolutely_integrable_on s [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE),13,12,11,10,9,22;
    (\x. lift (vector_norm (f x) rpow p)) absolutely_integrable_on s /\
    (\x. lift (vector_norm (g x) rpow p)) absolutely_integrable_on s [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),13,12,11,10,9,18,23;
    (\x. lift (real_max (vector_norm (f x) rpow p) (vector_norm (g x) rpow p))) absolutely_integrable_on
    s [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MAX_1),13,12,11,10,9,24;
    (\x. lift (real_max (vector_norm (f x) rpow p) (vector_norm (g x) rpow p))) integrable_on
    s [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE),13,12,11,10,9,25;
    (\x.
    (real_of_num (dimindex (:N))) rpow p %
    lift (real_max (vector_norm (f x) rpow p) (vector_norm (g x) rpow p))) integrable_on
    s [27]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_CMUL),13,12,11,10,9,26;
    (\x.
    lift
    (real_mul ((real_of_num (dimindex (:N))) rpow p)
    (real_max (vector_norm (f x) rpow p) (vector_norm (g x) rpow p)))) integrable_on
    s [28]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIFT_CMUL]),13,12,11,10,9,27;
    !x.
    x IN s
    ==> real_le
    (vector_norm
    (lift
    ((vector_norm :real^N->real) (lambda i. real_max (f x$i) (g x$i)) rpow
    p)))
    (drop
    (lift
    (real_mul ((real_of_num (dimindex (:N))) rpow p)
    (real_max ((vector_norm :real^N->real) (f x) rpow p)
    ((vector_norm :real^N->real) (g x) rpow p))))) [29]
    proof
      let x be real^M;
      x IN s
      ==> real_le
          (vector_norm
          (lift
          ((vector_norm :real^N->real)
           (lambda i. real_max (f x$i) (g x$i)) rpow
           p)))
          (drop
          (lift
          (real_mul ((real_of_num (dimindex (:N))) rpow p)
          (real_max ((vector_norm :real^N->real) (f x) rpow p)
          ((vector_norm :real^N->real) (g x) rpow p))))) [30]
      proof
        assume x IN s [31];
        !x'.
            x' <= dimindex (:N)
            ==> 1 <= x'
            ==> real_le (real_abs (real_max (f x$x') (g x$x')))
                (real_max (vector_norm (f x)) (vector_norm (g x))) [32]
        proof
          let x' be num;
          assume x' <= dimindex (:N) [33];
          assume 1 <= x' [34];
          real_le (real_abs (f x$x')) (vector_norm (f x)) /\
          real_le (real_abs (g x$x')) (vector_norm (g x)) [35]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [COMPONENT_LE_NORM]),13,12,11,10,9,31,34,33;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "abs(x) <= y /\\ abs(x') <= y' ==> abs(max x x') <= max y y'"))),13,12,11,10,9,31,34,33,35;
        !x'.
            1 <= x' /\ x' <= dimindex (:N)
            ==> real_le (real_abs (real_max (f x$x') (g x$x')))
                (real_max (vector_norm (f x)) (vector_norm (g x))) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),13,12,11,10,9,31,32;
        FINITE (1..dimindex (:N)) /\
        (!x'.
             x' IN 1..dimindex (:N)
             ==> real_le
                 ((\i.
                       real_abs
                       (((lambda i. real_max (f x$i) (g x$i)) :real^N)$
                        i))
                 x')
                 (real_max (vector_norm (f x)) (vector_norm (g x)))) [37]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [FINITE_NUMSEG; IN_NUMSEG; LAMBDA_BETA])),13,12,11,10,9,31,36;
        real_le
        (sum (1..dimindex (:N))
        (\i.
             real_abs
             (((lambda i. real_max (f x$i) (g x$i)) :real^N)$i)))
        (real_mul (real_of_num (CARD (1..dimindex (:N))))
        (real_max (vector_norm (f x)) (vector_norm (g x)))) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_BOUND),13,12,11,10,9,31,37;
        real_le
        (sum (1..dimindex (:N))
        (\i.
             real_abs
             (((lambda i. real_max (f x$i) (g x$i)) :real^N)$i)))
        (real_mul (real_of_num (dimindex (:N)))
        (real_max (vector_norm (f x)) (vector_norm (g x)))) [39] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) RAND_CONV)
  [GSYM CARD_NUMSEG_1]),13,12,11,10,9,31,38;
        real_le
        (vector_norm ((lambda i. real_max (f x$i) (g x$i)) :real^N))
        (sum (1..dimindex (:N))
        (\i.
             real_abs
             (((lambda i. real_max (f x$i) (g x$i)) :real^N)$i)))
        ==> real_le
            (vector_norm
            ((lambda i. real_max (f x$i) (g x$i)) :real^N))
            (real_mul (real_of_num (dimindex (:N)))
            (real_max (vector_norm (f x)) (vector_norm (g x)))) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] REAL_LE_TRANS)),13,12,11,10,9,31,39;
        real_le
        ((vector_norm :real^N->real)
        (lambda i. real_max (f x$i) (g x$i)))
        (real_mul (real_of_num (dimindex (:N)))
        (real_max ((vector_norm :real^N->real) (f x))
        ((vector_norm :real^N->real) (g x)))) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH lhand NORM_LE_L1)) lhand) snd)),13,12,11,10,9,31,40;
        real_le (real_of_num 0)
        ((vector_norm :real^N->real)
        (lambda i. real_max (f x$i) (g x$i))) /\
        real_le
        ((vector_norm :real^N->real)
        (lambda i. real_max (f x$i) (g x$i)))
        (real_mul (real_of_num (dimindex (:N)))
        (real_max ((vector_norm :real^N->real) (f x))
        ((vector_norm :real^N->real) (g x)))) /\
        real_le (real_of_num 0) p [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_IMP_LE; NORM_POS_LE]),13,12,11,10,9,31,41;
        real_le
        ((vector_norm :real^N->real)
         (lambda i. real_max (f x$i) (g x$i)) rpow
         p)
        (real_mul (real_of_num (dimindex (:N)))
         (real_max ((vector_norm :real^N->real) (f x))
         ((vector_norm :real^N->real) (g x))) rpow
         p) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RPOW_LE2),13,12,11,10,9,31,42;
        real_le
        ((vector_norm :real^N->real)
         (lambda i. real_max (f x$i) (g x$i)) rpow
         p)
        (drop
        (lift
        (real_mul (real_of_num (dimindex (:N)))
         (real_max ((vector_norm :real^N->real) (f x))
         ((vector_norm :real^N->real) (g x))) rpow
         p))) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIFT_DROP]),13,12,11,10,9,31,43;
        real_le
        (vector_norm
        (lift
        ((vector_norm :real^N->real)
         (lambda i. real_max (f x$i) (g x$i)) rpow
         p)))
        (drop
        (lift
        (real_mul ((real_of_num (dimindex (:N))) rpow p)
        (real_max ((vector_norm :real^N->real) (f x))
         ((vector_norm :real^N->real) (g x)) rpow
         p)))) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM RPOW_MUL; NORM_LIFT; REAL_ABS_RPOW; REAL_ABS_NORM]),13,12,11,10,9,31,44;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_MAX_RPOW; NORM_POS_LE; REAL_LT_IMP_LE]),13,12,11,10,9,31,45;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),13,12,11,10,9,30;
    (\x.
    lift
    (real_mul ((real_of_num (dimindex (:N))) rpow p)
    (real_max ((vector_norm :real^N->real) (f x) rpow p)
    ((vector_norm :real^N->real) (g x) rpow p)))) integrable_on
    s /\
    (!x.
    x IN s
    ==> real_le
    (vector_norm
    (lift
    ((vector_norm :real^N->real) (lambda i. real_max (f x$i) (g x$i)) rpow
    p)))
    (drop
    (lift
    (real_mul ((real_of_num (dimindex (:N))) rpow p)
    (real_max ((vector_norm :real^N->real) (f x) rpow p)
    ((vector_norm :real^N->real) (g x) rpow p)))))) [46]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),13,12,11,10,9,28,29;
    (\x.
    lift
    ((vector_norm :real^N->real) (lambda i. real_max (f x$i) (g x$i)) rpow
    p)) measurable_on
    s /\
    (\x.
    lift
    (real_mul ((real_of_num (dimindex (:N))) rpow p)
    (real_max ((vector_norm :real^N->real) (f x) rpow p)
    ((vector_norm :real^N->real) (g x) rpow p)))) integrable_on
    s /\
    (!x.
    x IN s
    ==> real_le
    (vector_norm
    ((\x.
         lift
         ((vector_norm :real^N->real)
          (lambda i. real_max (f x$i) (g x$i)) rpow
          p))
    x))
    (drop
    ((\x.
         lift
         (real_mul ((real_of_num (dimindex (:N))) rpow p)
         (real_max ((vector_norm :real^N->real) (f x) rpow p)
         ((vector_norm :real^N->real) (g x) rpow p))))
    x))) [47]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MEASURABLE_ON_LIFT_RPOW; MEASURABLE_ON_NORM; MEASURABLE_ON_MAX])),13,12,11,10,9,46;
    ?g'.
    (\x.
    lift
    ((vector_norm :real^N->real) (lambda i. real_max (f x$i) (g x$i)) rpow
    p)) measurable_on
    s /\
    g' integrable_on s /\
    (!x.
    x IN s
    ==> real_le
       (vector_norm
       ((\x.
             lift
             ((vector_norm :real^N->real)
              (lambda i. real_max (f x$i) (g x$i)) rpow
              p))
       x))
       (drop (g' x))) [48]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x. lift(&(dimindex(:N)) rpow p *\n             max (norm((f:real^M->real^N) x) rpow p)\n                 (norm((g:real^M->real^N) x) rpow p))"))),13,12,11,10,9,47;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE),13,12,11,10,9,48;
  !s p f g.
      (f measurable_on s /\
       (\(x :real^M).
            lift (vector_norm (f (x :real^M) :real^N) rpow p)) integrable_on
       s) /\
      (g measurable_on s /\
       (\(x :real^M).
            lift (vector_norm (g (x :real^M) :real^N) rpow p)) integrable_on
       s) /\
      real_lt (real_of_num 0) p
      ==> (\(x :real^M).
               ((lambda i.
                     real_max ((f (x :real^M) :real^N)$i)
                     ((g (x :real^M) :real^N)$i)) :real^N)) measurable_on
          s /\
          (\(x :real^M).
               lift
               (vector_norm
                ((lambda i.
                      real_max ((f (x :real^M) :real^N)$i)
                      ((g (x :real^M) :real^N)$i)) :real^N) rpow
                p)) integrable_on
          s [49] by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [lspace; IN_ELIM_THM]),49;
|miz}));;

let LSPACE_MIN = Miz3_inline.prove
 (`!s p k f:real^M->real^N g:real^M->real^N.
      f IN lspace s p /\ g IN lspace s p /\ &0 < p
      ==> ((\x. lambda i. min (f x$i) (g x$i)):real^M->real^N) IN lspace s p`,
  ("@binding:Multivariate/lpspaces.ml:165:4:LSPACE_MIN:0", {miz|!s p (k :?1828489) f g.
    f IN (lspace s p :(real^M->real^N)->bool) /\
    g IN (lspace s p :(real^M->real^N)->bool) /\
    real_lt (real_of_num 0) p
    ==> (\x. lambda i. real_min (f x$i) (g x$i)) IN
        (lspace s p :(real^M->real^N)->bool) [1]
proof
  !p f g s.
      real_lt (real_of_num 0) p
      ==> (\(x :real^M).
               lift (vector_norm (g (x :real^M) :real^N) rpow p)) integrable_on
          s
      ==> g measurable_on s
      ==> (\(x :real^M).
               lift (vector_norm (f (x :real^M) :real^N) rpow p)) integrable_on
          s
      ==> f measurable_on s
      ==> (\(x :real^M).
               ((lambda i.
                     real_min ((f (x :real^M) :real^N)$i)
                     ((g (x :real^M) :real^N)$i)) :real^N)) measurable_on
          s [2]
  proof
    let p be real;
    let f g be real^M->real^N;
    let s be real^M->bool;
    assume real_lt (real_of_num 0) p [3];
    assume (\x. lift (vector_norm (g x) rpow p)) integrable_on s [4];
    assume g measurable_on s [5];
    assume (\x. lift (vector_norm (f x) rpow p)) integrable_on s [6];
    assume f measurable_on s [7];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [MEASURABLE_ON_MIN]),7,6,5,4,3;
  !f g p s.
      real_lt (real_of_num 0) p
      ==> (\(x :real^M).
               lift
               ((vector_norm :real^N->real) (g (x :real^M)) rpow p)) integrable_on
          s
      ==> g measurable_on s
      ==> (\(x :real^M).
               lift
               ((vector_norm :real^N->real) (f (x :real^M)) rpow p)) integrable_on
          s
      ==> f measurable_on s
      ==> (\(x :real^M).
               lift
               ((vector_norm :real^N->real)
                (lambda i.
                     real_min (f (x :real^M)$i) (g (x :real^M)$i)) rpow
                p)) integrable_on
          s [8]
  proof
    let f g be real^M->real^N;
    let p be real;
    let s be real^M->bool;
    assume real_lt (real_of_num 0) p [9];
    assume (\x. lift (vector_norm (g x) rpow p)) integrable_on s [10];
    assume g measurable_on s [11];
    assume (\x. lift (vector_norm (f x) rpow p)) integrable_on s [12];
    assume f measurable_on s [13];
    !x. x IN s ==> real_le (real_of_num 0) (vector_norm (f x) rpow p) [14]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMP_TAC [RPOW_POS_LE; NORM_POS_LE]),13,12,11,10,9;
    !x.
    x IN s
    ==> (!i.
       1 <= i
       ==> i <= dimindex (:1)
       ==> real_le (real_of_num 0) (lift (vector_norm (f x) rpow p)$i)) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP; DIMINDEX_1; FORALL_1; GSYM drop; LIFT_DROP]),13,12,11,10,9,14;
    !x i.
    x IN s /\ 1 <= i /\ i <= dimindex (:1)
    ==> real_le (real_of_num 0) (lift (vector_norm (f x) rpow p)$i) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),13,12,11,10,9,15;
    (!x i.
    x IN s /\ 1 <= i /\ i <= dimindex (:1)
    ==> real_le (real_of_num 0) ((\x. lift (vector_norm (f x) rpow p)) x$i)) /\
    (\x. lift (vector_norm (f x) rpow p)) integrable_on s [17]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),13,12,11,10,9,16;
    (\x. lift (vector_norm (f x) rpow p)) absolutely_integrable_on s [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE),13,12,11,10,9,17;
    !x. x IN s ==> real_le (real_of_num 0) (vector_norm (g x) rpow p) [19]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMP_TAC [RPOW_POS_LE; NORM_POS_LE]),13,12,11,10,9;
    !x.
    x IN s
    ==> (!i.
       1 <= i
       ==> i <= dimindex (:1)
       ==> real_le (real_of_num 0) (lift (vector_norm (g x) rpow p)$i)) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP; DIMINDEX_1; FORALL_1; GSYM drop; LIFT_DROP]),13,12,11,10,9,19;
    !x i.
    x IN s /\ 1 <= i /\ i <= dimindex (:1)
    ==> real_le (real_of_num 0) (lift (vector_norm (g x) rpow p)$i) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),13,12,11,10,9,20;
    (!x i.
    x IN s /\ 1 <= i /\ i <= dimindex (:1)
    ==> real_le (real_of_num 0) ((\x. lift (vector_norm (g x) rpow p)) x$i)) /\
    (\x. lift (vector_norm (g x) rpow p)) integrable_on s [22]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),13,12,11,10,9,21;
    (\x. lift (vector_norm (g x) rpow p)) absolutely_integrable_on s [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE),13,12,11,10,9,22;
    (\x. lift (vector_norm (f x) rpow p)) absolutely_integrable_on s /\
    (\x. lift (vector_norm (g x) rpow p)) absolutely_integrable_on s [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),13,12,11,10,9,18,23;
    (\x. lift (real_max (vector_norm (f x) rpow p) (vector_norm (g x) rpow p))) absolutely_integrable_on
    s [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MAX_1),13,12,11,10,9,24;
    (\x. lift (real_max (vector_norm (f x) rpow p) (vector_norm (g x) rpow p))) integrable_on
    s [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE),13,12,11,10,9,25;
    (\x.
    (real_of_num (dimindex (:N))) rpow p %
    lift (real_max (vector_norm (f x) rpow p) (vector_norm (g x) rpow p))) integrable_on
    s [27]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_CMUL),13,12,11,10,9,26;
    (\x.
    lift
    (real_mul ((real_of_num (dimindex (:N))) rpow p)
    (real_max (vector_norm (f x) rpow p) (vector_norm (g x) rpow p)))) integrable_on
    s [28]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIFT_CMUL]),13,12,11,10,9,27;
    !x.
    x IN s
    ==> real_le
    (vector_norm
    (lift
    ((vector_norm :real^N->real) (lambda i. real_min (f x$i) (g x$i)) rpow
    p)))
    (drop
    (lift
    (real_mul ((real_of_num (dimindex (:N))) rpow p)
    (real_max ((vector_norm :real^N->real) (f x) rpow p)
    ((vector_norm :real^N->real) (g x) rpow p))))) [29]
    proof
      let x be real^M;
      x IN s
      ==> real_le
          (vector_norm
          (lift
          ((vector_norm :real^N->real)
           (lambda i. real_min (f x$i) (g x$i)) rpow
           p)))
          (drop
          (lift
          (real_mul ((real_of_num (dimindex (:N))) rpow p)
          (real_max ((vector_norm :real^N->real) (f x) rpow p)
          ((vector_norm :real^N->real) (g x) rpow p))))) [30]
      proof
        assume x IN s [31];
        !x'.
            x' <= dimindex (:N)
            ==> 1 <= x'
            ==> real_le (real_abs (real_min (f x$x') (g x$x')))
                (real_max (vector_norm (f x)) (vector_norm (g x))) [32]
        proof
          let x' be num;
          assume x' <= dimindex (:N) [33];
          assume 1 <= x' [34];
          real_le (real_abs (f x$x')) (vector_norm (f x)) /\
          real_le (real_abs (g x$x')) (vector_norm (g x)) [35]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [COMPONENT_LE_NORM]),13,12,11,10,9,31,34,33;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "abs(x) <= y /\\ abs(x') <= y' ==> abs(min x x') <= max y y'"))),13,12,11,10,9,31,34,33,35;
        !x'.
            1 <= x' /\ x' <= dimindex (:N)
            ==> real_le (real_abs (real_min (f x$x') (g x$x')))
                (real_max (vector_norm (f x)) (vector_norm (g x))) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),13,12,11,10,9,31,32;
        FINITE (1..dimindex (:N)) /\
        (!x'.
             x' IN 1..dimindex (:N)
             ==> real_le
                 ((\i.
                       real_abs
                       (((lambda i. real_min (f x$i) (g x$i)) :real^N)$
                        i))
                 x')
                 (real_max (vector_norm (f x)) (vector_norm (g x)))) [37]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [FINITE_NUMSEG; IN_NUMSEG; LAMBDA_BETA])),13,12,11,10,9,31,36;
        real_le
        (sum (1..dimindex (:N))
        (\i.
             real_abs
             (((lambda i. real_min (f x$i) (g x$i)) :real^N)$i)))
        (real_mul (real_of_num (CARD (1..dimindex (:N))))
        (real_max (vector_norm (f x)) (vector_norm (g x)))) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_BOUND),13,12,11,10,9,31,37;
        real_le
        (sum (1..dimindex (:N))
        (\i.
             real_abs
             (((lambda i. real_min (f x$i) (g x$i)) :real^N)$i)))
        (real_mul (real_of_num (dimindex (:N)))
        (real_max (vector_norm (f x)) (vector_norm (g x)))) [39] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) RAND_CONV)
  [GSYM CARD_NUMSEG_1]),13,12,11,10,9,31,38;
        real_le
        (vector_norm ((lambda i. real_min (f x$i) (g x$i)) :real^N))
        (sum (1..dimindex (:N))
        (\i.
             real_abs
             (((lambda i. real_min (f x$i) (g x$i)) :real^N)$i)))
        ==> real_le
            (vector_norm
            ((lambda i. real_min (f x$i) (g x$i)) :real^N))
            (real_mul (real_of_num (dimindex (:N)))
            (real_max (vector_norm (f x)) (vector_norm (g x)))) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] REAL_LE_TRANS)),13,12,11,10,9,31,39;
        real_le
        ((vector_norm :real^N->real)
        (lambda i. real_min (f x$i) (g x$i)))
        (real_mul (real_of_num (dimindex (:N)))
        (real_max ((vector_norm :real^N->real) (f x))
        ((vector_norm :real^N->real) (g x)))) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH lhand NORM_LE_L1)) lhand) snd)),13,12,11,10,9,31,40;
        real_le (real_of_num 0)
        ((vector_norm :real^N->real)
        (lambda i. real_min (f x$i) (g x$i))) /\
        real_le
        ((vector_norm :real^N->real)
        (lambda i. real_min (f x$i) (g x$i)))
        (real_mul (real_of_num (dimindex (:N)))
        (real_max ((vector_norm :real^N->real) (f x))
        ((vector_norm :real^N->real) (g x)))) /\
        real_le (real_of_num 0) p [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_IMP_LE; NORM_POS_LE]),13,12,11,10,9,31,41;
        real_le
        ((vector_norm :real^N->real)
         (lambda i. real_min (f x$i) (g x$i)) rpow
         p)
        (real_mul (real_of_num (dimindex (:N)))
         (real_max ((vector_norm :real^N->real) (f x))
         ((vector_norm :real^N->real) (g x))) rpow
         p) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RPOW_LE2),13,12,11,10,9,31,42;
        real_le
        ((vector_norm :real^N->real)
         (lambda i. real_min (f x$i) (g x$i)) rpow
         p)
        (drop
        (lift
        (real_mul (real_of_num (dimindex (:N)))
         (real_max ((vector_norm :real^N->real) (f x))
         ((vector_norm :real^N->real) (g x))) rpow
         p))) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIFT_DROP]),13,12,11,10,9,31,43;
        real_le
        (vector_norm
        (lift
        ((vector_norm :real^N->real)
         (lambda i. real_min (f x$i) (g x$i)) rpow
         p)))
        (drop
        (lift
        (real_mul ((real_of_num (dimindex (:N))) rpow p)
        (real_max ((vector_norm :real^N->real) (f x))
         ((vector_norm :real^N->real) (g x)) rpow
         p)))) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM RPOW_MUL; NORM_LIFT; REAL_ABS_RPOW; REAL_ABS_NORM]),13,12,11,10,9,31,44;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_MAX_RPOW; NORM_POS_LE; REAL_LT_IMP_LE]),13,12,11,10,9,31,45;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),13,12,11,10,9,30;
    (\x.
    lift
    (real_mul ((real_of_num (dimindex (:N))) rpow p)
    (real_max ((vector_norm :real^N->real) (f x) rpow p)
    ((vector_norm :real^N->real) (g x) rpow p)))) integrable_on
    s /\
    (!x.
    x IN s
    ==> real_le
    (vector_norm
    (lift
    ((vector_norm :real^N->real) (lambda i. real_min (f x$i) (g x$i)) rpow
    p)))
    (drop
    (lift
    (real_mul ((real_of_num (dimindex (:N))) rpow p)
    (real_max ((vector_norm :real^N->real) (f x) rpow p)
    ((vector_norm :real^N->real) (g x) rpow p)))))) [46]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),13,12,11,10,9,28,29;
    (\x.
    lift
    ((vector_norm :real^N->real) (lambda i. real_min (f x$i) (g x$i)) rpow
    p)) measurable_on
    s /\
    (\x.
    lift
    (real_mul ((real_of_num (dimindex (:N))) rpow p)
    (real_max ((vector_norm :real^N->real) (f x) rpow p)
    ((vector_norm :real^N->real) (g x) rpow p)))) integrable_on
    s /\
    (!x.
    x IN s
    ==> real_le
    (vector_norm
    ((\x.
         lift
         ((vector_norm :real^N->real)
          (lambda i. real_min (f x$i) (g x$i)) rpow
          p))
    x))
    (drop
    ((\x.
         lift
         (real_mul ((real_of_num (dimindex (:N))) rpow p)
         (real_max ((vector_norm :real^N->real) (f x) rpow p)
         ((vector_norm :real^N->real) (g x) rpow p))))
    x))) [47]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MEASURABLE_ON_LIFT_RPOW; MEASURABLE_ON_NORM; MEASURABLE_ON_MIN])),13,12,11,10,9,46;
    ?g'.
    (\x.
    lift
    ((vector_norm :real^N->real) (lambda i. real_min (f x$i) (g x$i)) rpow
    p)) measurable_on
    s /\
    g' integrable_on s /\
    (!x.
    x IN s
    ==> real_le
       (vector_norm
       ((\x.
             lift
             ((vector_norm :real^N->real)
              (lambda i. real_min (f x$i) (g x$i)) rpow
              p))
       x))
       (drop (g' x))) [48]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x. lift(&(dimindex(:N)) rpow p *\n             max (norm((f:real^M->real^N) x) rpow p)\n                 (norm((g:real^M->real^N) x) rpow p))"))),13,12,11,10,9,47;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE),13,12,11,10,9,48;
  !s p f g.
      (f measurable_on s /\
       (\(x :real^M).
            lift (vector_norm (f (x :real^M) :real^N) rpow p)) integrable_on
       s) /\
      (g measurable_on s /\
       (\(x :real^M).
            lift (vector_norm (g (x :real^M) :real^N) rpow p)) integrable_on
       s) /\
      real_lt (real_of_num 0) p
      ==> (\(x :real^M).
               ((lambda i.
                     real_min ((f (x :real^M) :real^N)$i)
                     ((g (x :real^M) :real^N)$i)) :real^N)) measurable_on
          s /\
          (\(x :real^M).
               lift
               (vector_norm
                ((lambda i.
                      real_min ((f (x :real^M) :real^N)$i)
                      ((g (x :real^M) :real^N)$i)) :real^N) rpow
                p)) integrable_on
          s [49] by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [lspace; IN_ELIM_THM]),49;
|miz}));;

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

let LNORM_TRIANGLE = Miz3_inline.prove
 (`!s p f:real^M->real^N g:real^M->real^N.
        f IN lspace s p /\ g IN lspace s p /\ &1 <= p
        ==> lnorm s p (\x. f x + g x) <= lnorm s p f + lnorm s p g`,
  ("@binding:Multivariate/lpspaces.ml:459:4:LNORM_TRIANGLE:0", {miz|!s p (f:real^M->real^N) g. (f IN lspace s p /\ g IN lspace s p /\ &1 <= p
==> lnorm s p (\x. f x + g x) <= lnorm s p f + lnorm s p g)
proof
  let s be real^M->bool;
  let p be real;
  let f g be real^M->real^N;
  assume f IN lspace s p /\ g IN lspace s p /\ &1 <= p [hyp];
  f IN lspace s p [part] by MESON_TAC, hyp;
  g IN lspace s p [part2] by MESON_TAC, hyp;
  &1 <= p [part3] by MESON_TAC, hyp;
  cases;
  suppose p = &1 [case_hyp];
    now [sufficient]
      assume f IN lspace s (&1) [hyp2];
      assume g IN lspace s (&1) [hyp3];
      assume &1 <= &1 [hyp4];
      thus lnorm s (&1) (\x. f x + g x) <= lnorm s (&1) f + lnorm s (&1) g
      proof
        now [sufficient9]
          assume f measurable_on s /\ (\x. lift (norm (f x) rpow &1)) integrable_on s [hyp5];
          assume g measurable_on s /\ (\x. lift (norm (g x) rpow &1)) integrable_on s [hyp6];
          thus f measurable_on s /\ g measurable_on s by ASM_REWRITE_TAC [], hyp5, hyp6;
        end;
        f measurable_on s /\ g measurable_on s [sufficient8] by RULE_ASSUM_TAC (REWRITE_RULE [lspace; IN_ELIM_THM]), hyp2, hyp3, hyp4, sufficient9;
        (\x. f x + g x) measurable_on s [sufficient7] by MATCH_MP_TAC MEASURABLE_ON_ADD, sufficient8;
        (\x. lift (norm (f x + g x))) measurable_on s [sufficient6] by MATCH_MP_TAC MEASURABLE_ON_NORM, sufficient7;
        (\x. lift (norm (f x + g x))) measurable_on s /\
        (forall x.
             x IN s
             ==> &0 <= norm (f x + g x) /\
                 norm (f x + g x) <= norm (f x) + norm (g x)) [sufficient5] by REWRITE_TAC [NORM_POS_LE; NORM_TRIANGLE], sufficient6;
        (\x. lift (norm (f x + g x) rpow &1)) measurable_on s /\
        (forall x.
             x IN s
             ==> &0 <= drop (lift (norm (f x + g x) rpow &1)) /\
                 drop (lift (norm (f x + g x) rpow &1)) <=
                 drop (lift (norm (f x) rpow &1) + lift (norm (g x) rpow &1))) [sufficient4] by REWRITE_TAC [RPOW_POW; REAL_POW_1; LIFT_DROP; DROP_ADD], sufficient5;
        (\x. lift (norm (f x + g x) rpow &1)) measurable_on s /\
        (\x. lift (norm (f x) rpow &1) + lift (norm (g x) rpow &1)) integrable_on
        s /\
        (forall x.
             x IN s
             ==> &0 <= drop ((\x. lift (norm (f x + g x) rpow &1)) x) /\
                 drop ((\x. lift (norm (f x + g x) rpow &1)) x) <=
                 drop
                 ((\x. lift (norm (f x) rpow &1) + lift (norm (g x) rpow &1))
                 x)) [sufficient3] by ASM_SIMP_TAC [LSPACE_IMP_INTEGRABLE; INTEGRABLE_ADD], hyp2, hyp3, hyp4, sufficient4;
        drop (integral s (\x. lift (norm (f x + g x) rpow &1))) <=
        drop
        (integral s
        (\x. lift (norm (f x) rpow &1) + lift (norm (g x) rpow &1))) [sufficient2] by MATCH_MP_TAC INTEGRAL_DROP_LE_MEASURABLE, sufficient3;
      qed by ASM_SIMP_TAC
        [lnorm;
        MESON [RPOW_POW; REAL_POW_1; REAL_INV_1]
          `x rpow (inv(&1)) = x`;
        GSYM DROP_ADD;
        GSYM INTEGRAL_ADD;
        LSPACE_IMP_INTEGRABLE], hyp2, hyp3, hyp4, sufficient2;
    end;
  qed by FIRST_X_ASSUM SUBST_ALL_TAC, part, part2, part3, case_hyp, sufficient;
  suppose ~(p = &1) [case_hyp2];
    &1 < p [fact] by ASM_REAL_ARITH_TAC, part3, case_hyp2;
    &0 <= lnorm s p (\x. f x + g x) [first] by ASM_SIMP_TAC
      [LNORM_POS_LE; LSPACE_ADD; REAL_ARITH `&1 <= p ==> &0 <= p`], part, part2, part3;
    &0 <= lnorm s p (\x. f x + g x)
    ==> lnorm s p (\x. f x + g x) <= lnorm s p f + lnorm s p g [second]
    proof
      now [first2]
        assume lnorm s p (\x. f x + g x) = &0 [hyp7];
        thus lnorm s p (\x. f x + g x) <= lnorm s p f + lnorm s p g by ASM_SIMP_TAC [LNORM_POS_LE; REAL_LE_ADD], part, part2, part3, case_hyp2, fact, hyp7;
      end;
      now [second2]
        assume &0 < lnorm s p (\x. f x + g x) [hyp8];
        thus lnorm s p (\x. f x + g x) <= lnorm s p f + lnorm s p g
        proof
          exists x.
              &0 < x /\
              x * lnorm s p (\x. f x + g x) <= x * (lnorm s p f + lnorm s p g) [sufficient11]
          proof
            take lnorm s p (\x. f x + g x) rpow (p - &1);
            (\x. lift (norm (f x + g x) rpow (p - &1))) IN lspace s (p / (p - &1)) /\
            ((\x.
                  lift
                  (norm (lift (norm (f x))) *
                   norm (lift (norm (f x + g x) rpow (p - &1))))) integrable_on
             s /\
             drop
             (integral s
             (\x.
                  lift
                  (norm (lift (norm (f x))) *
                   norm (lift (norm (f x + g x) rpow (p - &1)))))) <=
             lnorm s p (\x. lift (norm (f x))) *
             lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1)))
             ==> (\x.
                      lift
                      (norm (lift (norm (g x))) *
                       norm (lift (norm (f x + g x) rpow (p - &1))))) integrable_on
                 s /\
                 drop
                 (integral s
                 (\x.
                      lift
                      (norm (lift (norm (g x))) *
                       norm (lift (norm (f x + g x) rpow (p - &1)))))) <=
                 lnorm s p (\x. lift (norm (g x))) *
                 lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1)))
             ==> drop
                 (integral s
                 (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))) <=
                 lnorm s p (\x. f x + g x) rpow (p - &1) *
                 (lnorm s p f + lnorm s p g)) [sufficient22]
            proof
              thus (\x. lift (norm (f x + g x) rpow (p - &1))) IN lspace s (p / (p - &1))
              proof
                (\x. lift (norm (f x + g x))) measurable_on s /\ &0 < p - &1 [sufficient44]
                proof
                  thus (\x. lift (norm (f x + g x))) measurable_on s
                  proof
                    (\x. f x + g x) IN lspace s p [first4] by ASM_SIMP_TAC [LSPACE_ADD; REAL_ARITH `&1 < p ==> &0 <= p`], part, part2, part3, case_hyp2, fact, hyp8;
                    (\x. f x + g x) IN lspace s p
                    ==> (\x. lift (norm (f x + g x))) measurable_on s [second4] by SIMP_TAC [lspace; IN_ELIM_THM; MEASURABLE_ON_NORM];
                  qed by SUBGOAL_THEN `((\x. f x + g x):real^M->real^N) IN lspace s p`
                    MP_TAC, part, part2, part3, case_hyp2, fact, hyp8, first4, second4;
                  thus &0 < p - &1 by ASM_REAL_ARITH_TAC, part, part2, part3, case_hyp2, fact, hyp8;
                end;
                (\x. lift (norm (f x + g x) rpow (p - &1))) measurable_on s [sufficient43] by MATCH_MP_TAC MEASURABLE_ON_LIFT_RPOW, sufficient44;
                (\x. lift (norm (f x + g x) rpow (p - &1))) measurable_on s /\
                (\x. lift (norm (f x + g x) rpow p)) integrable_on s [sufficient42] by ASM_SIMP_TAC
                  [LSPACE_IMP_INTEGRABLE;
                  LSPACE_ADD;
                  REAL_ARITH `&1 < p ==> &0 <= p`], part, part2, part3, case_hyp2, fact, hyp8, sufficient43;
                (\x. lift (norm (f x + g x) rpow (p - &1))) measurable_on s /\
                (\x. lift (norm (f x + g x) rpow ((p - &1) * p / (p - &1)))) integrable_on
                s [sufficient41] by ASM_SIMP_TAC
                  [REAL_FIELD `&1 < p ==> (p - &1) * p / (p - &1) = p`], part, part2, part3, case_hyp2, fact, hyp8, sufficient42;
              qed by SIMP_TAC
                [lspace;
                IN_ELIM_THM;
                NORM_LIFT;
                REAL_ABS_NORM;
                REAL_ABS_RPOW;
                RPOW_RPOW;
                NORM_POS_LE], part, part2, part3, case_hyp2, fact, hyp8, sufficient41;
              thus (\x.
                   lift
                   (norm (lift (norm (f x))) *
                    norm (lift (norm (f x + g x) rpow (p - &1))))) integrable_on
              s /\
              drop
              (integral s
              (\x.
                   lift
                   (norm (lift (norm (f x))) *
                    norm (lift (norm (f x + g x) rpow (p - &1)))))) <=
              lnorm s p (\x. lift (norm (f x))) *
              lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1)))
              ==> (\x.
                       lift
                       (norm (lift (norm (g x))) *
                        norm (lift (norm (f x + g x) rpow (p - &1))))) integrable_on
                  s /\
                  drop
                  (integral s
                  (\x.
                       lift
                       (norm (lift (norm (g x))) *
                        norm (lift (norm (f x + g x) rpow (p - &1)))))) <=
                  lnorm s p (\x. lift (norm (g x))) *
                  lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1)))
              ==> drop
                  (integral s
                  (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))) <=
                  lnorm s p (\x. f x + g x) rpow (p - &1) *
                  (lnorm s p f + lnorm s p g)
              proof
                (\x. lift (norm (f x) * norm (f x + g x) rpow (p - &1))) integrable_on
                s /\
                (\x. lift (norm (g x) * norm (f x + g x) rpow (p - &1))) integrable_on
                s
                ==> drop
                    (integral s
                    (\x. lift (norm (f x) * norm (f x + g x) rpow (p - &1)))) <=
                    lnorm s p f *
                    lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1))) /\
                    drop
                    (integral s
                    (\x. lift (norm (g x) * norm (f x + g x) rpow (p - &1)))) <=
                    lnorm s p g *
                    lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1)))
                ==> drop
                    (integral s
                    (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))) <=
                    lnorm s p (\x. f x + g x) rpow (p - &1) *
                    (lnorm s p f + lnorm s p g) [sufficient24]
                proof
                  assume (\x. lift (norm (f x) * norm (f x + g x) rpow (p - &1))) integrable_on
                  s /\
                  (\x. lift (norm (g x) * norm (f x + g x) rpow (p - &1))) integrable_on
                  s [hyp9];
                  (\x. lift (norm (f x) * norm (f x + g x) rpow (p - &1))) integrable_on
                  s [part4] by MESON_TAC, hyp9;
                  (\x. lift (norm (g x) * norm (f x + g x) rpow (p - &1))) integrable_on
                  s [part5] by MESON_TAC, hyp9;
                  lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1))) =
                  lnorm s p (\x. f x + g x) rpow (p - &1) [first3]
                  proof
                    (\x. lift (norm (f x + g x) rpow p)) integrable_on s /\
                    (forall x.
                         x IN s ==> &0 <= drop ((\x. lift (norm (f x + g x) rpow p)) x)) [sufficient34] by ASM_SIMP_TAC
                      [LIFT_DROP;
                      RPOW_POS_LE;
                      NORM_POS_LE;
                      LSPACE_IMP_INTEGRABLE;
                      LSPACE_ADD;
                      REAL_ARITH `&1 < p ==> &0 <= p`], part, part2, part3, case_hyp2, fact, hyp8, part4, part5;
                    &0 <= drop (integral s (\x. lift (norm (f x + g x) rpow p))) [sufficient33] by MATCH_MP_TAC INTEGRAL_DROP_POS, sufficient34;
                    drop (integral s (\x. lift (norm (f x + g x) rpow p))) rpow
                    (inv p * (p - &1)) =
                    drop (integral s (\x. lift (norm (f x + g x) rpow p))) rpow
                    inv p rpow
                    (p - &1) [sufficient32] by MATCH_MP_TAC (GSYM RPOW_RPOW), sufficient33;
                    drop (integral s (\x. lift (norm (f x + g x) rpow p))) rpow
                    ((p - &1) * inv p) =
                    drop (integral s (\x. lift (norm (f x + g x) rpow p))) rpow
                    inv p rpow
                    (p - &1) [sufficient31] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient32;
                    drop (integral s (\x. lift (norm (f x + g x) rpow p))) rpow
                    ((p - &1) / p) =
                    drop (integral s (\x. lift (norm (f x + g x) rpow p))) rpow
                    inv p rpow
                    (p - &1) [sufficient30] by REWRITE_TAC [real_div], sufficient31;
                    drop (integral s (\x. lift (norm (f x + g x) rpow p))) rpow
                    inv (p / (p - &1)) =
                    drop (integral s (\x. lift (norm (f x + g x) rpow p))) rpow
                    inv p rpow
                    (p - &1) [sufficient29] by REWRITE_TAC [REAL_INV_DIV], sufficient30;
                    drop
                    (integral s
                    (\x. lift (norm (f x + g x) rpow ((p - &1) * p / (p - &1))))) rpow
                    inv (p / (p - &1)) =
                    drop (integral s (\x. lift (norm (f x + g x) rpow p))) rpow
                    inv p rpow
                    (p - &1) [sufficient28] by ASM_SIMP_TAC
                      [REAL_FIELD `&1 < p ==> (p - &1) * p / (p - &1) = p`], part, part2, part3, case_hyp2, fact, hyp8, part4, part5, sufficient29;
                    drop
                    (integral s
                    (\x.
                         lift
                         (norm (lift (norm (f x + g x) rpow (p - &1))) rpow (p / (p - &1))))) rpow
                    inv (p / (p - &1)) =
                    drop (integral s (\x. lift (norm (f x + g x) rpow p))) rpow
                    inv p rpow
                    (p - &1) [sufficient27] by ASM_SIMP_TAC
                      [RPOW_RPOW;
                      INTEGRAL_DROP_POS;
                      LIFT_DROP;
                      NORM_POS_LE;
                      NORM_LIFT;
                      REAL_ABS_NORM;
                      REAL_ABS_RPOW], part, part2, part3, case_hyp2, fact, hyp8, part4, part5, sufficient28;
                  qed by REWRITE_TAC [lnorm], sufficient27;
                  drop
                  (integral s
                  (\x.
                       lift (norm (f x) * norm (f x + g x) rpow (p - &1)) +
                       lift (norm (g x) * norm (f x + g x) rpow (p - &1)))) <=
                  lnorm s p f * lnorm s p (\x. f x + g x) rpow (p - &1) +
                  lnorm s p g * lnorm s p (\x. f x + g x) rpow (p - &1)
                  ==> drop
                      (integral s
                      (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))) <=
                      lnorm s p (\x. f x + g x) rpow (p - &1) *
                      (lnorm s p f + lnorm s p g) [second3]
                  proof
                    (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1))) measurable_on
                    s /\
                    (forall x.
                         x IN s
                         ==> &0 <=
                             drop
                             (lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1))) /\
                             drop
                             (lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1))) <=
                             drop
                             (lift (norm (f x) * norm (f x + g x) rpow (p - &1)) +
                              lift (norm (g x) * norm (f x + g x) rpow (p - &1)))) [sufficient37]
                    proof
                      thus (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1))) measurable_on
                      s
                      proof
                        (\x. lift (norm (f x + g x))) measurable_on s /\
                        (\x. lift (norm (f x + g x) rpow (p - &1))) measurable_on s [sufficient39]
                        proof
                          thus (\x. lift (norm (f x + g x))) measurable_on s by thenl_
                            (SUBGOAL_THEN
                               `((\x. f x + g x):real^M->real^N) IN lspace s p` MP_TAC)
                            [ASM_SIMP_TAC [LSPACE_ADD; REAL_ARITH `&1 < p ==> &0 <= p`];
                            SIMP_TAC [lspace; IN_ELIM_THM; MEASURABLE_ON_NORM]], part, part2, part3, case_hyp2, fact, hyp8, part4, part5;
                          thus (\x. lift (norm (f x + g x) rpow (p - &1))) measurable_on s
                          proof
                            (\x. lift (norm (f x + g x))) measurable_on s /\ &0 < p - &1 [sufficient40]
                            proof
                              thus (\x. lift (norm (f x + g x))) measurable_on s by thenl_
                                (SUBGOAL_THEN
                                   `((\x. f x + g x):real^M->real^N) IN lspace s p` MP_TAC)
                                [ASM_SIMP_TAC [LSPACE_ADD; REAL_ARITH `&1 < p ==> &0 <= p`];
                                SIMP_TAC [lspace; IN_ELIM_THM; MEASURABLE_ON_NORM]], part, part2, part3, case_hyp2, fact, hyp8, part4, part5;
                              thus &0 < p - &1 by ASM_REAL_ARITH_TAC, part, part2, part3, case_hyp2, fact, hyp8, part4, part5;
                            end;
                          qed by MATCH_MP_TAC MEASURABLE_ON_LIFT_RPOW, sufficient40;
                        end;
                      qed by MATCH_MP_TAC MEASURABLE_ON_LIFT_MUL, sufficient39;
                      thus forall x.
                          x IN s
                          ==> &0 <=
                              drop (lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1))) /\
                              drop (lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1))) <=
                              drop
                              (lift (norm (f x) * norm (f x + g x) rpow (p - &1)) +
                               lift (norm (g x) * norm (f x + g x) rpow (p - &1)))
                      proof
                        forall x.
                            x IN s
                            ==> &0 <= norm (f x + g x) * norm (f x + g x) rpow (p - &1) /\
                                norm (f x + g x) * norm (f x + g x) rpow (p - &1) <=
                                (norm (f x) + norm (g x)) * norm (f x + g x) rpow (p - &1) [sufficient38] by SIMP_TAC [NORM_TRIANGLE; REAL_LE_RMUL; NORM_POS_LE; RPOW_POS_LE; REAL_LE_MUL];
                      qed by REWRITE_TAC [GSYM REAL_ADD_RDISTRIB; LIFT_DROP; DROP_ADD], sufficient38;
                    end;
                    (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1))) measurable_on
                    s /\
                    (\x.
                         lift (norm (f x) * norm (f x + g x) rpow (p - &1)) +
                         lift (norm (g x) * norm (f x + g x) rpow (p - &1))) integrable_on
                    s /\
                    (forall x.
                         x IN s
                         ==> &0 <=
                             drop
                             ((\x.
                                   lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))
                             x) /\
                             drop
                             ((\x.
                                   lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))
                             x) <=
                             drop
                             ((\x.
                                   lift (norm (f x) * norm (f x + g x) rpow (p - &1)) +
                                   lift (norm (g x) * norm (f x + g x) rpow (p - &1)))
                             x)) [sufficient36] by ASM_SIMP_TAC [INTEGRABLE_ADD], part, part2, part3, case_hyp2, fact, hyp8, part4, part5, sufficient37;
                    drop
                    (integral s
                    (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))) <=
                    drop
                    (integral s
                    (\x.
                         lift (norm (f x) * norm (f x + g x) rpow (p - &1)) +
                         lift (norm (g x) * norm (f x + g x) rpow (p - &1)))) [sufficient35] by MATCH_MP_TAC INTEGRAL_DROP_LE_MEASURABLE, sufficient36;
                  qed by MATCH_MP_TAC
                    (REAL_ARITH
                       `i2 <= i1 ==> i1 <= f * y + g * y ==> i2 <= y * (f + g)`), sufficient35;
                  drop
                  (integral s
                  (\x.
                       lift (norm (f x) * norm (f x + g x) rpow (p - &1)) +
                       lift (norm (g x) * norm (f x + g x) rpow (p - &1)))) <=
                  lnorm s p f *
                  lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1))) +
                  lnorm s p g *
                  lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1)))
                  ==> drop
                      (integral s
                      (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))) <=
                      lnorm s p (\x. f x + g x) rpow (p - &1) *
                      (lnorm s p f + lnorm s p g) [sufficient26] by SUBGOAL_THEN
                    `lnorm s (p / (p - &1)) (\x. lift(norm (f x + g x) rpow (p - &1))) =
                      lnorm s p (\x. (f:real^M->real^N) x + g x) rpow (p - &1)`
                    SUBST1_TAC, part, part2, part3, case_hyp2, fact, hyp8, part4, part5, first3, second3;
                  drop
                  (integral s (\x. lift (norm (f x) * norm (f x + g x) rpow (p - &1)))) +
                  drop
                  (integral s (\x. lift (norm (g x) * norm (f x + g x) rpow (p - &1)))) <=
                  lnorm s p f *
                  lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1))) +
                  lnorm s p g *
                  lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1)))
                  ==> drop
                      (integral s
                      (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))) <=
                      lnorm s p (\x. f x + g x) rpow (p - &1) *
                      (lnorm s p f + lnorm s p g) [sufficient25] by ASM_SIMP_TAC [GSYM DROP_ADD; GSYM INTEGRAL_ADD], part, part2, part3, case_hyp2, fact, hyp8, part4, part5, sufficient26;
                qed by DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LE_ADD2)), part, part2, part3, case_hyp2, fact, hyp8, part4, part5, sufficient25;
                (\x. lift (norm (f x) * norm (f x + g x) rpow (p - &1))) integrable_on
                s /\
                drop
                (integral s (\x. lift (norm (f x) * norm (f x + g x) rpow (p - &1)))) <=
                lnorm s p f *
                lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1)))
                ==> (\x. lift (norm (g x) * norm (f x + g x) rpow (p - &1))) integrable_on
                    s /\
                    drop
                    (integral s
                    (\x. lift (norm (g x) * norm (f x + g x) rpow (p - &1)))) <=
                    lnorm s p g *
                    lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1)))
                ==> drop
                    (integral s
                    (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))) <=
                    lnorm s p (\x. f x + g x) rpow (p - &1) *
                    (lnorm s p f + lnorm s p g) [sufficient23] by MATCH_MP_TAC
                  (TAUT
                     `(p1 /\ p2 ==> b1 /\ b2 ==> c) ==> p1 /\ b1 ==> p2 /\ b2 ==> c`), sufficient24;
              qed by REWRITE_TAC [NORM_LIFT; REAL_ABS_NORM; LNORM_NORM; REAL_ABS_RPOW], sufficient23;
            end;
            ((\x. lift (norm (f x + g x) rpow (p - &1))) IN lspace s (p / (p - &1))
             ==> (\x.
                      lift
                      (norm (lift (norm (f x))) *
                       norm (lift (norm (f x + g x) rpow (p - &1))))) integrable_on
                 s /\
                 drop
                 (integral s
                 (\x.
                      lift
                      (norm (lift (norm (f x))) *
                       norm (lift (norm (f x + g x) rpow (p - &1)))))) <=
                 lnorm s p (\x. lift (norm (f x))) *
                 lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1))))
            ==> ((\x. lift (norm (f x + g x) rpow (p - &1))) IN
                 lspace s (p / (p - &1))
                 ==> (\x.
                          lift
                          (norm (lift (norm (g x))) *
                           norm (lift (norm (f x + g x) rpow (p - &1))))) integrable_on
                     s /\
                     drop
                     (integral s
                     (\x.
                          lift
                          (norm (lift (norm (g x))) *
                           norm (lift (norm (f x + g x) rpow (p - &1)))))) <=
                     lnorm s p (\x. lift (norm (g x))) *
                     lnorm s (p / (p - &1))
                     (\x. lift (norm (f x + g x) rpow (p - &1))))
            ==> drop
                (integral s
                (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))) <=
                lnorm s p (\x. f x + g x) rpow (p - &1) *
                (lnorm s p f + lnorm s p g) [sufficient21] by MATCH_MP_TAC
              (TAUT
                 `p /\ (q ==> r ==> s) ==> (p ==> q) ==> (p ==> r) ==> s`), sufficient22;
            (&0 < p /\
             &0 < p / (p - &1) /\
             inv p + inv (p / (p - &1)) = &1 /\
             (\x. lift (norm (f x))) IN lspace s p /\
             (\x. lift (norm (f x + g x) rpow (p - &1))) IN lspace s (p / (p - &1))
             ==> (\x.
                      lift
                      (norm ((\x. lift (norm (f x))) x) *
                       norm ((\x. lift (norm (f x + g x) rpow (p - &1))) x))) integrable_on
                 s /\
                 drop
                 (integral s
                 (\x.
                      lift
                      (norm ((\x. lift (norm (f x))) x) *
                       norm ((\x. lift (norm (f x + g x) rpow (p - &1))) x)))) <=
                 lnorm s p (\x. lift (norm (f x))) *
                 lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1))))
            ==> (&0 < p /\
                 &0 < p / (p - &1) /\
                 inv p + inv (p / (p - &1)) = &1 /\
                 (\x. lift (norm (g x))) IN lspace s p /\
                 (\x. lift (norm (f x + g x) rpow (p - &1))) IN
                 lspace s (p / (p - &1))
                 ==> (\x.
                          lift
                          (norm ((\x. lift (norm (g x))) x) *
                           norm ((\x. lift (norm (f x + g x) rpow (p - &1))) x))) integrable_on
                     s /\
                     drop
                     (integral s
                     (\x.
                          lift
                          (norm ((\x. lift (norm (g x))) x) *
                           norm ((\x. lift (norm (f x + g x) rpow (p - &1))) x)))) <=
                     lnorm s p (\x. lift (norm (g x))) *
                     lnorm s (p / (p - &1))
                     (\x. lift (norm (f x + g x) rpow (p - &1))))
            ==> drop
                (integral s
                (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))) <=
                lnorm s p (\x. f x + g x) rpow (p - &1) *
                (lnorm s p f + lnorm s p g) [sufficient20] by ASM_SIMP_TAC
              [LSPACE_NORM;
              REAL_LT_DIV;
              REAL_SUB_LT;
              REAL_ARITH `&1 < p ==> &0 < p`;
              REAL_FIELD `&1 < p ==> inv(p) + inv(p / (p - &1)) = &1`], part, part2, part3, case_hyp2, fact, hyp8, sufficient21;
            (&0 < p /\
             &0 < p / (p - &1) /\
             inv p + inv (p / (p - &1)) = &1 /\
             (\x. lift (norm (g x))) IN lspace s p /\
             (\x. lift (norm (f x + g x) rpow (p - &1))) IN lspace s (p / (p - &1))
             ==> (\x.
                      lift
                      (norm ((\x. lift (norm (g x))) x) *
                       norm ((\x. lift (norm (f x + g x) rpow (p - &1))) x))) integrable_on
                 s /\
                 drop
                 (integral s
                 (\x.
                      lift
                      (norm ((\x. lift (norm (g x))) x) *
                       norm ((\x. lift (norm (f x + g x) rpow (p - &1))) x)))) <=
                 lnorm s p (\x. lift (norm (g x))) *
                 lnorm s (p / (p - &1)) (\x. lift (norm (f x + g x) rpow (p - &1))))
            ==> drop
                (integral s
                (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))) <=
                lnorm s p (\x. f x + g x) rpow (p - &1) *
                (lnorm s p f + lnorm s p g) [sufficient19] by MP_TAC
              (ISPECL
                 [`s:real^M->bool`;
                 `p:real`;
                 `p / (p - &1)`;
                 `\x. lift(norm((f:real^M->real^N) x))`;
                 `\x. lift(norm((f:real^M->real^N)(x) + g(x)) rpow (p - &1))`]
                 HOELDER_INEQUALITY_FULL), part, part2, part3, case_hyp2, fact, hyp8, sufficient20;
            drop
            (integral s
            (\x. lift (norm (f x + g x) * norm (f x + g x) rpow (p - &1)))) <=
            lnorm s p (\x. f x + g x) rpow (p - &1) * (lnorm s p f + lnorm s p g) [sufficient18] by MP_TAC
              (ISPECL
                 [`s:real^M->bool`;
                 `p:real`;
                 `p / (p - &1)`;
                 `\x. lift(norm((g:real^M->real^N) x))`;
                 `\x. lift(norm((f:real^M->real^N)(x) + g(x)) rpow (p - &1))`]
                 HOELDER_INEQUALITY_FULL), part, part2, part3, case_hyp2, fact, hyp8, sufficient19;
            drop
            (integral s
            (\x. lift (norm (f x + g x) rpow &1 * norm (f x + g x) rpow (p - &1)))) <=
            lnorm s p (\x. f x + g x) rpow (p - &1) * (lnorm s p f + lnorm s p g) [sufficient17] by REWRITE_TAC [RPOW_POW; REAL_POW_1], sufficient18;
            drop (integral s (\x. lift (norm (f x + g x) rpow (&1 + p - &1)))) <=
            lnorm s p (\x. f x + g x) rpow (p - &1) * (lnorm s p f + lnorm s p g) [sufficient16] by ASM_SIMP_TAC
              [RPOW_ADD_ALT;
              NORM_POS_LE;
              REAL_ARITH `&1 <= p ==> &1 + p - &1 = &0 ==> p - &1 = &0`], part, part2, part3, case_hyp2, fact, hyp8, sufficient17;
            drop (integral s (\x. lift (norm (f x + g x) rpow p))) <=
            lnorm s p (\x. f x + g x) rpow (p - &1) * (lnorm s p f + lnorm s p g) [sufficient15] by CONV_TAC
              (LAND_CONV (SUBS_CONV [REAL_ARITH `p = &1 + (p - &1)`])), part, part2, part3, case_hyp2, fact, hyp8, sufficient16;
            lnorm s p (\x. f x + g x) rpow (p - &1 + &1) <=
            lnorm s p (\x. f x + g x) rpow (p - &1) * (lnorm s p f + lnorm s p g) [sufficient14] by ASM_SIMP_TAC
              [LSPACE_ADD;
              LNORM_RPOW;
              REAL_ARITH `p - &1 + &1 = p`;
              REAL_ARITH `&1 <= p ==> &0 <= p /\ ~(p = &0)`], part, part2, part3, case_hyp2, fact, hyp8, sufficient15;
            lnorm s p (\x. f x + g x) rpow (p - &1) *
            lnorm s p (\x. f x + g x) pow 1 <=
            lnorm s p (\x. f x + g x) rpow (p - &1) * (lnorm s p f + lnorm s p g) [sufficient13] by ASM_SIMP_TAC [GSYM RPOW_POW; GSYM RPOW_ADD], part, part2, part3, case_hyp2, fact, hyp8, sufficient14;
            lnorm s p (\x. f x + g x) rpow (p - &1) * lnorm s p (\x. f x + g x) <=
            lnorm s p (\x. f x + g x) rpow (p - &1) * (lnorm s p f + lnorm s p g) [sufficient12] by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM REAL_POW_1], part, part2, part3, case_hyp2, fact, hyp8, sufficient13;
          qed by ASM_SIMP_TAC [RPOW_POS_LT], part, part2, part3, case_hyp2, fact, hyp8, sufficient12;
        qed by MATCH_MP_TAC REAL_LE_LCANCEL_IMP, sufficient11;
      end;
      lnorm s p (\x. f x + g x) = &0 \/ &0 < lnorm s p (\x. f x + g x)
      ==> lnorm s p (\x. f x + g x) <= lnorm s p f + lnorm s p g [sufficient10] by STRIP_TAC, part, part2, part3, case_hyp2, fact, first2, second2;
    qed by GEN_REWRITE_TAC LAND_CONV
      [REAL_ARITH `&0 <= x <=> x = &0 \/ &0 < x`], part, part2, part3, case_hyp2, fact, sufficient10;
  qed by SUBGOAL_THEN `&0 <= lnorm s p (\x. (f:real^M->real^N) x + g x)`
    MP_TAC, part, part2, part3, case_hyp2, fact, first, second;
end;
|miz}));;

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

let LSPACE_SUMMABLE_UNIV = Miz3_inline.prove
 (`!f:num->real^M->real^N p s.
        &1 <= p /\
        (!i. f i IN lspace s p) /\
        real_summable (:num) (\i. lnorm s p (f i))
        ==> ?g. g IN lspace s p /\
                !e. &0 < e  ==> eventually
                                  (\n. lnorm s p (\x. vsum (0..n) (\i. f i x) -
                                                      g(x)) < e)
                                  sequentially`,
  ("@binding:Multivariate/lpspaces.ml:970:4:LSPACE_SUMMABLE_UNIV:0", {miz|!(f :num->real^M->real^N) p s.
    real_le (real_of_num 1) p /\
    (!i. (f :num->real^M->real^N) i IN lspace s p) /\
    real_summable (:num) (\i. lnorm s p ((f :num->real^M->real^N) i))
    ==> (?g.
             g IN lspace s p /\
             (!e.
                  real_lt (real_of_num 0) e
                  ==> eventually
                      (\n.
                           real_lt
                           (lnorm s p
                           (\x.
                                vector_sub
                                (vsum (0..n)
                                (\i. (f :num->real^M->real^N) i x))
                                (g x)))
                           e)
                      sequentially)) [1]
proof
  !s p (f :num->real^M->real^N).
      real_summable (:num) (\i. lnorm s p ((f :num->real^M->real^N) i))
      ==> (!i. (f :num->real^M->real^N) i IN lspace s p)
      ==> real_le (real_of_num 1) p
      ==> (?g.
               g IN lspace s p /\
               (!e.
                    real_lt (real_of_num 0) e
                    ==> eventually
                        (\n.
                             real_lt
                             (lnorm s p
                             (\x.
                                  vector_sub
                                  (vsum (0..n)
                                  (\i. (f :num->real^M->real^N) i x))
                                  (g x)))
                             e)
                        sequentially)) [2]
  proof
    let s be real^M->bool;
    let p be real;
    let f be num->real^M->real^N;
    assume real_summable (:num) (\i. lnorm s p (f i)) [3];
    assume !i. f i IN lspace s p [4];
    assume real_le (real_of_num 1) p [5];
    !M.
    real_infsum (:num) (\i. lnorm s p (f i)) = M
    ==> ((\i. lnorm s p (f i)) real_sums M) (:num)
    ==> (?g.
       g IN lspace s p /\
       (!e.
            real_lt (real_of_num 0) e
            ==> eventually
                (\n.
                     real_lt
                     (lnorm s p
                     (\x. vector_sub (vsum (0..n) (\i. f i x)) (g x)))
                     e)
                sequentially)) [6]
    proof
      let M be real;
      assume real_infsum (:num) (\i. lnorm s p (f i)) = M [7];
      ((\i. lnorm s p (f i)) real_sums M) (:num)
      ==> (?g.
               g IN lspace s p /\
               (!e.
                    real_lt (real_of_num 0) e
                    ==> eventually
                        (\n.
                             real_lt
                             (lnorm s p
                             (\x.
                                  vector_sub (vsum (0..n) (\i. f i x))
                                  (g x)))
                             e)
                        sequentially)) [8]
      proof
        assume ((\i. lnorm s p (f i)) real_sums M) (:num) [9];
        !g.
            (\n x. vsum (0..n) (\i. lift (vector_norm (f i x)))) = g
            ==> (?g.
                     g IN lspace s p /\
                     (!e.
                          real_lt (real_of_num 0) e
                          ==> eventually
                              (\n.
                                   real_lt
                                   (lnorm s p
                                   (\x.
                                        vector_sub
                                        (vsum (0..n) (\i. f i x))
                                        (g x)))
                                   e)
                              sequentially)) [10]
        proof
          let g be num->real^M->real^1;
          assume (\n x. vsum (0..n) (\i. lift (vector_norm (f i x)))) =
                 g [11];
          !n. real_le (lnorm s p (g n)) M [12]
          proof
            let n be num;
            (!i.
                 i IN (:num)
                 ==> real_le (real_of_num 0) ((\i. lnorm s p (f i)) i)) /\
            real_summable (:num) (\i. lnorm s p (f i)) [13]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LNORM_POS_LE])),5,4,3,7,9,11;
            real_le (sum ((:num) INTER (0..n)) (\i. lnorm s p (f i)))
            (real_infsum (:num) (\i. lnorm s p (f i))) [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM),5,4,3,7,9,11,13;
            real_le
            (sum ((:num) INTER (0..n)) (\i. lnorm s p (\x. f i x)))
            (real_infsum (:num) (\i. lnorm s p (f i))) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,3,7,9,11,14;
            real_le (sum (0..n) (\i. lnorm s p (\x. f i x)))
            (real_infsum (:num) (\i. lnorm s p (f i))) [16] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV)
  [SET_RULE (parse_term "s = UNIV INTER s")]),5,4,3,7,9,11,15;
            real_le (sum (0..n) (\i. lnorm s p (\x. f i x))) M [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M"),5,4,3,7,9,11,16;
            real_le
            (sum (0..n)
            (\i. lnorm s p (\x. lift (vector_norm (f i x)))))
            M [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LNORM_NORM]),5,4,3,7,9,11,17;
            real_le
            (lnorm s p
            (\x. vsum (0..n) (\i. lift (vector_norm (f i x)))))
            (sum (0..n)
            (\i. lnorm s p (\x. lift (vector_norm (f i x)))))
            ==> real_le
                (lnorm s p
                (\x. vsum (0..n) (\i. lift (vector_norm (f i x)))))
                M [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] REAL_LE_TRANS)),5,4,3,7,9,11,18;
            (real_le (real_of_num 1) p /\
             FINITE (0..n) /\
             (!i.
                  i IN 0..n
                  ==> (\i x. lift (vector_norm (f i x))) i IN
                      lspace s p)
             ==> real_le
                 (lnorm s p
                 (\x. vsum (0..n) (\i. lift (vector_norm (f i x)))))
                 (sum (0..n)
                 (\i. lnorm s p ((\i x. lift (vector_norm (f i x))) i))))
            ==> real_le
                (lnorm s p
                (\x. vsum (0..n) (\i. lift (vector_norm (f i x)))))
                M [20]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_NUMSEG; LSPACE_NORM; ETA_AX])),5,4,3,7,9,11,19;
            real_le
            (lnorm s p
            (\x. vsum (0..n) (\i. lift (vector_norm (f i x)))))
            M [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) VSUM_LNORM)) lhand) snd)),5,4,3,7,9,11,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "g"),5,4,3,7,9,11,21;
          (!n. real_le (lnorm s p (g n)) M)
          ==> (?g.
                   g IN lspace s p /\
                   (!e.
                        real_lt (real_of_num 0) e
                        ==> eventually
                            (\n.
                                 real_lt
                                 (lnorm s p
                                 (\x.
                                      vector_sub
                                      (vsum (0..n) (\i. f i x))
                                      (g x)))
                                 e)
                            sequentially)) [22]
          proof
            assume !n. real_le (lnorm s p (g n)) M [23];
            !n. g n IN lspace s p [24]
            proof
              let n be num;
              real_lt (real_of_num 0) p [25]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,7,9,11,23;
              !i.
                  i IN 0..n
                  ==> (\x. lift (vector_norm (f i x))) IN lspace s p [26]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LSPACE_NORM; ETA_AX]),5,4,3,7,9,11,23;
              FINITE (0..n) /\
              (!i.
                   i IN 0..n
                   ==> (\i x. lift (vector_norm (f i x))) i IN
                       lspace s p) [27]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG])),5,4,3,7,9,11,23,26;
              real_lt (real_of_num 0) p /\
              FINITE (0..n) /\
              (!i.
                   i IN 0..n
                   ==> (\i x. lift (vector_norm (f i x))) i IN
                       lspace s p) [28]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),5,4,3,7,9,11,23,25,27;
              (\x. vsum (0..n) (\i. lift (vector_norm (f i x)))) IN
              lspace s p [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LSPACE_VSUM),5,4,3,7,9,11,23,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "g"),5,4,3,7,9,11,23,29;
            (!n. g n IN lspace s p)
            ==> (?g.
                     g IN lspace s p /\
                     (!e.
                          real_lt (real_of_num 0) e
                          ==> eventually
                              (\n.
                                   real_lt
                                   (lnorm s p
                                   (\x.
                                        vector_sub
                                        (vsum (0..n) (\i. f i x))
                                        (g x)))
                                   e)
                              sequentially)) [30]
            proof
              assume !n. g n IN lspace s p [31];
              !n x. real_le (real_of_num 0) (drop (g n x)) [32]
              proof
                let n be num;
                let x be real^M;
                !p.
                    0 <= p /\ p <= n
                    ==> real_le (real_of_num 0)
                        ((drop o (\i. lift (vector_norm (f i x)))) p) [33]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [o_DEF; LIFT_DROP; NORM_POS_LE]),5,4,3,7,9,11,23,31;
                real_le (real_of_num 0)
                (sum (0..n) (drop o (\i. lift (vector_norm (f i x))))) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_POS_LE_NUMSEG),5,4,3,7,9,11,23,31,33;
                real_le (real_of_num 0)
                (drop (vsum (0..n) (\i. lift (vector_norm (f i x))))) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DROP_VSUM; FINITE_NUMSEG; LIFT_DROP]),5,4,3,7,9,11,23,31,34;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "g"),5,4,3,7,9,11,23,31,35;
              (!n x. real_le (real_of_num 0) (drop (g n x)))
              ==> (?g.
                       g IN lspace s p /\
                       (!e.
                            real_lt (real_of_num 0) e
                            ==> eventually
                                (\n.
                                     real_lt
                                     (lnorm s p
                                     (\x.
                                          vector_sub
                                          (vsum (0..n) (\i. f i x))
                                          (g x)))
                                     e)
                                sequentially)) [36]
              proof
                assume !n x. real_le (real_of_num 0) (drop (g n x)) [37];
                !k x.
                    x IN s
                    ==> real_le (drop (g k x) rpow p)
                        (drop (g (SUC k) x) rpow p) [38]
                proof
                  let k be num;
                  let x be real^M;
                  assume x IN s [39];
                  !p.
                      0 <= p /\ p <= k
                      ==> real_le (real_of_num 0)
                          ((drop o (\i. lift (vector_norm (f i x)))) p) [40]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [o_DEF; LIFT_DROP; NORM_POS_LE]),5,4,3,7,9,11,23,31,37,39;
                  real_le (real_of_num 0)
                  (sum (0..k)
                  (drop o (\i. lift (vector_norm (f i x))))) [41]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_POS_LE_NUMSEG),5,4,3,7,9,11,23,31,37,39,40;
                  real_le (real_of_num 0)
                  ((drop o (\i. lift (vector_norm (f i x)))) (SUC k)) [42]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [o_DEF; LIFT_DROP; NORM_POS_LE]),5,4,3,7,9,11,23,31,37,39;
                  real_le
                  (sum (0..k)
                  (drop o (\i. lift (vector_norm (f i x)))))
                  (sum (0..SUC k)
                  (drop o (\i. lift (vector_norm (f i x))))) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUM_CLAUSES_NUMSEG; LE_0; REAL_LE_ADDR]),5,4,3,7,9,11,23,31,37,39,42;
                  real_le (real_of_num 0) p [44]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,7,9,11,23,31,37,39;
                  real_le (real_of_num 0)
                  (sum (0..k)
                  (drop o (\i. lift (vector_norm (f i x))))) /\
                  real_le
                  (sum (0..k)
                  (drop o (\i. lift (vector_norm (f i x)))))
                  (sum (0..SUC k)
                  (drop o (\i. lift (vector_norm (f i x))))) /\
                  real_le (real_of_num 0) p [45]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),5,4,3,7,9,11,23,31,37,39,41,43,44;
                  real_le
                  (sum (0..k) (drop o (\i. lift (vector_norm (f i x)))) rpow
                   p)
                  (sum (0..SUC k)
                   (drop o (\i. lift (vector_norm (f i x)))) rpow
                   p) [46]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RPOW_LE2),5,4,3,7,9,11,23,31,37,39,45;
                  real_le
                  (drop (vsum (0..k) (\i. lift (vector_norm (f i x)))) rpow
                   p)
                  (drop
                   (vsum (0..SUC k) (\i. lift (vector_norm (f i x)))) rpow
                   p) [47]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DROP_VSUM; FINITE_NUMSEG]),5,4,3,7,9,11,23,31,37,39,46;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "g"),5,4,3,7,9,11,23,31,37,39,47;
                !k x. drop (g k x) = vector_norm (g k x) [48]
                proof
                  let k be num;
                  let x be real^M;
                  drop (g k x) = real_abs (drop (g k x)) [49]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [real_abs]),5,4,3,7,9,11,23,31,37;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_REAL; GSYM drop]),5,4,3,7,9,11,23,31,37,49;
                !n.
                    n IN (:num)
                    ==> real_le
                        (vector_norm
                        (integral s
                        (\x. lift (vector_norm (g n x) rpow p))))
                        (M rpow p) [50]
                proof
                  let n be num;
                  real_le (real_of_num 0) (lnorm s p (g n)) /\
                  real_le (lnorm s p (g n)) M [51]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LNORM_POS_LE]),5,4,3,7,9,11,23,31,37;
                  real_le (real_of_num 0) (real_abs (lnorm s p (g n))) /\
                  real_le (real_abs (lnorm s p (g n))) M [52]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "&0 <= x /\\ x <= a ==> &0 <= abs x /\\ abs x <= a"))),5,4,3,7,9,11,23,31,37,51;
                  real_le (real_of_num 0) (real_abs (lnorm s p (g n))) /\
                  real_le (real_abs (lnorm s p (g n))) M /\
                  real_le (real_of_num 0) p [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_ARITH (parse_term "&1 <= p ==> &0 <= p")]),5,4,3,7,9,11,23,31,37,52;
                  real_le (real_abs (lnorm s p (g n)) rpow p)
                  (M rpow p) [54]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RPOW_LE2),5,4,3,7,9,11,23,31,37,53;
                  real_le (vector_norm (lift (lnorm s p (g n) rpow p)))
                  (M rpow p) [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_LIFT; REAL_ABS_RPOW]),5,4,3,7,9,11,23,31,37,54;
                  real_le
                  (vector_norm
                  (integral s (\x. lift (vector_norm (g n x) rpow p))))
                  (M rpow p) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [INTEGRAL_LNORM_RPOW;
  ETA_AX;
  REAL_ARITH (parse_term "&1 <= p ==> ~(p = &0)")]),5,4,3,7,9,11,23,31,37,55;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,4,3,7,9,11,23,31,37,56;
                !k.
                    k IN (:num)
                    ==> real_le
                        (vector_norm
                        (integral s
                        (\x. lift (vector_norm (g k x) rpow p))))
                        (M rpow p) [57]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),5,4,3,7,9,11,23,31,37,50;
                !x.
                    x IN
                    {integral s (\x. lift (vector_norm (g k x) rpow p)) | 
                    k IN
                    (:num)}
                    ==> real_le (vector_norm x) (M rpow p) [58]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_GSPEC]),5,4,3,7,9,11,23,31,37,57;
                ?a.
                    !x.
                        x IN
                        {integral s
                         (\x. lift (vector_norm (g k x) rpow p)) | 
                        k IN
                        (:num)}
                        ==> real_le (vector_norm x) a [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M rpow p")),5,4,3,7,9,11,23,31,37,58;
                bounded
                {integral s (\x. lift (vector_norm (g k x) rpow p)) | 
                k IN
                (:num)} [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [bounded]),5,4,3,7,9,11,23,31,37,59;
                (!k.
                     (\x. lift (vector_norm (g k x) rpow p)) integrable_on
                     s) /\
                bounded
                {integral s (\x. lift (vector_norm (g k x) rpow p)) | 
                k IN
                (:num)} [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LSPACE_IMP_INTEGRABLE; ETA_AX]),5,4,3,7,9,11,23,31,37,60;
                (!k. (\x. lift (drop (g k x) rpow p)) integrable_on s) /\
                bounded
                {integral s (\x. lift (drop (g k x) rpow p)) | 
                k IN
                (:num)} [62] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!k x. drop((g:num->real^M->real^1) k x) = norm(g k x)")
  (fun th -> REWRITE_TAC [th])),5,4,3,7,9,11,23,31,37,48,61;
                (!k x.
                     x IN s
                     ==> real_le (drop (g k x) rpow p)
                         (drop (g (SUC k) x) rpow p)) /\
                (!k. (\x. lift (drop (g k x) rpow p)) integrable_on s) /\
                bounded
                {integral s (\x. lift (drop (g k x) rpow p)) | 
                k IN
                (:num)} [63]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,11,23,31,37,38,62;
                (!k. (\x. lift (drop (g k x) rpow p)) integrable_on s) /\
                (!k x.
                     x IN s
                     ==> real_le (drop (g k x) rpow p)
                         (drop (g (SUC k) x) rpow p)) /\
                bounded
                {integral s (\x. lift (drop (g k x) rpow p)) | 
                k IN
                (:num)} [64]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "b /\\ a /\\ c ==> a /\\ b /\\ c"))),5,4,3,7,9,11,23,31,37,63;
                !k hp.
                    negligible k /\
                    (!x.
                         x IN s DIFF k
                         ==> ((\k. lift (drop (g k x) rpow p)) -->
                              hp x)
                             sequentially) /\
                    hp integrable_on s /\
                    ((\k. integral s (\x. lift (drop (g k x) rpow p))) -->
                     integral s hp)
                    sequentially
                    ==> (?g.
                             g IN lspace s p /\
                             (!e.
                                  real_lt (real_of_num 0) e
                                  ==> eventually
                                      (\n.
                                           real_lt
                                           (lnorm s p
                                           (\x.
                                                vector_sub
                                                (vsum (0..n)
                                                (\i. f i x))
                                                (g x)))
                                           e)
                                      sequentially)) [65]
                proof
                  let k be real^M->bool;
                  let hp be real^M->real^1;
                  ((\k. integral s (\x. lift (drop (g k x) rpow p))) -->
                   integral s hp)
                  sequentially
                  ==> hp integrable_on s
                  ==> (!x.
                           x IN s DIFF k
                           ==> ((\k. lift (drop (g k x) rpow p)) -->
                                hp x)
                               sequentially)
                  ==> negligible k
                  ==> (?g.
                           g IN lspace s p /\
                           (!e.
                                real_lt (real_of_num 0) e
                                ==> eventually
                                    (\n.
                                         real_lt
                                         (lnorm s p
                                         (\x.
                                              vector_sub
                                              (vsum (0..n) (\i. f i x))
                                              (g x)))
                                         e)
                                    sequentially)) [66]
                  proof
                    assume ((\k.
                                 integral s
                                 (\x. lift (drop (g k x) rpow p))) -->
                            integral s hp)
                           sequentially [67];
                    assume hp integrable_on s [68];
                    assume !x.
                               x IN s DIFF k
                               ==> ((\k. lift (drop (g k x) rpow p)) -->
                                    hp x)
                                   sequentially [69];
                    assume negligible k [70];
                    !h.
                        (\x. lift (drop (hp x) rpow real_inv p)) = h
                        ==> (?g.
                                 g IN lspace s p /\
                                 (!e.
                                      real_lt (real_of_num 0) e
                                      ==> eventually
                                          (\n.
                                               real_lt
                                               (lnorm s p
                                               (\x.
                                                    vector_sub
                                                    (vsum (0..n)
                                                    (\i. f i x))
                                                    (g x)))
                                               e)
                                          sequentially)) [71]
                    proof
                      let h be real^M->real^1;
                      assume (\x. lift (drop (hp x) rpow real_inv p)) =
                             h [72];
                      !x.
                          x IN s DIFF k
                          ==> ((\i. g i x) --> h x) sequentially [73]
                      proof
                        let x be real^M;
                        x IN s DIFF k
                        ==> ((\i. g i x) --> h x) sequentially [74]
                        proof
                          assume x IN s DIFF k [75];
                          drop (hp x) = (real_of_num 0)
                          ==> real_le (real_of_num 0) p [76]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,75;
                          drop (hp x) = (real_of_num 0)
                          ==> real_le (real_of_num 0) (real_inv p) [77]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_INV_EQ]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,75,76;
                          (\x. x rpow real_inv p) real_continuous
                          atreal (drop (hp x)) [78]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_AT_RPOW),5,4,3,7,9,11,23,31,37,70,69,68,67,72,75,77;
                          lift o (\x. x rpow real_inv p) o drop continuous
                          at (lift (drop (hp x))) [79]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_CONTINUOUS_CONTINUOUS_ATREAL]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,75,78;
                          lift o (\x. x rpow real_inv p) o drop continuous
                          at (hp x) [80]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM LIFT_DROP]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,75,79;
                          ((\x'.
                                lift
                                (drop (g x' x) rpow (real_of_num 1))) -->
                           lift (drop (hp x) rpow real_inv p))
                          sequentially
                          ==> ((\i. g i x) -->
                               lift (drop (hp x) rpow real_inv p))
                              sequentially [81]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [RPOW_POW; REAL_POW_1; LIFT_DROP; ETA_AX]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,75;
                          ((\x'.
                                lift
                                (drop (g x' x) rpow p rpow real_inv p)) -->
                           lift (drop (hp x) rpow real_inv p))
                          sequentially
                          ==> ((\i. g i x) -->
                               lift (drop (hp x) rpow real_inv p))
                              sequentially [82]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [RPOW_RPOW; REAL_MUL_RINV; REAL_ARITH (parse_term "&1 <= p ==> ~(p = &0)")]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,75,81;
                          ((\x'.
                                (lift o (\x. x rpow real_inv p) o drop)
                                (lift (drop (g x' x) rpow p))) -->
                           (lift o (\x. x rpow real_inv p) o drop)
                           (hp x))
                          sequentially
                          ==> ((\i. g i x) -->
                               lift (drop (hp x) rpow real_inv p))
                              sequentially [83]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_DEF; LIFT_DROP]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,75,82;
                          ((\x'.
                                (lift o (\x. x rpow real_inv p) o drop)
                                (lift (drop (g x' x) rpow p))) -->
                           (lift o (\x. x rpow real_inv p) o drop)
                           (hp x))
                          sequentially
                          ==> ((\i. g i x) --> h x) sequentially [84]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "h"),5,4,3,7,9,11,23,31,37,70,69,68,67,72,75,83;
                          (lift o (\x. x rpow real_inv p) o drop continuous
                           at (hp x)
                           ==> ((\x'.
                                     (lift o
                                      (\x. x rpow real_inv p) o
                                      drop)
                                     (lift (drop (g x' x) rpow p))) -->
                                (lift o (\x. x rpow real_inv p) o drop)
                                (hp x))
                               sequentially)
                          ==> ((\i. g i x) --> h x) sequentially [85]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,75,80,84;
                          (lift o (\x. x rpow real_inv p) o drop continuous
                           at (hp x) /\
                           ((\i. lift (drop (g i x) rpow p)) --> hp x)
                           sequentially
                           ==> ((\x'.
                                     (lift o
                                      (\x. x rpow real_inv p) o
                                      drop)
                                     ((\i. lift (drop (g i x) rpow p))
                                     x')) -->
                                (lift o (\x. x rpow real_inv p) o drop)
                                (hp x))
                               sequentially)
                          ==> ((\i. g i x) --> h x) sequentially [86]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,75,85;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "lift o (\\x. x rpow (inv p)) o drop";
     parse_term "sequentially";
     parse_term "\\i. lift(drop((g:num->real^M->real^1) i x) rpow p)";
     parse_term "(hp:real^M->real^1) x"] LIM_CONTINUOUS_FUNCTION)),5,4,3,7,9,11,23,31,37,70,69,68,67,72,75,86;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,74;
                      (!x.
                           x IN s DIFF k
                           ==> ((\i. g i x) --> h x) sequentially)
                      ==> (?g.
                               g IN lspace s p /\
                               (!e.
                                    real_lt (real_of_num 0) e
                                    ==> eventually
                                        (\n.
                                             real_lt
                                             (lnorm s p
                                             (\x.
                                                  vector_sub
                                                  (vsum (0..n)
                                                  (\i. f i x))
                                                  (g x)))
                                             e)
                                        sequentially)) [87]
                      proof
                        assume !x.
                                   x IN s DIFF k
                                   ==> ((\i. g i x) --> h x)
                                       sequentially [88];
                        !x.
                            x IN s DIFF k
                            ==> summable (:num) (\i. f i x) [89]
                        proof
                          let x be real^M;
                          assume x IN s DIFF k [90];
                          x IN s DIFF k
                          ==> (!x.
                                   x IN s DIFF k
                                   ==> ((\i. g i x) --> h x)
                                       sequentially)
                          ==> (!x.
                                   lift (drop (hp x) rpow real_inv p) =
                                   h x)
                          ==> ((\k.
                                    integral s
                                    (\x. lift (drop (g k x) rpow p))) -->
                               integral s hp)
                              sequentially
                          ==> hp integrable_on s
                          ==> (!x.
                                   x IN s DIFF k
                                   ==> ((\k.
                                             lift (drop (g k x) rpow p)) -->
                                        hp x)
                                       sequentially)
                          ==> negligible k
                          ==> (!n x.
                                   real_le (real_of_num 0)
                                   (drop (g n x)))
                          ==> (!n. g n IN lspace s p)
                          ==> (!n. real_le (lnorm s p (g n)) M)
                          ==> (!x x'.
                                   vsum (0..x)
                                   (\i. lift (vector_norm (f i x'))) =
                                   g x x')
                          ==> ((\n.
                                    vsum (0..n)
                                    (\n. lift (vector_norm (f n x)))) -->
                               h x)
                              sequentially [91]
                          proof
                            assume x IN s DIFF k [92];
                            assume !x.
                                       x IN s DIFF k
                                       ==> ((\i. g i x) --> h x)
                                           sequentially [93];
                            assume !x.
                                       lift
                                       (drop (hp x) rpow real_inv p) =
                                       h x [94];
                            assume ((\k.
                                         integral s
                                         (\x.
                                              lift
                                              (drop (g k x) rpow p))) -->
                                    integral s hp)
                                   sequentially [95];
                            assume hp integrable_on s [96];
                            assume !x.
                                       x IN s DIFF k
                                       ==> ((\k.
                                                 lift
                                                 (drop (g k x) rpow p)) -->
                                            hp x)
                                           sequentially [97];
                            assume negligible k [98];
                            assume !n x.
                                       real_le (real_of_num 0)
                                       (drop (g n x)) [99];
                            assume !n. g n IN lspace s p [100];
                            assume !n. real_le (lnorm s p (g n)) M [101];
                            assume !x x'.
                                       vsum (0..x)
                                       (\i.
                                            lift (vector_norm (f i x'))) =
                                       g x x' [102];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),5,4,3,7,9,102,101,100,99,98,97,96,95,94,93,92;
                          ((\n.
                                vsum (0..n)
                                (\n. lift (vector_norm (f n x)))) -->
                           h x)
                          sequentially [103]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [FUN_EQ_THM])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,90,91;
                          ((\n. lift (vector_norm (f n x))) sums h x)
                          (:num) [104]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [sums; INTER_UNIV]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,90,103;
                          ?l.
                              ((\n. lift (vector_norm (f n x))) sums l)
                              (:num) [105]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(h:real^M->real^1) x")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,90,104;
                          summable (:num)
                          (\n. lift (vector_norm ((\i. f i x) n))) [106]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [summable])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,90,105;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,90,106;
                        !l.
                            (!x.
                                 x IN s DIFF k
                                 ==> ((\i. f i x) sums l x) (:num))
                            ==> l IN lspace s p /\
                                (!e.
                                     real_lt (real_of_num 0) e
                                     ==> eventually
                                         (\n.
                                              real_lt
                                              (lnorm s p
                                              (\x.
                                                   vector_sub
                                                   (vsum (0..n)
                                                   (\i. f i x))
                                                   (l x)))
                                              e)
                                         sequentially) [107]
                        proof
                          let l be real^M->real^N;
                          (!x.
                               x IN s DIFF k
                               ==> ((\i. f i x) sums l x) (:num))
                          ==> l IN lspace s p /\
                              (!e.
                                   real_lt (real_of_num 0) e
                                   ==> eventually
                                       (\n.
                                            real_lt
                                            (lnorm s p
                                            (\x.
                                                 vector_sub
                                                 (vsum (0..n)
                                                 (\i. f i x))
                                                 (l x)))
                                            e)
                                       sequentially) [108]
                          proof
                            assume !x.
                                       x IN s DIFF k
                                       ==> ((\i. f i x) sums l x)
                                           (:num) [109];
                            !n x.
                                x IN s DIFF k
                                ==> real_le
                                    (vector_norm
                                    (vsum (0..n) (\i. f i x)))
                                    (drop (h x)) [110]
                            proof
                              let n be num;
                              let x be real^M;
                              assume x IN s DIFF k [111];
                              x IN s DIFF k
                              ==> (!x.
                                       x IN s DIFF k
                                       ==> ((\i. f i x) sums l x)
                                           (:num))
                              ==> (!x.
                                       x IN s DIFF k
                                       ==> ((\i. g i x) --> h x)
                                           sequentially)
                              ==> (!x.
                                       lift
                                       (drop (hp x) rpow real_inv p) =
                                       h x)
                              ==> ((\k.
                                        integral s
                                        (\x.
                                             lift (drop (g k x) rpow p))) -->
                                   integral s hp)
                                  sequentially
                              ==> hp integrable_on s
                              ==> (!x.
                                       x IN s DIFF k
                                       ==> ((\k.
                                                 lift
                                                 (drop (g k x) rpow p)) -->
                                            hp x)
                                           sequentially)
                              ==> negligible k
                              ==> (!n x.
                                       real_le (real_of_num 0)
                                       (drop (g n x)))
                              ==> (!n. g n IN lspace s p)
                              ==> (!n. real_le (lnorm s p (g n)) M)
                              ==> (!x x'.
                                       vsum (0..x)
                                       (\i.
                                            lift (vector_norm (f i x'))) =
                                       g x x')
                              ==> ((\n.
                                        vsum (0..n)
                                        (\i.
                                             lift (vector_norm (f i x)))) -->
                                   h x)
                                  sequentially [112]
                              proof
                                assume x IN s DIFF k [113];
                                assume !x.
                                           x IN s DIFF k
                                           ==> ((\i. f i x) sums l x)
                                               (:num) [114];
                                assume !x.
                                           x IN s DIFF k
                                           ==> ((\i. g i x) --> h x)
                                               sequentially [115];
                                assume !x.
                                           lift
                                           (drop (hp x) rpow
                                            real_inv p) =
                                           h x [116];
                                assume ((\k.
                                             integral s
                                             (\x.
                                                  lift
                                                  (drop (g k x) rpow p))) -->
                                        integral s hp)
                                       sequentially [117];
                                assume hp integrable_on s [118];
                                assume !x.
                                           x IN s DIFF k
                                           ==> ((\k.
                                                     lift
                                                     (drop (g k x) rpow
                                                      p)) -->
                                                hp x)
                                               sequentially [119];
                                assume negligible k [120];
                                assume !n x.
                                           real_le (real_of_num 0)
                                           (drop (g n x)) [121];
                                assume !n. g n IN lspace s p [122];
                                assume !n. real_le (lnorm s p (g n)) M [123];
                                assume !x x'.
                                           vsum (0..x)
                                           (\i.
                                                lift
                                                (vector_norm (f i x'))) =
                                           g x x' [124];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [IN_DIFF]),5,4,3,7,9,124,123,122,121,120,119,118,117,116,115,114,113;
                              ((\n.
                                    vsum (0..n)
                                    (\i. lift (vector_norm (f i x)))) -->
                               h x)
                              sequentially [125]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [FUN_EQ_THM])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,112;
                              !m.
                                  n <= m
                                  ==> real_le
                                      (drop
                                      (vsum (0..n)
                                      (lift o
                                       (\a. vector_norm (f a x)))))
                                      (drop
                                      (vsum (0..m)
                                      (\i. lift (vector_norm (f i x))))) [126]
                              proof
                                let m be num;
                                n <= m
                                ==> real_le
                                    (drop
                                    (vsum (0..n)
                                    (lift o (\a. vector_norm (f a x)))))
                                    (drop
                                    (vsum (0..m)
                                    (\i. lift (vector_norm (f i x))))) [127]
                                proof
                                  assume n <= m [128];
                                  n <= m
                                  ==> (!x.
                                           0 <= x /\ x <= n
                                           ==> 0 <= x /\ x <= m) [129]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111;
                                  !x.
                                      0 <= x /\ x <= n
                                      ==> 0 <= x /\ x <= m [130]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "n:num <= m")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,128,129;
                                  FINITE (0..m) /\
                                  0..n SUBSET 0..m /\
                                  (!x'.
                                       x' IN (0..m) DIFF (0..n)
                                       ==> real_le (real_of_num 0)
                                           ((\x'. vector_norm (f x' x))
                                           x')) [131]
                                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_NUMSEG; NORM_POS_LE; FINITE_NUMSEG])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,128,130;
                                  real_le
                                  (sum (0..n)
                                  (\x'. vector_norm (f x' x)))
                                  (sum (0..m)
                                  (\x'. vector_norm (f x' x))) [132]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_SUBSET_SIMPLE),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,128,131;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DROP_VSUM; FINITE_NUMSEG; o_DEF; LIFT_DROP]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,128,132;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,127;
                              !n'.
                                  n <= n'
                                  ==> real_le
                                      (drop
                                      (vsum (0..n)
                                      (lift o
                                       (\a. vector_norm (f a x)))))
                                      (drop
                                      (vsum (0..n')
                                      (\i. lift (vector_norm (f i x))))) [133]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,126;
                              ?N.
                                  !n'.
                                      N <= n'
                                      ==> real_le
                                          (drop
                                          (vsum (0..n)
                                          (lift o
                                           (\a. vector_norm (f a x)))))
                                          (drop
                                          (vsum (0..n')
                                          (\i.
                                               lift
                                               (vector_norm (f i x))))) [134]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,133;
                              eventually
                              (\x'.
                                   real_le
                                   (drop
                                   (vsum (0..n)
                                   (lift o (\a. vector_norm (f a x)))))
                                   (drop
                                   (vsum (0..x')
                                   (\i. lift (vector_norm (f i x))))))
                              sequentially [135]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EVENTUALLY_SEQUENTIALLY]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,134;
                              ((\n.
                                    vsum (0..n)
                                    (\i. lift (vector_norm (f i x)))) -->
                               h x)
                              sequentially /\
                              eventually
                              (\x'.
                                   real_le
                                   (drop
                                   (vsum (0..n)
                                   (lift o (\a. vector_norm (f a x)))))
                                   (drop
                                   (vsum (0..x')
                                   (\i. lift (vector_norm (f i x))))))
                              sequentially [136]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,125,135;
                              ((\n.
                                    vsum (0..n)
                                    (\i. lift (vector_norm (f i x)))) -->
                               h x)
                              sequentially /\
                              ~trivial_limit sequentially /\
                              eventually
                              (\x'.
                                   real_le
                                   (drop
                                   (vsum (0..n)
                                   (lift o (\a. vector_norm (f a x)))))
                                   (drop
                                   ((\n.
                                         vsum (0..n)
                                         (\i.
                                              lift
                                              (vector_norm (f i x))))
                                   x')))
                              sequentially [137]
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,136;
                              ?f'.
                                  (f' --> h x) sequentially /\
                                  ~trivial_limit sequentially /\
                                  eventually
                                  (\x'.
                                       real_le
                                       (drop
                                       (vsum (0..n)
                                       (lift o
                                        (\a. vector_norm (f a x)))))
                                       (drop (f' x')))
                                  sequentially [138]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\n. vsum (0..n)\n                   (\\i. lift(norm((f:num->real^M->real^N) i x)))")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,137;
                              real_le
                              (drop
                              (vsum (0..n)
                              (lift o (\a. vector_norm (f a x)))))
                              (drop (h x)) [139]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ISPEC (parse_term "sequentially") LIM_DROP_LBOUND)),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,138;
                              real_le
                              (drop
                              (lift
                              (sum (0..n) (\a. vector_norm (f a x)))))
                              (drop (h x)) [140]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [LIFT_SUM; FINITE_NUMSEG]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,139;
                              real_le
                              (sum (0..n) (\a. vector_norm (f a x)))
                              (drop (h x)) [141]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM LIFT_DROP]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,140;
                              FINITE (0..n) /\
                              real_le
                              (sum (0..n)
                              (\a. vector_norm ((\i. f i x) a)))
                              (drop (h x)) [142]
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,141;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC VSUM_NORM_TRIANGLE),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,111,142;
                            (!n x.
                                 x IN s DIFF k
                                 ==> real_le
                                     (vector_norm
                                     (vsum (0..n) (\i. f i x)))
                                     (drop (h x)))
                            ==> l IN lspace s p /\
                                (!e.
                                     real_lt (real_of_num 0) e
                                     ==> eventually
                                         (\n.
                                              real_lt
                                              (lnorm s p
                                              (\x.
                                                   vector_sub
                                                   (vsum (0..n)
                                                   (\i. f i x))
                                                   (l x)))
                                              e)
                                         sequentially) [143]
                            proof
                              assume !n x.
                                         x IN s DIFF k
                                         ==> real_le
                                             (vector_norm
                                             (vsum (0..n) (\i. f i x)))
                                             (drop (h x)) [144];
                              !x.
                                  x IN s DIFF k
                                  ==> real_le (vector_norm (l x))
                                      (drop (h x)) [145]
                              proof
                                let x be real^M;
                                assume x IN s DIFF k [146];
                                !x'.
                                    (\x'.
                                         real_le
                                         (vector_norm
                                         (vsum ((:num) INTER (0..x'))
                                         (\i. f i x)))
                                         (drop (h x)))
                                    x' [147]
                                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [INTER_UNIV])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,146;
                                eventually
                                (\x'.
                                     real_le
                                     (vector_norm
                                     (vsum ((:num) INTER (0..x'))
                                     (\i. f i x)))
                                     (drop (h x)))
                                sequentially [148]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALWAYS_EVENTUALLY),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,146,147;
                                ~trivial_limit sequentially /\
                                ((\n.
                                      vsum ((:num) INTER (0..n))
                                      (\i. f i x)) -->
                                 l x)
                                sequentially /\
                                eventually
                                (\x'.
                                     real_le
                                     (vector_norm
                                     ((\n.
                                           vsum ((:num) INTER (0..n))
                                           (\i. f i x))
                                     x'))
                                     (drop (h x)))
                                sequentially [149]
                                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_DIFF; GSYM sums; TRIVIAL_LIMIT_SEQUENTIALLY])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,146,148;
                                ?f.
                                    ~trivial_limit sequentially /\
                                    (f --> l x) sequentially /\
                                    eventually
                                    (\x'.
                                         real_le (vector_norm (f x'))
                                         (drop (h x)))
                                    sequentially [150]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\n. vsum ((:num) INTER (0..n))\n                         (\\i. (f:num->real^M->real^N) i x)")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,146,149;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ISPEC (parse_term "sequentially") LIM_NORM_UBOUND)),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,146,150;
                              (!x.
                                   x IN s DIFF k
                                   ==> real_le (vector_norm (l x))
                                       (drop (h x)))
                              ==> l IN lspace s p /\
                                  (!e.
                                       real_lt (real_of_num 0) e
                                       ==> eventually
                                           (\n.
                                                real_lt
                                                (lnorm s p
                                                (\x.
                                                     vector_sub
                                                     (vsum (0..n)
                                                     (\i. f i x))
                                                     (l x)))
                                                e)
                                           sequentially) [151]
                              proof
                                assume !x.
                                           x IN s DIFF k
                                           ==> real_le
                                               (vector_norm (l x))
                                               (drop (h x)) [152];
                                !n.
                                    (\x.
                                         vsum ((:num) INTER (0..n))
                                         (\i. f i x)) measurable_on
                                    s [153]
                                proof
                                  let n be num;
                                  (!x.
                                       x IN s DIFF k
                                       ==> real_le (vector_norm (l x))
                                           (drop (h x)))
                                  ==> (!n x.
                                           x IN s DIFF k
                                           ==> real_le
                                               (vector_norm
                                               (vsum (0..n)
                                               (\i. f i x)))
                                               (drop (h x)))
                                  ==> (!x.
                                           x IN s DIFF k
                                           ==> ((\i. f i x) sums l x)
                                               (:num))
                                  ==> (!x.
                                           x IN s DIFF k
                                           ==> ((\i. g i x) --> h x)
                                               sequentially)
                                  ==> (\x.
                                           lift
                                           (drop (hp x) rpow
                                            real_inv p)) =
                                      h
                                  ==> ((\k.
                                            integral s
                                            (\x.
                                                 lift
                                                 (drop (g k x) rpow p))) -->
                                       integral s hp)
                                      sequentially
                                  ==> hp integrable_on s
                                  ==> (!x.
                                           x IN s DIFF k
                                           ==> ((\k.
                                                     lift
                                                     (drop (g k x) rpow
                                                      p)) -->
                                                hp x)
                                               sequentially)
                                  ==> negligible k
                                  ==> (!n x.
                                           real_le (real_of_num 0)
                                           (drop (g n x)))
                                  ==> (!n.
                                           g n measurable_on s /\
                                           (\x.
                                                lift
                                                (vector_norm (g n x) rpow
                                                 p)) integrable_on
                                           s)
                                  ==> (!n. real_le (lnorm s p (g n)) M)
                                  ==> (\n x.
                                           vsum (0..n)
                                           (\i.
                                                lift
                                                (vector_norm (f i x)))) =
                                      g
                                  ==> ((\i. lnorm s p (f i)) real_sums
                                       M)
                                      (:num)
                                  ==> real_infsum (:num)
                                      (\i. lnorm s p (f i)) =
                                      M
                                  ==> real_summable (:num)
                                      (\i. lnorm s p (f i))
                                  ==> (!i.
                                           f i measurable_on s /\
                                           (\x.
                                                lift
                                                (vector_norm (f i x) rpow
                                                 p)) integrable_on
                                           s)
                                  ==> FINITE (0..n) /\
                                      (!i.
                                           i IN 0..n
                                           ==> f i measurable_on s) [154]
                                  proof
                                    assume !x.
                                               x IN s DIFF k
                                               ==> real_le
                                                   (vector_norm (l x))
                                                   (drop (h x)) [155];
                                    assume !n x.
                                               x IN s DIFF k
                                               ==> real_le
                                                   (vector_norm
                                                   (vsum (0..n)
                                                   (\i. f i x)))
                                                   (drop (h x)) [156];
                                    assume !x.
                                               x IN s DIFF k
                                               ==> ((\i. f i x) sums
                                                    l x)
                                                   (:num) [157];
                                    assume !x.
                                               x IN s DIFF k
                                               ==> ((\i. g i x) -->
                                                    h x)
                                                   sequentially [158];
                                    assume (\x.
                                                lift
                                                (drop (hp x) rpow
                                                 real_inv p)) =
                                           h [159];
                                    assume ((\k.
                                                 integral s
                                                 (\x.
                                                      lift
                                                      (drop (g k x) rpow
                                                       p))) -->
                                            integral s hp)
                                           sequentially [160];
                                    assume hp integrable_on s [161];
                                    assume !x.
                                               x IN s DIFF k
                                               ==> ((\k.
                                                         lift
                                                         (drop (g k x) rpow
                                                          p)) -->
                                                    hp x)
                                                   sequentially [162];
                                    assume negligible k [163];
                                    assume !n x.
                                               real_le (real_of_num 0)
                                               (drop (g n x)) [164];
                                    assume !n.
                                               g n measurable_on s /\
                                               (\x.
                                                    lift
                                                    (vector_norm
                                                     (g n x) rpow
                                                     p)) integrable_on
                                               s [165];
                                    assume !n.
                                               real_le
                                               (lnorm s p (g n))
                                               M [166];
                                    assume (\n x.
                                                vsum (0..n)
                                                (\i.
                                                     lift
                                                     (vector_norm
                                                     (f i x)))) =
                                           g [167];
                                    assume ((\i. lnorm s p (f i)) real_sums
                                            M)
                                           (:num) [168];
                                    assume real_infsum (:num)
                                           (\i. lnorm s p (f i)) =
                                           M [169];
                                    assume real_summable (:num)
                                           (\i. lnorm s p (f i)) [170];
                                    assume !i.
                                               f i measurable_on s /\
                                               (\x.
                                                    lift
                                                    (vector_norm
                                                     (f i x) rpow
                                                     p)) integrable_on
                                               s [171];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [FINITE_NUMSEG]),5,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155;
                                  FINITE (0..n) /\
                                  (!i.
                                       i IN 0..n
                                       ==> f i measurable_on s) [172]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [lspace; IN_ELIM_THM])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,154;
                                  (\x. vsum (0..n) (\i. f i x)) measurable_on
                                  s [173]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_ON_VSUM),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,172;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTER_UNIV]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,173;
                                (!n.
                                     (\x.
                                          vsum ((:num) INTER (0..n))
                                          (\i. f i x)) measurable_on
                                     s) /\
                                (!x.
                                     x IN s DIFF k
                                     ==> ((\n.
                                               vsum
                                               ((:num) INTER (0..n))
                                               (\i. f i x)) -->
                                          l x)
                                         sequentially) [174]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM sums]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,153;
                                (!n.
                                     (\x. vsum (0..n) (\i. f i x)) measurable_on
                                     s) /\
                                (!x.
                                     x IN s DIFF k
                                     ==> ((\n. vsum (0..n) (\i. f i x)) -->
                                          l x)
                                         sequentially) [175]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SET_RULE (parse_term "0..n = UNIV INTER (0..n)")]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,174;
                                (!n.
                                     (\n x. vsum (0..n) (\i. f i x)) n measurable_on
                                     s) /\
                                negligible k /\
                                (!x.
                                     x IN s DIFF k
                                     ==> ((\n.
                                               (\n x.
                                                    vsum (0..n)
                                                    (\i. f i x))
                                               n
                                               x) -->
                                          l x)
                                         sequentially) [176]
                                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,175;
                                ?k.
                                    (!n.
                                         (\n x.
                                              vsum (0..n) (\i. f i x))
                                         n measurable_on
                                         s) /\
                                    negligible k /\
                                    (!x.
                                         x IN s DIFF k
                                         ==> ((\n.
                                                   (\n x.
                                                        vsum (0..n)
                                                        (\i. f i x))
                                                   n
                                                   x) -->
                                              l x)
                                             sequentially) [177]
                                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:real^M->bool"))),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,176;
                                ?f k.
                                    (!n. f n measurable_on s) /\
                                    negligible k /\
                                    (!x.
                                         x IN s DIFF k
                                         ==> ((\n. f n x) --> l x)
                                             sequentially) [178]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "\\n x. vsum (0..n) (\\i. (f:num->real^M->real^N) i x)")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,177;
                                l measurable_on s [179]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_ON_LIMIT),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,178;
                                l measurable_on s
                                ==> (\x.
                                         lift
                                         (vector_norm (l x) rpow p)) integrable_on
                                    s [180]
                                proof
                                  assume l measurable_on s [181];
                                  negligible k /\
                                  (!x.
                                       x IN s DIFF k
                                       ==> (\x.
                                                if x IN k
                                                then lift
                                                     (vector_norm (l x) rpow
                                                      p)
                                                else hp x)
                                           x =
                                           hp x) [182]
                                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [IN_DIFF])),5,4,3,7,9,11,23,31,37,70,69,67,72,88,109,144,152,181;
                                  ?s'.
                                      negligible s' /\
                                      (!x.
                                           x IN s DIFF s'
                                           ==> (\x.
                                                    if x IN k
                                                    then lift
                                                         (vector_norm
                                                          (l x) rpow
                                                          p)
                                                    else hp x)
                                               x =
                                               hp x) [183]
                                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:real^M->bool"))),5,4,3,7,9,11,23,31,37,70,69,67,72,88,109,144,152,181,182;
                                  hp integrable_on s
                                  ==> (\x.
                                           if x IN k
                                           then lift
                                                (vector_norm (l x) rpow
                                                 p)
                                           else hp x) integrable_on
                                      s [184]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_SPIKE),5,4,3,7,9,11,23,31,37,70,69,67,72,88,109,144,152,181,183;
                                  (\x.
                                       if x IN k
                                       then lift
                                            (vector_norm (l x) rpow p)
                                       else hp x) integrable_on
                                  s [185]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(hp:real^M->real^1) integrable_on s")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,184;
                                  !x.
                                      x IN s
                                      ==> real_le
                                          (vector_norm (l x) rpow p)
                                          (drop
                                          (if x IN k
                                           then lift
                                                (vector_norm (l x) rpow
                                                 p)
                                           else hp x)) [186]
                                  proof
                                    let x be real^M;
                                    x IN s
                                    ==> real_le
                                        (vector_norm (l x) rpow p)
                                        (drop
                                        (if x IN k
                                         then lift
                                              (vector_norm (l x) rpow
                                               p)
                                         else hp x)) [187]
                                    proof
                                      assume x IN s [188];
                                      x IN k
                                      ==> real_le
                                          (vector_norm (l x) rpow p)
                                          (drop
                                          (lift
                                          (vector_norm (l x) rpow p))) [189]
                                      proof
                                        assume x IN k [190];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [LIFT_DROP; REAL_LE_REFL]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,190;
                                      ~(x IN k)
                                      ==> real_le
                                          (vector_norm (l x) rpow p)
                                          (drop (hp x)) [191]
                                      proof
                                        assume ~(x IN k) [192];
                                        real_le (real_of_num 0) p [193]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192;
                                        real_le (real_of_num 0)
                                        (vector_norm (l x)) /\
                                        real_le (vector_norm (l x))
                                        (drop (h x)) /\
                                        real_le (real_of_num 0) p [194]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NORM_POS_LE; IN_DIFF]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,193;
                                        real_le
                                        (vector_norm (l x) rpow p)
                                        (drop (h x) rpow p) [195]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RPOW_LE2),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,194;
                                        eventually
                                        (\x'.
                                             real_le (real_of_num 0)
                                             (drop
                                             (lift
                                             (drop (g x' x) rpow p))))
                                        sequentially [196]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LIFT_DROP; RPOW_POS_LE; EVENTUALLY_TRUE]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192;
                                        ((\k.
                                              lift
                                              (drop (g k x) rpow p)) -->
                                         hp x)
                                        sequentially /\
                                        ~trivial_limit sequentially /\
                                        eventually
                                        (\x'.
                                             real_le (real_of_num 0)
                                             (drop
                                             ((\k.
                                                   lift
                                                   (drop (g k x) rpow
                                                    p))
                                             x')))
                                        sequentially [197]
                                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_DIFF; TRIVIAL_LIMIT_SEQUENTIALLY])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,196;
                                        ?f.
                                            (f --> hp x) sequentially /\
                                            ~trivial_limit sequentially /\
                                            eventually
                                            (\x.
                                                 real_le
                                                 (real_of_num 0)
                                                 (drop (f x)))
                                            sequentially [198]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\k. lift(drop((g:num->real^M->real^1) k x) rpow p)")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,197;
                                        real_le (real_of_num 0)
                                        (drop (hp x)) [199]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ISPEC (parse_term "sequentially") LIM_DROP_LBOUND)),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,198;
                                        drop (hp x) rpow
                                        real_inv p rpow
                                        p =
                                        drop (hp x) rpow
                                        real_mul (real_inv p) p [200]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RPOW_RPOW),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,199;
                                        drop (hp x) rpow
                                        (real_of_num 1) =
                                        real_pow (drop (hp x)) 1 [201]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [RPOW_POW]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192;
                                        drop (hp x) rpow
                                        real_mul (real_inv p) p =
                                        real_pow (drop (hp x)) 1 [202]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_MUL_LINV; REAL_ARITH (parse_term "&1 <= p ==> ~(p = &0)")]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,201;
                                        drop (hp x) rpow
                                        real_inv p rpow
                                        p =
                                        drop (hp x) rpow
                                        real_mul (real_inv p) p /\
                                        drop (hp x) rpow
                                        real_mul (real_inv p) p =
                                        real_pow (drop (hp x)) 1 [203]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,200,202;
                                        ?y.
                                            drop (hp x) rpow
                                            real_inv p rpow
                                            p =
                                            y /\
                                            y =
                                            real_pow (drop (hp x)) 1 [204]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "drop(hp(x:real^M)) rpow (inv p * p)")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,203;
                                        drop (hp x) rpow
                                        real_inv p rpow
                                        p =
                                        real_pow (drop (hp x)) 1 [205]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,204;
                                        real_le
                                        (drop (hp x) rpow
                                         real_inv p rpow
                                         p)
                                        (drop (hp x)) [206]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x = y pow 1 ==> x <= y"))),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,205;
                                        real_le
                                        (drop
                                         (lift
                                         (drop (hp x) rpow real_inv p)) rpow
                                         p)
                                        (drop (hp x)) [207]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIFT_DROP]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,206;
                                        real_le (drop (h x) rpow p)
                                        (drop (hp x)) [208]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "h"),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,207;
                                        real_le
                                        (vector_norm (l x) rpow p)
                                        (drop (h x) rpow p) /\
                                        real_le (drop (h x) rpow p)
                                        (drop (hp x)) [209]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,195,208;
                                        ?y.
                                            real_le
                                            (vector_norm (l x) rpow p)
                                            y /\
                                            real_le y (drop (hp x)) [210]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "drop(h(x:real^M)) rpow p")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,209;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,192,210;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,188,189,191;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,187;
                                  !x.
                                      x IN s
                                      ==> real_le
                                          (vector_norm
                                          (lift
                                          (vector_norm (l x) rpow p)))
                                          (drop
                                          (if x IN k
                                           then lift
                                                (vector_norm (l x) rpow
                                                 p)
                                           else hp x)) [211]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_LIFT; REAL_ABS_RPOW; REAL_ABS_NORM]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,186;
                                  (\x.
                                       if x IN k
                                       then lift
                                            (vector_norm (l x) rpow p)
                                       else hp x) integrable_on
                                  s /\
                                  (!x.
                                       x IN s
                                       ==> real_le
                                           (vector_norm
                                           (lift
                                           (vector_norm (l x) rpow p)))
                                           (drop
                                           (if x IN k
                                            then lift
                                                 (vector_norm (l x) rpow
                                                  p)
                                            else hp x))) [212]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,185,211;
                                  (\x. lift (vector_norm (l x) rpow p)) measurable_on
                                  s /\
                                  (\x.
                                       if x IN k
                                       then lift
                                            (vector_norm (l x) rpow p)
                                       else hp x) integrable_on
                                  s /\
                                  (!x.
                                       x IN s
                                       ==> real_le
                                           (vector_norm
                                           ((\x.
                                                 lift
                                                 (vector_norm (l x) rpow
                                                  p))
                                           x))
                                           (drop
                                           ((\x.
                                                 if x IN k
                                                 then lift
                                                      (vector_norm
                                                       (l x) rpow
                                                       p)
                                                 else hp x)
                                           x))) [213]
                                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [MEASURABLE_ON_LIFT_RPOW;
  MEASURABLE_ON_NORM;
  ETA_AX;
  REAL_ARITH (parse_term "&1 <= p ==> &0 < p")])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,212;
                                  ?g.
                                      (\x.
                                           lift
                                           (vector_norm (l x) rpow p)) measurable_on
                                      s /\
                                      g integrable_on s /\
                                      (!x.
                                           x IN s
                                           ==> real_le
                                               (vector_norm
                                               ((\x.
                                                     lift
                                                     (vector_norm (l x) rpow
                                                      p))
                                               x))
                                               (drop (g x))) [214]
                                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x. if x IN k then lift(norm(l x:real^N) rpow p)\n          else (hp:real^M->real^1) x"))),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,213;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,181,214;
                                l measurable_on s /\
                                (l measurable_on s
                                 ==> (\x.
                                          lift
                                          (vector_norm (l x) rpow p)) integrable_on
                                     s) [215]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,179,180;
                                l measurable_on s /\
                                (\x. lift (vector_norm (l x) rpow p)) integrable_on
                                s [216]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,215;
                                l IN lspace s p [217]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [lspace; IN_ELIM_THM]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,216;
                                l IN lspace s p
                                ==> (!e.
                                         real_lt (real_of_num 0) e
                                         ==> eventually
                                             (\n.
                                                  real_lt
                                                  (lnorm s p
                                                  (\x.
                                                       vector_sub
                                                       (vsum (0..n)
                                                       (\i. f i x))
                                                       (l x)))
                                                  e)
                                             sequentially) [218]
                                proof
                                  assume l IN lspace s p [219];
                                  !x.
                                      x IN s DIFF k
                                      ==> real_le (real_of_num 0)
                                          (drop (h x)) [220]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LE_TRANS; NORM_POS_LE]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219;
                                  (!x.
                                       x IN s DIFF k
                                       ==> real_le (real_of_num 0)
                                           (drop (h x)))
                                  ==> (!e.
                                           real_lt (real_of_num 0) e
                                           ==> eventually
                                               (\n.
                                                    real_lt
                                                    (lnorm s p
                                                    (\x.
                                                         vector_sub
                                                         (vsum (0..n)
                                                         (\i. f i x))
                                                         (l x)))
                                                    e)
                                               sequentially) [221]
                                  proof
                                    assume !x.
                                               x IN s DIFF k
                                               ==> real_le
                                                   (real_of_num 0)
                                                   (drop (h x)) [222];
                                    !x.
                                        x IN s DIFF k
                                        ==> real_le (real_of_num 0)
                                            (drop (hp x)) [223]
                                    proof
                                      let x be real^M;
                                      assume x IN s DIFF k [224];
                                      eventually (\x. T) sequentially [225]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [EVENTUALLY_TRUE]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,224;
                                      ((\k. lift (drop (g k x) rpow p)) -->
                                       hp x)
                                      sequentially /\
                                      ~trivial_limit sequentially /\
                                      eventually
                                      (\x'.
                                           real_le (real_of_num 0)
                                           (drop
                                           ((\k.
                                                 lift
                                                 (drop (g k x) rpow p))
                                           x')))
                                      sequentially [226]
                                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [TRIVIAL_LIMIT_SEQUENTIALLY; LIFT_DROP; RPOW_POS_LE])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,224,225;
                                      ?f.
                                          (f --> hp x) sequentially /\
                                          ~trivial_limit sequentially /\
                                          eventually
                                          (\x.
                                               real_le (real_of_num 0)
                                               (drop (f x)))
                                          sequentially [227]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\k. lift(drop((g:num->real^M->real^1) k x) rpow p)")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,224,226;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ISPEC (parse_term "sequentially") LIM_DROP_LBOUND)),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,224,227;
                                    (!x.
                                         x IN s DIFF k
                                         ==> real_le (real_of_num 0)
                                             (drop (hp x)))
                                    ==> (!e.
                                             real_lt (real_of_num 0) e
                                             ==> eventually
                                                 (\n.
                                                      real_lt
                                                      (lnorm s p
                                                      (\x.
                                                           vector_sub
                                                           (vsum (0..n)
                                                           (\i. f i x))
                                                           (l x)))
                                                      e)
                                                 sequentially) [228]
                                    proof
                                      assume !x.
                                                 x IN s DIFF k
                                                 ==> real_le
                                                     (real_of_num 0)
                                                     (drop (hp x)) [229];
                                      !n.
                                          (\x.
                                               lift
                                               (vector_norm
                                                (vector_sub
                                                 (vsum (0..n)
                                                 (\i. f i x))
                                                (l x)) rpow
                                                p)) integrable_on
                                          s DIFF k [230]
                                      proof
                                        let n be num;
                                        s DIFF (s DIFF k) UNION
                                        s DIFF k DIFF s SUBSET
                                        k [231]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),5,4,3,7,9,11,23,31,37,69,68,67,72,88,109,144,152,219,222,229;
                                        negligible
                                        (s DIFF (s DIFF k) UNION
                                         s DIFF k DIFF s) [232]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] NEGLIGIBLE_SUBSET)))),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,231;
                                        real_le (real_of_num 0) p [233]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229;
                                        real_lt (real_of_num 0) p [234]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229;
                                        real_lt (real_of_num 0) p /\
                                        FINITE (0..n) /\
                                        (!i.
                                             i IN 0..n
                                             ==> f i IN lspace s p) [235]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_NUMSEG]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,234;
                                        (\x. vsum (0..n) (\i. f i x)) IN
                                        lspace s p [236]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LSPACE_VSUM),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,235;
                                        real_le (real_of_num 0) p /\
                                        (\x. vsum (0..n) (\i. f i x)) IN
                                        lspace s p [237]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,233,236;
                                        real_le (real_of_num 0) p /\
                                        (\x. vsum (0..n) (\i. f i x)) IN
                                        lspace s p /\
                                        l IN lspace s p [238]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ETA_AX]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,237;
                                        (\x.
                                             vector_sub
                                             (vsum (0..n) (\i. f i x))
                                             (l x)) IN
                                        lspace s p [239]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LSPACE_SUB),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,238;
                                        (\x.
                                             lift
                                             (vector_norm
                                              (vector_sub
                                               (vsum (0..n)
                                               (\i. f i x))
                                              (l x)) rpow
                                              p)) integrable_on
                                        s [240]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LSPACE_IMP_INTEGRABLE),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,239;
                                        negligible
                                        (s DIFF (s DIFF k) UNION
                                         s DIFF k DIFF s) /\
                                        (\x.
                                             lift
                                             (vector_norm
                                              (vector_sub
                                               (vsum (0..n)
                                               (\i. f i x))
                                              (l x)) rpow
                                              p)) integrable_on
                                        s [241]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,232,240;
                                        ?s'.
                                            negligible
                                            (s' DIFF (s DIFF k) UNION
                                             s DIFF k DIFF s') /\
                                            (\x.
                                                 lift
                                                 (vector_norm
                                                  (vector_sub
                                                   (vsum (0..n)
                                                   (\i. f i x))
                                                  (l x)) rpow
                                                  p)) integrable_on
                                            s' [242]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:real^M->bool")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,241;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_IMP] INTEGRABLE_SPIKE_SET)),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,242;
                                      !k'.
                                          (\x.
                                               lift
                                               (vector_norm
                                                (vector_sub
                                                 (vsum (0..k')
                                                 (\i. f i x))
                                                (l x)) rpow
                                                p)) integrable_on
                                          s DIFF k [243]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,230;
                                      s DIFF (s DIFF k) UNION
                                      s DIFF k DIFF s SUBSET
                                      k [244]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),5,4,3,7,9,11,23,31,37,69,67,72,88,109,144,152,219,222,229;
                                      negligible
                                      (s DIFF (s DIFF k) UNION
                                       s DIFF k DIFF s) [245]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] NEGLIGIBLE_SUBSET)))),5,4,3,7,9,11,23,31,37,70,69,67,72,88,109,144,152,219,222,229,244;
                                      hp integrable_on s
                                      ==> hp integrable_on s DIFF k [246]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_SPIKE_SET),5,4,3,7,9,11,23,31,37,70,69,67,72,88,109,144,152,219,222,229,245;
                                      hp integrable_on s DIFF k [247]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(hp:real^M->real^1) integrable_on s")),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,246;
                                      (!x.
                                           x IN s DIFF k
                                           ==> lift
                                               (drop (hp x) rpow
                                                (real_of_num 1)) =
                                               hp x) /\
                                      hp integrable_on s DIFF k [248]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIFT_DROP; RPOW_POW; REAL_POW_1]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,247;
                                      (!x.
                                           x IN s DIFF k
                                           ==> lift
                                               (drop (hp x) rpow
                                                real_mul (real_inv p) p) =
                                               hp x) /\
                                      hp integrable_on s DIFF k [249]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_MUL_LINV; REAL_ARITH (parse_term "&1 <= p ==> ~(p = &0)")]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,248;
                                      ((negligible :(real^M->bool)->bool)
                                       {} /\
                                       (!x.
                                            x IN s DIFF k DIFF {}
                                            ==> (\x.
                                                     lift
                                                     (drop (hp x) rpow
                                                      real_inv p rpow
                                                      p))
                                                x =
                                                hp x)) /\
                                      hp integrable_on s DIFF k [250]
                                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIFF_EMPTY; NEGLIGIBLE_EMPTY; RPOW_RPOW])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,249;
                                      ?s'.
                                          (negligible s' /\
                                           (!x.
                                                x IN s DIFF k DIFF s'
                                                ==> (\x.
                                                         lift
                                                         (drop (hp x) rpow
                                                          real_inv p rpow
                                                          p))
                                                    x =
                                                    hp x)) /\
                                          hp integrable_on s DIFF k [251]
                                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{}:real^M->bool"))),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,250;
                                      ?f s'.
                                          (negligible s' /\
                                           (!x.
                                                x IN s DIFF k DIFF s'
                                                ==> (\x.
                                                         lift
                                                         (drop (hp x) rpow
                                                          real_inv p rpow
                                                          p))
                                                    x =
                                                    f x)) /\
                                          f integrable_on s DIFF k [252]
                                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "hp:real^M->real^1"))),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,251;
                                      (\x.
                                           lift
                                           (drop (hp x) rpow
                                            real_inv p rpow
                                            p)) integrable_on
                                      s DIFF k [253]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_IMP] INTEGRABLE_SPIKE)),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,252;
                                      (\x.
                                           lift
                                           (drop
                                            (lift
                                            (drop (hp x) rpow
                                             real_inv p)) rpow
                                            p)) integrable_on
                                      s DIFF k [254]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIFT_DROP]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,253;
                                      (\x. lift (drop (h x) rpow p)) integrable_on
                                      s DIFF k [255]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "h"),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,254;
                                      (\x.
                                           (real_of_num 2) rpow p %
                                           lift (drop (h x) rpow p)) integrable_on
                                      s DIFF k [256]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_CMUL),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,255;
                                      !k' x.
                                          x IN s DIFF k
                                          ==> real_le
                                              (vector_norm
                                              (lift
                                              (vector_norm
                                               (vector_sub
                                                (vsum (0..k')
                                                (\i. f i x))
                                               (l x)) rpow
                                               p)))
                                              (real_mul (real_of_num 2)
                                               (drop (h x)) rpow
                                               p) [257]
                                      proof
                                        let k' be num;
                                        let x be real^M;
                                        assume x IN s DIFF k [258];
                                        real_le
                                        (vector_norm
                                        (vsum (0..k') (\i. f i x)))
                                        (drop (h x)) /\
                                        real_le (vector_norm (l x))
                                        (drop (h x)) [259]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,258;
                                        real_le
                                        (vector_norm
                                        (vector_sub
                                         (vsum (0..k') (\i. f i x))
                                        (l x)))
                                        (real_mul (real_of_num 2)
                                        (drop (h x))) [260]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NORM_ARITH
     (parse_term
        "norm(x:real^N) <= a /\\ norm(y) <= a ==> norm(x - y) <= &2 * a"))),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,258,259;
                                        real_le (real_of_num 0) p [261]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,258;
                                        real_le
                                        (vector_norm
                                        (vector_sub
                                         (vsum (0..k') (\i. f i x))
                                        (l x)))
                                        (real_mul (real_of_num 2)
                                        (drop (h x))) /\
                                        real_le (real_of_num 0) p [262]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,258,260,261;
                                        real_le (real_of_num 0)
                                        (vector_norm
                                        (vector_sub
                                         (vsum (0..k') (\i. f i x))
                                        (l x))) /\
                                        real_le
                                        (vector_norm
                                        (vector_sub
                                         (vsum (0..k') (\i. f i x))
                                        (l x)))
                                        (real_mul (real_of_num 2)
                                        (drop (h x))) /\
                                        real_le (real_of_num 0) p [263]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_POS_LE]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,258,262;
                                        real_le
                                        (vector_norm
                                         (vector_sub
                                          (vsum (0..k') (\i. f i x))
                                         (l x)) rpow
                                         p)
                                        (real_mul (real_of_num 2)
                                         (drop (h x)) rpow
                                         p) [264]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RPOW_LE2),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,258,263;
                                        real_le
                                        (real_abs
                                        (drop
                                        (lift
                                        (vector_norm
                                         (vector_sub
                                          (vsum (0..k') (\i. f i x))
                                         (l x)) rpow
                                         p))))
                                        (real_mul (real_of_num 2)
                                         (drop (h x)) rpow
                                         p) [265]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_NORM; LIFT_DROP; REAL_ABS_RPOW]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,258,264;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_REAL; GSYM drop]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,258,265;
                                      !k' x.
                                          x IN s DIFF k
                                          ==> real_le
                                              (vector_norm
                                              (lift
                                              (vector_norm
                                               (vector_sub
                                                (vsum (0..k')
                                                (\i. f i x))
                                               (l x)) rpow
                                               p)))
                                              (real_mul (real_of_num 2)
                                               (drop (h x)) rpow
                                               p) [266]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,257;
                                      !k' x.
                                          x IN s DIFF k
                                          ==> real_le
                                              (vector_norm
                                              (lift
                                              (vector_norm
                                               (vector_sub
                                                (vsum (0..k')
                                                (\i. f i x))
                                               (l x)) rpow
                                               p)))
                                              (drop
                                              ((real_of_num 2) rpow p %
                                               lift (drop (h x) rpow p))) [267]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DROP_CMUL; GSYM RPOW_MUL; LIFT_DROP]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,266;
                                      !x.
                                          x IN s DIFF k
                                          ==> ((\k.
                                                    lift
                                                    (vector_norm
                                                     (vector_sub
                                                      (vsum (0..k)
                                                      (\i. f i x))
                                                     (l x)) rpow
                                                     p)) -->
                                               vec 0)
                                              sequentially [268]
                                      proof
                                        let x be real^M;
                                        x IN s DIFF k
                                        ==> ((\k.
                                                  lift
                                                  (vector_norm
                                                   (vector_sub
                                                    (vsum (0..k)
                                                    (\i. f i x))
                                                   (l x)) rpow
                                                   p)) -->
                                             vec 0)
                                            sequentially [269]
                                        proof
                                          assume x IN s DIFF k [270];
                                          x IN s DIFF k
                                          ==> (!x.
                                                   x IN s DIFF k
                                                   ==> real_le
                                                       (real_of_num 0)
                                                       (drop (hp x)))
                                          ==> (!x.
                                                   x IN s DIFF k
                                                   ==> real_le
                                                       (real_of_num 0)
                                                       (drop (h x)))
                                          ==> l IN lspace s p
                                          ==> (!x.
                                                   x IN s DIFF k
                                                   ==> real_le
                                                       (vector_norm
                                                       (l x))
                                                       (drop (h x)))
                                          ==> (!n x.
                                                   x IN s DIFF k
                                                   ==> real_le
                                                       (vector_norm
                                                       (vsum (0..n)
                                                       (\i. f i x)))
                                                       (drop (h x)))
                                          ==> (!x.
                                                   x IN s DIFF k
                                                   ==> ((\n.
                                                             vsum
                                                             (0..n)
                                                             (\i.
                                                              f i x)) -->
                                                        l x)
                                                       sequentially)
                                          ==> ((\x'.
                                                    vsum (0..x')
                                                    (\i. f i x)) -->
                                               l x)
                                              sequentially [271]
                                          proof
                                            assume x IN s DIFF k [272];
                                            assume !x.
                                                       x IN s DIFF k
                                                       ==> real_le
                                                           (real_of_num 0)
                                                           (drop
                                                           (hp x)) [273];
                                            assume !x.
                                                       x IN s DIFF k
                                                       ==> real_le
                                                           (real_of_num 0)
                                                           (drop (h x)) [274];
                                            assume l IN lspace s p [275];
                                            assume !x.
                                                       x IN s DIFF k
                                                       ==> real_le
                                                           (vector_norm
                                                           (l x))
                                                           (drop (h x)) [276];
                                            assume !n x.
                                                       x IN s DIFF k
                                                       ==> real_le
                                                           (vector_norm
                                                           (vsum (0..n)
                                                           (\i. f i x)))
                                                           (drop (h x)) [277];
                                            assume !x.
                                                       x IN s DIFF k
                                                       ==> ((\n.
                                                              vsum
                                                              (0..n)
                                                              (\i.
                                                              f i x)) -->
                                                            l x)
                                                           sequentially [278];
                                          qed
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,278,277,276,275,274,273,272;
                                          ((\x'.
                                                vsum (0..x')
                                                (\i. f i x)) -->
                                           l x)
                                          sequentially [279]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [sums; INTER_UNIV])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,270,271;
                                          ((\x'.
                                                vector_sub
                                                (vsum (0..x')
                                                (\i. f i x))
                                                (l x)) -->
                                           vec 0)
                                          sequentially [280]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM LIM_NULL]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,270,279;
                                          ((\x'.
                                                lift
                                                (vector_norm
                                                (vector_sub
                                                 (vsum (0..x')
                                                 (\i. f i x))
                                                (l x)))) -->
                                           vec 0)
                                          sequentially [281]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM LIM_NULL_NORM]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,270,280;
                                          (lift o
                                           (\k.
                                                vector_norm
                                                (vector_sub
                                                 (vsum (0..k)
                                                 (\i. f i x))
                                                (l x))) -->
                                           vec 0)
                                          sequentially [282]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_DEF]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,270,281;
                                          real_lt (real_of_num 0) p [283]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,270;
                                          (lift o
                                           (\k.
                                                vector_norm
                                                (vector_sub
                                                 (vsum (0..k)
                                                 (\i. f i x))
                                                (l x))) -->
                                           vec 0)
                                          sequentially /\
                                          real_lt (real_of_num 0) p [284]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,270,282,283;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LIM_NULL_RPOW),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,270,284;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,269;
                                      (!k'.
                                           (\x.
                                                lift
                                                (vector_norm
                                                 (vector_sub
                                                  (vsum (0..k')
                                                  (\i. f i x))
                                                 (l x)) rpow
                                                 p)) integrable_on
                                           s DIFF k) /\
                                      (\x.
                                           (real_of_num 2) rpow p %
                                           lift (drop (h x) rpow p)) integrable_on
                                      s DIFF k /\
                                      (!k' x.
                                           x IN s DIFF k
                                           ==> real_le
                                               (vector_norm
                                               (lift
                                               (vector_norm
                                                (vector_sub
                                                 (vsum (0..k')
                                                 (\i. f i x))
                                                (l x)) rpow
                                                p)))
                                               (drop
                                               ((real_of_num 2) rpow p %
                                                lift
                                                (drop (h x) rpow p)))) /\
                                      (!x.
                                           x IN s DIFF k
                                           ==> ((\k.
                                                     lift
                                                     (vector_norm
                                                      (vector_sub
                                                       (vsum (0..k)
                                                       (\i. f i x))
                                                      (l x)) rpow
                                                      p)) -->
                                                vec 0)
                                               sequentially) [285]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,243,256,267,268;
                                      real_lt (real_of_num 0) p [286]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229;
                                      !e.
                                          (real_lt (real_of_num 0) e
                                           ==> eventually
                                               (\x.
                                                    real_lt
                                                    (real_abs
                                                    (drop
                                                     (integral
                                                      (s DIFF k)
                                                     (\x'.
                                                          lift
                                                          (vector_norm
                                                           (vector_sub
                                                            (vsum
                                                             (0..x)
                                                            (\i.
                                                              f i x'))
                                                           (l x')) rpow
                                                           p))) rpow
                                                     real_inv p))
                                                    e)
                                               sequentially)
                                          ==> real_lt (real_of_num 0) e
                                          ==> eventually
                                              (\n.
                                                   real_lt
                                                   (drop
                                                    (integral s
                                                    (\x.
                                                         lift
                                                         (vector_norm
                                                          (vector_sub
                                                           (vsum (0..n)
                                                           (\i. f i x))
                                                          (l x)) rpow
                                                          p))) rpow
                                                    real_inv p)
                                                   e)
                                              sequentially [287]
                                      proof
                                        let e be real;
                                        !(f' :real^M->real^1).
                                            integral (s DIFF k)
                                            (f' :real^M->real^1) =
                                            integral s
                                            (f' :real^M->real^1) [288]
                                        proof
                                          let f' be real^M->real^1;
                                          s DIFF k DIFF s UNION
                                          s DIFF (s DIFF k) SUBSET
                                          k [289]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),5,4,3,7,9,11,23,31,37,69,68,67,72,88,109,144,152,219,222,229;
                                          negligible
                                          (s DIFF k DIFF s UNION
                                           s DIFF (s DIFF k)) [290]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] NEGLIGIBLE_SUBSET)))),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,289;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRAL_SPIKE_SET),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,290;
                                        !(f :real^M->real^1).
                                            integral (s DIFF k)
                                            (f :real^M->real^1) =
                                            integral s
                                            (f :real^M->real^1) [291]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,288;
                                        (!(f :real^M->real^1).
                                             integral (s DIFF k)
                                             (f :real^M->real^1) =
                                             integral s
                                             (f :real^M->real^1))
                                        ==> (!x.
                                                 (\x.
                                                      real_lt
                                                      (real_abs
                                                      (drop
                                                       (integral
                                                        (s DIFF k)
                                                       (\x'.
                                                            lift
                                                            (vector_norm
                                                             (vector_sub
                                                              (
                                                              vsum
                                                              (0..x)
                                                              (\i.
                                                              f i x'))
                                                             (l x')) rpow
                                                             p))) rpow
                                                       real_inv p))
                                                      e)
                                                 x
                                                 ==> (\n.
                                                          real_lt
                                                          (drop
                                                           (integral s
                                                           (\x.
                                                              lift
                                                              (vector_norm
                                                              (
                                                              vector_sub
                                                              (
                                                              vsum
                                                              (0..n)
                                                              (\i.
                                                              f i x))
                                                              (l x)) rpow
                                                              p))) rpow
                                                           real_inv p)
                                                          e)
                                                     x) [292]
                                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [REAL_ARITH (parse_term "abs(x) < e ==> x < e")])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229;
                                        !x.
                                            (\x.
                                                 real_lt
                                                 (real_abs
                                                 (drop
                                                  (integral (s DIFF k)
                                                  (\x'.
                                                       lift
                                                       (vector_norm
                                                        (vector_sub
                                                         (vsum (0..x)
                                                         (\i. f i x'))
                                                        (l x')) rpow
                                                        p))) rpow
                                                  real_inv p))
                                                 e)
                                            x
                                            ==> (\n.
                                                     real_lt
                                                     (drop
                                                      (integral s
                                                      (\x.
                                                           lift
                                                           (vector_norm
                                                            (vector_sub
                                                             (vsum
                                                              (0..n)
                                                             (\i.
                                                              f i x))
                                                            (l x)) rpow
                                                            p))) rpow
                                                      real_inv p)
                                                     e)
                                                x [293]
                                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!f:real^M->real^1. integral (s DIFF k) f = integral s f")
  MP_TAC)),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,291,292;
                                        eventually
                                        (\x.
                                             real_lt
                                             (real_abs
                                             (drop
                                              (integral (s DIFF k)
                                              (\x'.
                                                   lift
                                                   (vector_norm
                                                    (vector_sub
                                                     (vsum (0..x)
                                                     (\i. f i x'))
                                                    (l x')) rpow
                                                    p))) rpow
                                              real_inv p))
                                             e)
                                        sequentially
                                        ==> eventually
                                            (\n.
                                                 real_lt
                                                 (drop
                                                  (integral s
                                                  (\x.
                                                       lift
                                                       (vector_norm
                                                        (vector_sub
                                                         (vsum (0..n)
                                                         (\i. f i x))
                                                        (l x)) rpow
                                                        p))) rpow
                                                  real_inv p)
                                                 e)
                                            sequentially [294]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO)),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,293;
                                        (real_lt (real_of_num 0) e
                                         ==> real_lt (real_of_num 0) e) /\
                                        (eventually
                                         (\x.
                                              real_lt
                                              (real_abs
                                              (drop
                                               (integral (s DIFF k)
                                               (\x'.
                                                    lift
                                                    (vector_norm
                                                     (vector_sub
                                                      (vsum (0..x)
                                                      (\i. f i x'))
                                                     (l x')) rpow
                                                     p))) rpow
                                               real_inv p))
                                              e)
                                         sequentially
                                         ==> eventually
                                             (\n.
                                                  real_lt
                                                  (drop
                                                   (integral s
                                                   (\x.
                                                        lift
                                                        (vector_norm
                                                         (vector_sub
                                                          (vsum (0..n)
                                                          (\i. f i x))
                                                         (l x)) rpow
                                                         p))) rpow
                                                   real_inv p)
                                                  e)
                                             sequentially) [295]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,294;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_IMP),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,295;
                                      (!e.
                                           real_lt (real_of_num 0) e
                                           ==> eventually
                                               (\x.
                                                    real_lt
                                                    (real_abs
                                                    (drop
                                                     (integral
                                                      (s DIFF k)
                                                     (\x'.
                                                          lift
                                                          (vector_norm
                                                           (vector_sub
                                                            (vsum
                                                             (0..x)
                                                            (\i.
                                                              f i x'))
                                                           (l x')) rpow
                                                           p))) rpow
                                                     real_inv p))
                                                    e)
                                               sequentially)
                                      ==> (!e.
                                               real_lt (real_of_num 0)
                                               e
                                               ==> eventually
                                                   (\n.
                                                        real_lt
                                                        (drop
                                                         (integral s
                                                         (\x.
                                                              lift
                                                              (vector_norm
                                                              (
                                                              vector_sub
                                                              (
                                                              vsum
                                                              (0..n)
                                                              (\i.
                                                              f i x))
                                                              (l x)) rpow
                                                              p))) rpow
                                                         real_inv p)
                                                        e)
                                                   sequentially) [296]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,287;
                                      ((\i.
                                            lift
                                            (drop
                                             (integral (s DIFF k)
                                             (\x.
                                                  lift
                                                  (vector_norm
                                                   (vector_sub
                                                    (vsum (0..i)
                                                    (\i. f i x))
                                                   (l x)) rpow
                                                   p))) rpow
                                             real_inv p)) -->
                                       vec 0)
                                      sequentially
                                      ==> (!e.
                                               real_lt (real_of_num 0)
                                               e
                                               ==> eventually
                                                   (\n.
                                                        real_lt
                                                        (drop
                                                         (integral s
                                                         (\x.
                                                              lift
                                                              (vector_norm
                                                              (
                                                              vector_sub
                                                              (
                                                              vsum
                                                              (0..n)
                                                              (\i.
                                                              f i x))
                                                              (l x)) rpow
                                                              p))) rpow
                                                         real_inv p)
                                                        e)
                                                   sequentially) [297]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [tendsto; DIST_0; NORM_REAL; GSYM drop; LIFT_DROP]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,296;
                                      (real_lt (real_of_num 0) p
                                       ==> ((\i.
                                                 lift
                                                 (drop
                                                  (integral (s DIFF k)
                                                  (\x.
                                                       lift
                                                       (vector_norm
                                                        (vector_sub
                                                         (vsum (0..i)
                                                         (\i. f i x))
                                                        (l x)) rpow
                                                        p))) rpow
                                                  real_inv p)) -->
                                            vec 0)
                                           sequentially)
                                      ==> (!e.
                                               real_lt (real_of_num 0)
                                               e
                                               ==> eventually
                                                   (\n.
                                                        real_lt
                                                        (drop
                                                         (integral s
                                                         (\x.
                                                              lift
                                                              (vector_norm
                                                              (
                                                              vector_sub
                                                              (
                                                              vsum
                                                              (0..n)
                                                              (\i.
                                                              f i x))
                                                              (l x)) rpow
                                                              p))) rpow
                                                         real_inv p)
                                                        e)
                                                   sequentially) [298]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,286,297;
                                      (real_lt (real_of_num 0)
                                       (real_inv p)
                                       ==> ((\i.
                                                 lift
                                                 (drop
                                                  (integral (s DIFF k)
                                                  (\x.
                                                       lift
                                                       (vector_norm
                                                        (vector_sub
                                                         (vsum (0..i)
                                                         (\i. f i x))
                                                        (l x)) rpow
                                                        p))) rpow
                                                  real_inv p)) -->
                                            vec 0)
                                           sequentially)
                                      ==> (!e.
                                               real_lt (real_of_num 0)
                                               e
                                               ==> eventually
                                                   (\n.
                                                        real_lt
                                                        (drop
                                                         (integral s
                                                         (\x.
                                                              lift
                                                              (vector_norm
                                                              (
                                                              vector_sub
                                                              (
                                                              vsum
                                                              (0..n)
                                                              (\i.
                                                              f i x))
                                                              (l x)) rpow
                                                              p))) rpow
                                                         real_inv p)
                                                        e)
                                                   sequentially) [299]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LT_INV_EQ]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,298;
                                      (!p'.
                                           real_lt (real_of_num 0) p'
                                           ==> ((\i.
                                                     lift
                                                     (drop
                                                      (integral
                                                       (s DIFF k)
                                                      (\x.
                                                           lift
                                                           (vector_norm
                                                            (vector_sub
                                                             (vsum
                                                              (0..i)
                                                             (\i.
                                                              f i x))
                                                            (l x)) rpow
                                                            p))) rpow
                                                      p')) -->
                                                vec 0)
                                               sequentially)
                                      ==> (!e.
                                               real_lt (real_of_num 0)
                                               e
                                               ==> eventually
                                                   (\n.
                                                        real_lt
                                                        (drop
                                                         (integral s
                                                         (\x.
                                                              lift
                                                              (vector_norm
                                                              (
                                                              vector_sub
                                                              (
                                                              vsum
                                                              (0..n)
                                                              (\i.
                                                              f i x))
                                                              (l x)) rpow
                                                              p))) rpow
                                                         real_inv p)
                                                        e)
                                                   sequentially) [300]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "inv p:real")))),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,299;
                                      ((\k'.
                                            lift
                                            (drop
                                            (integral (s DIFF k)
                                            (\x.
                                                 lift
                                                 (vector_norm
                                                  (vector_sub
                                                   (vsum (0..k')
                                                   (\i. f i x))
                                                  (l x)) rpow
                                                  p))))) -->
                                       vec 0)
                                      sequentially
                                      ==> (!e.
                                               real_lt (real_of_num 0)
                                               e
                                               ==> eventually
                                                   (\n.
                                                        real_lt
                                                        (drop
                                                         (integral s
                                                         (\x.
                                                              lift
                                                              (vector_norm
                                                              (
                                                              vector_sub
                                                              (
                                                              vsum
                                                              (0..n)
                                                              (\i.
                                                              f i x))
                                                              (l x)) rpow
                                                              p))) rpow
                                                         real_inv p)
                                                        e)
                                                   sequentially) [301]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ; o_DEF] LIM_NULL_RPOW)))),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,300;
                                      ((\k'.
                                            integral (s DIFF k)
                                            (\x.
                                                 lift
                                                 (vector_norm
                                                  (vector_sub
                                                   (vsum (0..k')
                                                   (\i. f i x))
                                                  (l x)) rpow
                                                  p))) -->
                                       vec 0)
                                      sequentially
                                      ==> (!e.
                                               real_lt (real_of_num 0)
                                               e
                                               ==> eventually
                                                   (\n.
                                                        real_lt
                                                        (drop
                                                         (integral s
                                                         (\x.
                                                              lift
                                                              (vector_norm
                                                              (
                                                              vector_sub
                                                              (
                                                              vsum
                                                              (0..n)
                                                              (\i.
                                                              f i x))
                                                              (l x)) rpow
                                                              p))) rpow
                                                         real_inv p)
                                                        e)
                                                   sequentially) [302]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) ((o) LAND_CONV RATOR_CONV) LAND_CONV) ABS_CONV)
  [GSYM LIFT_DROP]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,301;
                                      ((!k'.
                                            (\x.
                                                 lift
                                                 (vector_norm
                                                  (vector_sub
                                                   (vsum (0..k')
                                                   (\i. f i x))
                                                  (l x)) rpow
                                                  p)) integrable_on
                                            s DIFF k) /\
                                       (\x.
                                            (real_of_num 2) rpow p %
                                            lift (drop (h x) rpow p)) integrable_on
                                       s DIFF k /\
                                       (!k' x.
                                            x IN s DIFF k
                                            ==> real_le
                                                (vector_norm
                                                (lift
                                                (vector_norm
                                                 (vector_sub
                                                  (vsum (0..k')
                                                  (\i. f i x))
                                                 (l x)) rpow
                                                 p)))
                                                (drop
                                                ((real_of_num 2) rpow p %
                                                 lift
                                                 (drop (h x) rpow p)))) /\
                                       (!x.
                                            x IN s DIFF k
                                            ==> ((\k.
                                                      lift
                                                      (vector_norm
                                                       (vector_sub
                                                        (vsum (0..k)
                                                        (\i. f i x))
                                                       (l x)) rpow
                                                       p)) -->
                                                 vec 0)
                                                sequentially)
                                       ==> ((\k'.
                                                 integral (s DIFF k)
                                                 (\x.
                                                      lift
                                                      (vector_norm
                                                       (vector_sub
                                                        (vsum (0..k')
                                                        (\i. f i x))
                                                       (l x)) rpow
                                                       p))) -->
                                            vec 0)
                                           sequentially)
                                      ==> (!e.
                                               real_lt (real_of_num 0)
                                               e
                                               ==> eventually
                                                   (\n.
                                                        real_lt
                                                        (drop
                                                         (integral s
                                                         (\x.
                                                              lift
                                                              (vector_norm
                                                              (
                                                              vector_sub
                                                              (
                                                              vsum
                                                              (0..n)
                                                              (\i.
                                                              f i x))
                                                              (l x)) rpow
                                                              p))) rpow
                                                         real_inv p)
                                                        e)
                                                   sequentially) [303]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,285,302;
                                      ((!k'.
                                            (\n x.
                                                 lift
                                                 (vector_norm
                                                  (vector_sub
                                                   (vsum (0..n)
                                                   (\i. f i x))
                                                  (l x)) rpow
                                                  p))
                                            k' integrable_on
                                            s DIFF k) /\
                                       (\x.
                                            (real_of_num 2) rpow p %
                                            lift (drop (h x) rpow p)) integrable_on
                                       s DIFF k /\
                                       (!k' x.
                                            x IN s DIFF k
                                            ==> real_le
                                                (vector_norm
                                                ((\n x.
                                                      lift
                                                      (vector_norm
                                                       (vector_sub
                                                        (vsum (0..n)
                                                        (\i. f i x))
                                                       (l x)) rpow
                                                       p))
                                                 k'
                                                x))
                                                (drop
                                                ((\x.
                                                      (real_of_num 2) rpow
                                                      p %
                                                      lift
                                                      (drop (h x) rpow
                                                       p))
                                                x))) /\
                                       (!x.
                                            x IN s DIFF k
                                            ==> ((\k.
                                                      (\n x.
                                                           lift
                                                           (vector_norm
                                                            (vector_sub
                                                             (vsum
                                                              (0..n)
                                                             (\i.
                                                              f i x))
                                                            (l x)) rpow
                                                            p))
                                                      k
                                                      x) -->
                                                 (\x. (vec 0 :real^1))
                                                 x)
                                                sequentially)
                                       ==> (\x. (vec 0 :real^1)) integrable_on
                                           s DIFF k /\
                                           ((\k'.
                                                 integral (s DIFF k)
                                                 ((\n x.
                                                       lift
                                                       (vector_norm
                                                        (vector_sub
                                                         (vsum (0..n)
                                                         (\i. f i x))
                                                        (l x)) rpow
                                                        p))
                                                 k')) -->
                                            integral (s DIFF k)
                                            (\x. (vec 0 :real^1)))
                                           sequentially)
                                      ==> (!e.
                                               real_lt (real_of_num 0)
                                               e
                                               ==> eventually
                                                   (\n.
                                                        real_lt
                                                        (lnorm s p
                                                        (\x.
                                                             vector_sub
                                                             (vsum
                                                              (0..n)
                                                             (\i.
                                                              f i x))
                                                             (l x)))
                                                        e)
                                                   sequentially) [304]
                                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [lnorm; INTEGRAL_0; REAL_INTEGRAL_0; INTEGRABLE_0])),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,303;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term
        "\\n x. lift(norm(vsum (0..n) (\\i. (f:num->real^M->real^N) i x) - l x)\n                    rpow p)";
     parse_term "(\\x. vec 0):real^M->real^1";
     parse_term "\\x:real^M. &2 rpow p % lift(drop(h x) rpow p)";
     parse_term "s DIFF k:real^M->bool"] DOMINATED_CONVERGENCE)),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,229,304;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x:real^M. x IN s DIFF k ==> &0 <= drop(hp x)")
  ASSUME_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,222,223,228;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x:real^M. x IN s DIFF k ==> &0 <= drop(h x)")
  ASSUME_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,219,220,221;
                                l IN lspace s p /\
                                (l IN lspace s p
                                 ==> (!e.
                                          real_lt (real_of_num 0) e
                                          ==> eventually
                                              (\n.
                                                   real_lt
                                                   (lnorm s p
                                                   (\x.
                                                        vector_sub
                                                        (vsum (0..n)
                                                        (\i. f i x))
                                                        (l x)))
                                                   e)
                                              sequentially)) [305]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,217,218;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,152,305;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!x. x IN s DIFF k ==> norm((l:real^M->real^N) x) <= drop(h x)")
  ASSUME_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,144,145,151;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n x. x IN s DIFF k\n          ==> norm(vsum (0..n) (\\i. (f:num->real^M->real^N) i x)) <= drop(h x)")
  ASSUME_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,109,110,143;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,108;
                        (?l.
                             !x.
                                 x IN s DIFF k
                                 ==> ((\i. f i x) sums l x) (:num))
                        ==> (?g.
                                 g IN lspace s p /\
                                 (!e.
                                      real_lt (real_of_num 0) e
                                      ==> eventually
                                          (\n.
                                               real_lt
                                               (lnorm s p
                                               (\x.
                                                    vector_sub
                                                    (vsum (0..n)
                                                    (\i. f i x))
                                                    (g x)))
                                               e)
                                          sequentially)) [306]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,107;
                        (!x.
                             ?l.
                                 x IN s DIFF k
                                 ==> ((\i. f i x) sums l) (:num))
                        ==> (?g.
                                 g IN lspace s p /\
                                 (!e.
                                      real_lt (real_of_num 0) e
                                      ==> eventually
                                          (\n.
                                               real_lt
                                               (lnorm s p
                                               (\x.
                                                    vector_sub
                                                    (vsum (0..n)
                                                    (\i. f i x))
                                                    (g x)))
                                               e)
                                          sequentially)) [307]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SKOLEM_THM]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,306;
                        (!x.
                             x IN s DIFF k
                             ==> (?l. ((\i. f i x) sums l) (:num)))
                        ==> (?g.
                                 g IN lspace s p /\
                                 (!e.
                                      real_lt (real_of_num 0) e
                                      ==> eventually
                                          (\n.
                                               real_lt
                                               (lnorm s p
                                               (\x.
                                                    vector_sub
                                                    (vsum (0..n)
                                                    (\i. f i x))
                                                    (g x)))
                                               e)
                                          sequentially)) [308]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,307;
                        (!x.
                             x IN s DIFF k
                             ==> summable (:num) (\i. f i x))
                        ==> (?g.
                                 g IN lspace s p /\
                                 (!e.
                                      real_lt (real_of_num 0) e
                                      ==> eventually
                                          (\n.
                                               real_lt
                                               (lnorm s p
                                               (\x.
                                                    vector_sub
                                                    (vsum (0..n)
                                                    (\i. f i x))
                                                    (g x)))
                                               e)
                                          sequentially)) [309]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [summable]),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,308;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x. x IN s DIFF k ==> summable (:num) (\\i. (f:num->real^M->real^N) i x)")
  MP_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,88,89,309;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x. x IN s DIFF k ==> ((\\i. g i x) --> ((h:real^M->real^1) x)) sequentially")
  ASSUME_TAC),5,4,3,7,9,11,23,31,37,70,69,68,67,72,73,87;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term "h:real^M->real^1 = \\x. lift(drop(hp x) rpow (inv p))")),5,4,3,7,9,11,23,31,37,70,69,68,67,71;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,7,9,11,23,31,37,66;
                !g' k.
                    negligible k /\
                    (!x.
                         x IN s DIFF k
                         ==> ((\k. lift (drop (g k x) rpow p)) -->
                              g' x)
                             sequentially) /\
                    g' integrable_on s /\
                    ((\k. integral s (\x. lift (drop (g k x) rpow p))) -->
                     integral s g')
                    sequentially
                    ==> (?g.
                             g IN lspace s p /\
                             (!e.
                                  real_lt (real_of_num 0) e
                                  ==> eventually
                                      (\n.
                                           real_lt
                                           (lnorm s p
                                           (\x.
                                                vector_sub
                                                (vsum (0..n)
                                                (\i. f i x))
                                                (g x)))
                                           e)
                                      sequentially)) [310]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "hp:real^M->real^1"; parse_term "k:real^M->bool"]),5,4,3,7,9,11,23,31,37,65;
                (?g' k.
                     negligible k /\
                     (!x.
                          x IN s DIFF k
                          ==> ((\k. lift (drop (g k x) rpow p)) -->
                               g' x)
                              sequentially) /\
                     g' integrable_on s /\
                     ((\k. integral s (\x. lift (drop (g k x) rpow p))) -->
                      integral s g')
                     sequentially)
                ==> (?g.
                         g IN lspace s p /\
                         (!e.
                              real_lt (real_of_num 0) e
                              ==> eventually
                                  (\n.
                                       real_lt
                                       (lnorm s p
                                       (\x.
                                            vector_sub
                                            (vsum (0..n) (\i. f i x))
                                            (g x)))
                                       e)
                                  sequentially)) [311]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,3,7,9,11,23,31,37,310;
                ((!k. (\x. lift (drop (g k x) rpow p)) integrable_on s) /\
                 (!k x.
                      x IN s
                      ==> real_le (drop (g k x) rpow p)
                          (drop (g (SUC k) x) rpow p)) /\
                 bounded
                 {integral s (\x. lift (drop (g k x) rpow p)) | 
                 k IN
                 (:num)}
                 ==> (?g' k.
                          negligible k /\
                          (!x.
                               x IN s DIFF k
                               ==> ((\k. lift (drop (g k x) rpow p)) -->
                                    g' x)
                                   sequentially) /\
                          g' integrable_on s /\
                          ((\k.
                                integral s
                                (\x. lift (drop (g k x) rpow p))) -->
                           integral s g')
                          sequentially))
                ==> (?g.
                         g IN lspace s p /\
                         (!e.
                              real_lt (real_of_num 0) e
                              ==> eventually
                                  (\n.
                                       real_lt
                                       (lnorm s p
                                       (\x.
                                            vector_sub
                                            (vsum (0..n) (\i. f i x))
                                            (g x)))
                                       e)
                                  sequentially)) [312]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,7,9,11,23,31,37,64,311;
                ((!k.
                      (\i x. lift (drop (g i x) rpow p)) k integrable_on
                      s) /\
                 (!k x.
                      x IN s
                      ==> real_le
                          (drop
                          ((\i x. lift (drop (g i x) rpow p)) k x))
                          (drop
                          ((\i x. lift (drop (g i x) rpow p)) (SUC k)
                          x))) /\
                 bounded
                 {integral s ((\i x. lift (drop (g i x) rpow p)) k) | 
                 k IN
                 (:num)}
                 ==> (?g' k.
                          negligible k /\
                          (!x.
                               x IN s DIFF k
                               ==> ((\k.
                                         (\i x.
                                              lift
                                              (drop (g i x) rpow p))
                                         k
                                         x) -->
                                    g' x)
                                   sequentially) /\
                          g' integrable_on s /\
                          ((\k.
                                integral s
                                ((\i x. lift (drop (g i x) rpow p)) k)) -->
                           integral s g')
                          sequentially))
                ==> (?g.
                         g IN lspace s p /\
                         (!e.
                              real_lt (real_of_num 0) e
                              ==> eventually
                                  (\n.
                                       real_lt
                                       (lnorm s p
                                       (\x.
                                            vector_sub
                                            (vsum (0..n) (\i. f i x))
                                            (g x)))
                                       e)
                                  sequentially)) [313]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIFT_DROP])),5,4,3,7,9,11,23,31,37,312;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\i:num x:real^M. lift(drop(g i x) rpow p)";
     parse_term "s:real^M->bool"] BEPPO_LEVI_MONOTONE_CONVERGENCE_INCREASING)),5,4,3,7,9,11,23,31,37,313;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num x:real^M. &0 <= drop(g n x)") ASSUME_TAC),5,4,3,7,9,11,23,31,32,36;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. (g n:real^M->real^1) IN lspace s p")
  ASSUME_TAC),5,4,3,7,9,11,23,24,30;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. lnorm s p (g n:real^M->real^1) <= M")
  ASSUME_TAC),5,4,3,7,9,11,12,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term "g = \\n x:real^M. vsum(0..n) (\\i. lift(norm(f i x:real^N)))")),5,4,3,7,9,10;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,7,8;
    ((\i. lnorm s p (f i)) real_sums real_infsum (:num) (\i. lnorm s p (f i)))
    (:num)
    ==> (?g.
    g IN lspace s p /\
    (!e.
        real_lt (real_of_num 0) e
        ==> eventually
            (\n.
                 real_lt
                 (lnorm s p
                 (\x. vector_sub (vsum (0..n) (\i. f i x)) (g x)))
                 e)
            sequentially)) [314]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABBREV_TAC
  (parse_term "M = real_infsum (:num) (\\i. lnorm s p (f i:real^M->real^N))")),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM REAL_SUMS_INFSUM]))),5,4,3,314;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let LSPACE_SUMMABLE = Miz3_inline.prove
 (`!f:num->real^M->real^N p s t.
        &1 <= p /\
        (!i. i IN t ==> f i IN lspace s p) /\
        real_summable t (\i. lnorm s p (f i))
        ==> ?g. g IN lspace s p /\
                ((\n. lnorm s p (\x. vsum (t INTER (0..n)) (\i. f i x) - g x))
                 ---> &0) sequentially`,
  ("@binding:Multivariate/lpspaces.ml:1224:4:LSPACE_SUMMABLE:0", {miz|!(f:num->real^M->real^N) p s t. (&1 <= p /\
(forall i. i IN t ==> f i IN lspace s p) /\
real_summable t (\i. lnorm s p (f i))
==> (exists g.
         g IN lspace s p /\
         ((\n. lnorm s p (\x. vsum (t INTER (0..n)) (\i. f i x) - g x)) --->
          &0)
         sequentially))
proof
  let f be num->real^M->real^N;
  let p be real;
  let s be real^M->bool;
  let t be num->bool;
  &1 <= p /\
  (forall i. i IN t ==> f i IN lspace s p) /\
  real_summable (:num) (\n. if n IN t then lnorm s p (f n) else &0)
  ==> (exists g.
           g IN lspace s p /\
           ((\n. lnorm s p (\x. vsum (t INTER (0..n)) (\i. f i x) - g x)) --->
            &0)
           sequentially) [sufficient2]
  proof
    assume &1 <= p /\
    (forall i. i IN t ==> f i IN lspace s p) /\
    real_summable (:num) (\n. if n IN t then lnorm s p (f n) else &0) [hyp];
    &1 <= p [part] by MESON_TAC, hyp;
    forall i. i IN t ==> f i IN lspace s p [part2] by MESON_TAC, hyp;
    real_summable (:num) (\n. if n IN t then lnorm s p (f n) else &0) [part3] by MESON_TAC, hyp;
    (forall i. (\x. if i IN t then f i x else vec 0) IN lspace s p) /\
    real_summable (:num)
    (\i. lnorm s p (\x. if i IN t then f i x else vec 0)) [first]
    proof
      thus forall i. (\x. if i IN t then f i x else vec 0) IN lspace s p
      proof
        let i be num;
        cases;
        suppose i IN t [case_hyp3];
        qed by ASM_SIMP_TAC
          [LSPACE_0; ETA_AX; REAL_ARITH `&1 <= p ==> ~(p = &0)`], part2, case_hyp3;
        suppose ~(i IN t) [case_hyp4];
        qed by ASM_SIMP_TAC
          [LSPACE_0; ETA_AX; REAL_ARITH `&1 <= p ==> ~(p = &0)`], part, case_hyp4;
      end;
      thus real_summable (:num)
      (\i. lnorm s p (\x. if i IN t then f i x else vec 0))
      proof
        forall l.
            ((\n. if n IN t then lnorm s p (f n) else &0) real_sums l) (:num)
            ==> ((\i. lnorm s p (\x. if i IN t then f i x else vec 0)) real_sums
                 l)
                (:num) [sufficient7]
        proof
          let l be real;
          forall x.
              (if x IN t then lnorm s p (f x) else &0) =
              lnorm s p (\x'. if x IN t then f x x' else vec 0) [sufficient12]
          proof
            let x be num;
            cases;
            suppose x IN t [case_hyp];
            qed by ASM_SIMP_TAC
              [ETA_AX; LNORM_0; REAL_ARITH `&1 <= p ==> ~(p = &0)`], case_hyp;
            suppose ~(x IN t) [case_hyp2];
            qed by ASM_SIMP_TAC
              [ETA_AX; LNORM_0; REAL_ARITH `&1 <= p ==> ~(p = &0)`], part, case_hyp2;
          end;
          (\n. if n IN t then lnorm s p (f n) else &0) =
          (\i. lnorm s p (\x. if i IN t then f i x else vec 0)) [sufficient11] by REWRITE_TAC [FUN_EQ_THM], sufficient12;
          (real_sums) (\n. if n IN t then lnorm s p (f n) else &0) =
          (real_sums) (\i. lnorm s p (\x. if i IN t then f i x else vec 0)) [sufficient10] by AP_TERM_TAC, sufficient11;
          ((\n. if n IN t then lnorm s p (f n) else &0) real_sums l) =
          ((\i. lnorm s p (\x. if i IN t then f i x else vec 0)) real_sums l) [sufficient9] by AP_THM_TAC, part, part2, sufficient10;
          ((\n. if n IN t then lnorm s p (f n) else &0) real_sums l) (:num) <=>
          ((\i. lnorm s p (\x. if i IN t then f i x else vec 0)) real_sums l)
          (:num) [sufficient8] by AP_THM_TAC, part, part2, sufficient9;
        qed by MATCH_MP_TAC EQ_IMP, sufficient8;
        (exists l.
             ((\n. if n IN t then lnorm s p (f n) else &0) real_sums l) (:num))
        ==> (exists l.
                 ((\i. lnorm s p (\x. if i IN t then f i x else vec 0)) real_sums
                  l)
                 (:num)) [sufficient6] by MATCH_MP_TAC MONO_EXISTS, sufficient7;
        (exists l.
             ((\n. if n IN t then lnorm s p (f n) else &0) real_sums l) (:num))
        ==> real_summable (:num)
            (\i. lnorm s p (\x. if i IN t then f i x else vec 0)) [sufficient5] by REWRITE_TAC [real_summable], sufficient6;
      qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [real_summable])), part, part2, part3, sufficient5;
    end;
    (exists g.
         g IN lspace s p /\
         (forall e.
              &0 < e
              ==> eventually
                  (\n.
                       lnorm s p
                       (\x.
                            vsum (0..n)
                            (\i. if i IN t then f i x else vec 0) -
                            g x) <
                       e)
                  sequentially))
    ==> (exists g.
             g IN lspace s p /\
             ((\n. lnorm s p (\x. vsum (t INTER (0..n)) (\i. f i x) - g x)) --->
              &0)
             sequentially) [second]
    proof
      forall g.
          g IN lspace s p /\
          (forall e.
               &0 < e
               ==> eventually
                   (\n.
                        lnorm s p
                        (\x.
                             vsum (0..n)
                             (\i. if i IN t then f i x else vec 0) -
                             g x) <
                        e)
                   sequentially)
          ==> g IN lspace s p /\
              ((\n. lnorm s p (\x. vsum (t INTER (0..n)) (\i. f i x) - g x)) --->
               &0)
              sequentially [sufficient13]
      proof
        let g be real^M->real^N;
        cases;
        suppose g IN lspace s p [case_hyp5];
          forall e.
              (&0 < e
               ==> eventually
                   (\n.
                        lnorm s p
                        (\x.
                             vsum (0..n) (\i. if i IN t then f i x else vec 0) -
                             g x) <
                        e)
                   sequentially)
              ==> &0 < e
              ==> eventually
                  (\x.
                       abs
                       (lnorm s p
                        (\x'. vsum (t INTER (0..x)) (\i. f i x') - g x') -
                        &0) <
                       e)
                  sequentially [sufficient15]
          proof
            let e be real;
            now [sufficient19]
              let n be num;
              thus (\n.
                   lnorm s p
                   (\x. vsum (0..n) (\i. if i IN t then f i x else vec 0) - g x) <
                   e)
              n
              ==> (\x.
                       abs
                       (lnorm s p (\x'. vsum (t INTER (0..x)) (\i. f i x') - g x') -
                        &0) <
                       e)
                  n
              proof
                &0 <=
                lnorm s p (\x. vsum (0..n) (\i. if i IN t then f i x else vec 0) - g x) /\
                lnorm s p (\x. vsum (0..n) (\i. if i IN t then f i x else vec 0) - g x) =
                lnorm s p (\x. vsum (t INTER (0..n)) (\i. f i x) - g x) [sufficient21]
                proof
                  thus &0 <=
                  lnorm s p (\x. vsum (0..n) (\i. if i IN t then f i x else vec 0) - g x)
                  proof
                    forall i.
                        i IN 0..n ==> (\x. if i IN t then f i x else vec 0) IN lspace s p [sufficient28]
                    proof
                      let i be num;
                      cases;
                      suppose i IN t [case_hyp6];
                      qed by ASM_SIMP_TAC
                        [ETA_AX; LSPACE_0; REAL_ARITH `&1 <= p ==> ~(p = &0)`], part2, case_hyp6;
                      suppose ~(i IN t) [case_hyp7];
                      qed by ASM_SIMP_TAC
                        [ETA_AX; LSPACE_0; REAL_ARITH `&1 <= p ==> ~(p = &0)`], part, case_hyp7;
                    end;
                    &0 < p /\
                    FINITE (0..n) /\
                    (forall i.
                         i IN 0..n
                         ==> (\i x. if i IN t then f i x else vec 0) i IN lspace s p) [sufficient27] by ASM_SIMP_TAC [FINITE_NUMSEG; REAL_ARITH `&1 <= p ==> &0 < p`], part, part2, part3, case_hyp5, sufficient28;
                    (\x. vsum (0..n) (\i. if i IN t then f i x else vec 0)) IN lspace s p [sufficient26] by MATCH_MP_TAC LSPACE_VSUM, sufficient27;
                    &0 <= p /\
                    (\x. vsum (0..n) (\i. if i IN t then f i x else vec 0)) IN lspace s p /\
                    g IN lspace s p [sufficient25] by ASM_SIMP_TAC [REAL_ARITH `&1 <= p ==> &0 <= p`], part, part2, part3, case_hyp5, sufficient26;
                    (\x. vsum (0..n) (\i. if i IN t then f i x else vec 0) - g x) IN
                    lspace s p [sufficient24] by MATCH_MP_TAC LSPACE_SUB, sufficient25;
                  qed by MATCH_MP_TAC LNORM_POS_LE, sufficient24;
                  thus lnorm s p (\x. vsum (0..n) (\i. if i IN t then f i x else vec 0) - g x) =
                  lnorm s p (\x. vsum (t INTER (0..n)) (\i. f i x) - g x)
                  proof
                    forall x.
                        vsum (0..n) (\i. if i IN t then f i x else vec 0) - g x =
                        vsum (t INTER (0..n)) (\i. f i x) - g x [sufficient23]
                    proof
                      let x be real^M;
                    qed by REWRITE_TAC [GSYM VSUM_RESTRICT_SET; SET_RULE `s INTER t = {x | x IN t /\ x IN s}`];
                    (\x. vsum (0..n) (\i. if i IN t then f i x else vec 0) - g x) =
                    (\x. vsum (t INTER (0..n)) (\i. f i x) - g x) [sufficient22] by REWRITE_TAC [FUN_EQ_THM], sufficient23;
                  qed by AP_TERM_TAC, sufficient22;
                end;
                lnorm s p (\x. vsum (0..n) (\i. if i IN t then f i x else vec 0) - g x) <
                e
                ==> abs (lnorm s p (\x. vsum (t INTER (0..n)) (\i. f i x) - g x)) < e [sufficient20] by MATCH_MP_TAC
                  (REAL_ARITH `&0 <= x /\ x = y ==> x < e ==> abs y < e`), sufficient21;
              qed by REWRITE_TAC [REAL_SUB_RZERO], sufficient20;
            end;
            forall x.
                (\n.
                     lnorm s p
                     (\x. vsum (0..n) (\i. if i IN t then f i x else vec 0) - g x) <
                     e)
                x
                ==> (\x.
                         abs
                         (lnorm s p
                          (\x'. vsum (t INTER (0..x)) (\i. f i x') - g x') -
                          &0) <
                         e)
                    x [sufficient18] by X_GEN_TAC `n:num`, part, part2, part3, case_hyp5, sufficient19;
            eventually
            (\n.
                 lnorm s p
                 (\x. vsum (0..n) (\i. if i IN t then f i x else vec 0) - g x) <
                 e)
            sequentially
            ==> eventually
                (\x.
                     abs
                     (lnorm s p (\x'. vsum (t INTER (0..x)) (\i. f i x') - g x') -
                      &0) <
                     e)
                sequentially [sufficient17] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO), sufficient18;
            (&0 < e ==> &0 < e) /\
            (eventually
             (\n.
                  lnorm s p
                  (\x. vsum (0..n) (\i. if i IN t then f i x else vec 0) - g x) <
                  e)
             sequentially
             ==> eventually
                 (\x.
                      abs
                      (lnorm s p (\x'. vsum (t INTER (0..x)) (\i. f i x') - g x') -
                       &0) <
                      e)
                 sequentially) [sufficient16] by REWRITE_TAC [], sufficient17;
          qed by MATCH_MP_TAC MONO_IMP, sufficient16;
          (forall e.
               &0 < e
               ==> eventually
                   (\n.
                        lnorm s p
                        (\x.
                             vsum (0..n) (\i. if i IN t then f i x else vec 0) -
                             g x) <
                        e)
                   sequentially)
          ==> (forall e.
                   &0 < e
                   ==> eventually
                       (\x.
                            abs
                            (lnorm s p
                             (\x'. vsum (t INTER (0..x)) (\i. f i x') - g x') -
                             &0) <
                            e)
                       sequentially) [sufficient14] by MATCH_MP_TAC MONO_FORALL, sufficient15;
        qed by ASM_REWRITE_TAC [tendsto_real], part, part2, part3, case_hyp5, sufficient14;
        suppose ~(g IN lspace s p) [case_hyp8];
        qed by ASM_REWRITE_TAC [tendsto_real], case_hyp8;
      end;
    qed by MATCH_MP_TAC MONO_EXISTS, sufficient13;
    ((forall i. (\x. if i IN t then f i x else vec 0) IN lspace s p) /\
     real_summable (:num)
     (\i. lnorm s p (\x. if i IN t then f i x else vec 0))
     ==> (exists g.
              g IN lspace s p /\
              (forall e.
                   &0 < e
                   ==> eventually
                       (\n.
                            lnorm s p
                            (\x.
                                 vsum (0..n)
                                 (\i. if i IN t then f i x else vec 0) -
                                 g x) <
                            e)
                       sequentially)))
    ==> (exists g.
             g IN lspace s p /\
             ((\n. lnorm s p (\x. vsum (t INTER (0..n)) (\i. f i x) - g x)) --->
              &0)
             sequentially) [sufficient4] by ANTS_TAC, part, part2, part3, first, second;
    (&1 <= p /\
     (forall i. (\n x. if n IN t then f n x else vec 0) i IN lspace s p) /\
     real_summable (:num)
     (\i. lnorm s p ((\n x. if n IN t then f n x else vec 0) i))
     ==> (exists g.
              g IN lspace s p /\
              (forall e.
                   &0 < e
                   ==> eventually
                       (\n.
                            lnorm s p
                            (\x.
                                 vsum (0..n)
                                 (\i.
                                      (\n x.
                                           if n IN t then f n x else vec 0)
                                      i
                                      x) -
                                 g x) <
                            e)
                       sequentially)))
    ==> (exists g.
             g IN lspace s p /\
             ((\n. lnorm s p (\x. vsum (t INTER (0..n)) (\i. f i x) - g x)) --->
              &0)
             sequentially) [sufficient3] by ASM_REWRITE_TAC [], part, part2, part3, sufficient4;
  qed by MP_TAC
    (ISPECL
       [`(\n:num x. if n IN t then f n x else vec 0):num->real^M->real^N`;
       `p:real`;
       `s:real^M->bool`] LSPACE_SUMMABLE_UNIV), part, part2, part3, sufficient3;
  &1 <= p /\
  (forall i. i IN t ==> f i IN lspace s p) /\
  real_summable (:num)
  (\n. if n IN t then (\i. lnorm s p (f i)) n else &0)
  ==> (exists g.
           g IN lspace s p /\
           ((\n. lnorm s p (\x. vsum (t INTER (0..n)) (\i. f i x) - g x)) --->
            &0)
           sequentially) [sufficient] by REWRITE_TAC [], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM REAL_SUMMABLE_RESTRICT], sufficient;
|miz}));;

let RIESZ_FISCHER = Miz3_inline.prove
 (`!f:num->real^M->real^N p s.
        &1 <= p /\ (!n. (f n) IN lspace s p) /\
        (!e. &0 < e
             ==> ?N. !m n. m >= N /\ n >= N
                           ==> lnorm s p (\x. f m x - f n x) < e)
        ==> ?g. g IN lspace s p /\
                !e. &0 < e
                    ==> ?N. !n. n >= N
                                ==> lnorm s p (\x. f n x - g x) < e`,
  ("@binding:Multivariate/lpspaces.ml:1266:4:RIESZ_FISCHER:0", {miz|!(f :num->real^M->real^N) p s.
    real_le (real_of_num 1) p /\
    (!n. (f :num->real^M->real^N) n IN lspace s p) /\
    (!e.
         real_lt (real_of_num 0) e
         ==> (?N.
                  !m n.
                      m >= N /\ n >= N
                      ==> real_lt
                          (lnorm s p
                          (\x.
                               vector_sub
                               ((f :num->real^M->real^N) m x)
                               ((f :num->real^M->real^N) n x)))
                          e))
    ==> (?g.
             g IN lspace s p /\
             (!e.
                  real_lt (real_of_num 0) e
                  ==> (?N.
                           !n.
                               n >= N
                               ==> real_lt
                                   (lnorm s p
                                   (\x.
                                        vector_sub
                                        ((f :num->real^M->real^N) n x)
                                        (g x)))
                                   e))) [1]
proof
  !s p (f :num->real^M->real^N).
      (!e.
           real_lt (real_of_num 0) e
           ==> (?N.
                    !m n.
                        m >= N /\ n >= N
                        ==> real_lt
                            (lnorm s p
                            (\x.
                                 vector_sub
                                 ((f :num->real^M->real^N) m x)
                                 ((f :num->real^M->real^N) n x)))
                            e))
      ==> (!n. (f :num->real^M->real^N) n IN lspace s p)
      ==> real_le (real_of_num 1) p
      ==> (?g.
               g IN lspace s p /\
               (!e.
                    real_lt (real_of_num 0) e
                    ==> (?N.
                             !n.
                                 n >= N
                                 ==> real_lt
                                     (lnorm s p
                                     (\x.
                                          vector_sub
                                          ((f :num->real^M->real^N) n
                                          x)
                                          (g x)))
                                     e))) [2]
  proof
    let s be real^M->bool;
    let p be real;
    let f be num->real^M->real^N;
    assume !e.
               real_lt (real_of_num 0) e
               ==> (?N.
                        !m n.
                            m >= N /\ n >= N
                            ==> real_lt
                                (lnorm s p
                                (\x. vector_sub (f m x) (f n x)))
                                e) [3];
    assume !n. f n IN lspace s p [4];
    assume real_le (real_of_num 1) p [5];
    !N.
    (!n m n'.
    m >= N n /\ n' >= N n
    ==> real_lt (lnorm s p (\x. vector_sub (f m x) (f n' x)))
       (real_inv (real_pow (real_of_num 2) n)))
    ==> (?k.
       (!n. k n < k (SUC n)) /\
       (!n.
            real_lt
            (lnorm s p (\x. vector_sub (f (k (SUC n)) x) (f (k n) x)))
            (real_inv (real_pow (real_of_num 2) n)))) [6]
    proof
      let N be num->num;
      assume !n m n'.
                 m >= N n /\ n' >= N n
                 ==> real_lt
                     (lnorm s p (\x. vector_sub (f m x) (f n' x)))
                     (real_inv (real_pow (real_of_num 2) n)) [7];
      !k n.
          (!n. k (SUC n) = MAX (k n + 1) (MAX (N n) (N (SUC n))))
          ==> k 0 = N 0
          ==> k n < k (SUC n) [8]
      proof
        let k be num->num;
        let n be num;
        assume !n. k (SUC n) = MAX (k n + 1) (MAX (N n) (N (SUC n))) [9];
        assume k 0 = N 0 [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH_RULE (parse_term "n < MAX (n + 1) m")]),5,4,7,10,9;
      !k n.
          (!n. k (SUC n) = MAX (k n + 1) (MAX (N n) (N (SUC n))))
          ==> k 0 = N 0
          ==> real_lt
              (lnorm s p
              (\x. vector_sub (f (k (SUC n)) x) (f (k n) x)))
              (real_inv (real_pow (real_of_num 2) n)) [11]
      proof
        let k be num->num;
        let n be num;
        assume !n. k (SUC n) = MAX (k n + 1) (MAX (N n) (N (SUC n))) [12];
        assume k 0 = N 0 [13];
        MAX (k n + 1) (MAX (N n) (N (SUC n))) >= N n [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),5,4,13,12;
        N 0 >= N 0 [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),5,4,13,12;
        k 0 >= N 0 [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,13,12,15;
        !n. k n >= N n ==> k (SUC n) >= N (SUC n) [17]
        proof
          let n be num;
          assume k n >= N n [18];
          MAX (k n + 1) (MAX (N n) (N (SUC n))) >= N (SUC n) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),5,4,13,12,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,13,12,18,19;
        !n. k n >= N n [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (INDUCT_TAC),5,4,13,12,16,17;
        k n >= N n [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),5,4,13,12,20;
        MAX (k n + 1) (MAX (N n) (N (SUC n))) >= N n /\ k n >= N n [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,13,12,14,21;
        real_lt
        (lnorm s p
        (\x.
             vector_sub (f (MAX (k n + 1) (MAX (N n) (N (SUC n)))) x)
             (f (k n) x)))
        (real_inv (real_pow (real_of_num 2) n)) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,7,13,12,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "n < MAX (n + 1) m")]),5,4,7,13,12,23;
      !k.
          k 0 = N 0 /\
          (!n. k (SUC n) = MAX (k n + 1) (MAX (N n) (N (SUC n))))
          ==> (!n. k n < k (SUC n)) /\
              (!n.
                   real_lt
                   (lnorm s p
                   (\x. vector_sub (f (k (SUC n)) x) (f (k n) x)))
                   (real_inv (real_pow (real_of_num 2) n))) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),5,4,7,8,11;
      (?k.
           k 0 = N 0 /\
           (!n. k (SUC n) = MAX (k n + 1) (MAX (N n) (N (SUC n)))))
      ==> (?k.
               (!n. k n < k (SUC n)) /\
               (!n.
                    real_lt
                    (lnorm s p
                    (\x. vector_sub (f (k (SUC n)) x) (f (k n) x)))
                    (real_inv (real_pow (real_of_num 2) n)))) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,4,7,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (prove_recursive_functions_exist num_RECURSION
     (parse_term
        "k 0 = N 0 /\\\n      !n. k(SUC n) = MAX (k n + 1) (MAX (N n) (N(SUC n)))"))),5,4,7,25;
    (?N.
    !n m n'.
    m >= N n /\ n' >= N n
    ==> real_lt (lnorm s p (\x. vector_sub (f m x) (f n' x)))
       (real_inv (real_pow (real_of_num 2) n)))
    ==> (?k.
    (!n. k n < k (SUC n)) /\
    (!n.
        real_lt
        (lnorm s p (\x. vector_sub (f (k (SUC n)) x) (f (k n) x)))
        (real_inv (real_pow (real_of_num 2) n)))) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N:num->num"))),5,4,6;
    (!n.
    real_lt (real_of_num 0) (real_inv (real_pow (real_of_num 2) n))
    ==> (?N.
        !m n'.
            m >= N /\ n' >= N
            ==> real_lt (lnorm s p (\x. vector_sub (f m x) (f n' x)))
                (real_inv (real_pow (real_of_num 2) n))))
    ==> (?k.
    (!n. k n < k (SUC n)) /\
    (!n.
        real_lt
        (lnorm s p (\x. vector_sub (f (k (SUC n)) x) (f (k n) x)))
        (real_inv (real_pow (real_of_num 2) n)))) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_LT_INV_EQ; REAL_LT_POW2; SKOLEM_THM]),5,4,26;
    ?k.
    (!n. k n < k (SUC n)) /\
    (!n.
    real_lt (lnorm s p (\x. vector_sub (f (k (SUC n)) x) (f (k n) x)))
    (real_inv (real_pow (real_of_num 2) n))) [28] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (GEN (parse_term "n:num")))
     (SPEC (parse_term "inv(&2 pow n)")))),5,4,3,27;
    !k.
    (!n.
    real_lt (lnorm s p (\x. vector_sub (f (k (SUC n)) x) (f (k n) x)))
    (real_inv (real_pow (real_of_num 2) n)))
    ==> (!n. k n < k (SUC n))
    ==> (?g.
       g IN lspace s p /\
       (!e.
            real_lt (real_of_num 0) e
            ==> (?N.
                     !n.
                         n >= N
                         ==> real_lt
                             (lnorm s p (\x. vector_sub (f n x) (g x)))
                             e))) [29]
    proof
      let k be num->num;
      assume !n.
                 real_lt
                 (lnorm s p
                 (\x. vector_sub (f (k (SUC n)) x) (f (k n) x)))
                 (real_inv (real_pow (real_of_num 2) n)) [30];
      assume !n. k n < k (SUC n) [31];
      real_lt (real_abs (real_inv (real_of_num 2))) (real_of_num 1) [32]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),5,4,3,31,30;
      real_summable (:num) (\n. real_pow (real_inv (real_of_num 2)) n) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_SUMMABLE_GP),5,4,3,31,30,32;
      !n.
          n >= 0 /\ n IN (:num)
          ==> real_le
              (real_abs
              ((\i.
                    lnorm s p
                    (\x. vector_sub (f (k (SUC i)) x) (f (k i) x)))
              n))
              ((\n. real_pow (real_inv (real_of_num 2)) n) n) [34]
      proof
        let n be num;
        real_le (real_of_num 0)
        (lnorm s p (\x. vector_sub (f (k (SUC n)) x) (f (k n) x))) /\
        real_lt
        (lnorm s p (\x. vector_sub (f (k (SUC n)) x) (f (k n) x)))
        (real_inv (real_pow (real_of_num 2) n)) [35] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [LNORM_POS_LE;
  LSPACE_SUB;
  ETA_AX;
  REAL_ARITH (parse_term "&1 <= p ==> &0 <= p")]),5,4,3,31,30;
        real_le
        (real_abs
        (lnorm s p (\x. vector_sub (f (k (SUC n)) x) (f (k n) x))))
        (real_inv (real_pow (real_of_num 2) n)) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= x /\\ x < y ==> abs x <= y"))),5,4,3,31,30,35;
        real_le
        (real_abs
        ((\i. lnorm s p (\x. vector_sub (f (k (SUC i)) x) (f (k i) x)))
        n))
        ((\n. real_pow (real_inv (real_of_num 2)) n) n) [37]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_INV_POW])),5,4,3,31,30,36;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC))),5,4,3,31,30,37;
      ?N.
          !n.
              n >= N /\ n IN (:num)
              ==> real_le
                  (real_abs
                  ((\i.
                        lnorm s p
                        (\x. vector_sub (f (k (SUC i)) x) (f (k i) x)))
                  n))
                  ((\n. real_pow (real_inv (real_of_num 2)) n) n) [38]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0"))),5,4,3,31,30,34;
      real_summable (:num) (\n. real_pow (real_inv (real_of_num 2)) n) /\
      (?N.
           !n.
               n >= N /\ n IN (:num)
               ==> real_le
                   (real_abs
                   ((\i.
                         lnorm s p
                         (\x. vector_sub (f (k (SUC i)) x) (f (k i) x)))
                   n))
                   ((\n. real_pow (real_inv (real_of_num 2)) n) n)) [39]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC)),5,4,3,31,30,33,38;
      ?g.
          real_summable (:num) g /\
          (?N.
               !n.
                   n >= N /\ n IN (:num)
                   ==> real_le
                       (real_abs
                       ((\i.
                             lnorm s p
                             (\x.
                                  vector_sub (f (k (SUC i)) x)
                                  (f (k i) x)))
                       n))
                       (g n)) [40]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. inv(&2) pow n"))),5,4,3,31,30,39;
      real_summable (:num)
      (\i. lnorm s p (\x. vector_sub (f (k (SUC i)) x) (f (k i) x))) [41]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_SUMMABLE_COMPARISON),5,4,3,31,30,40;
      (!i.
           (\x. vector_sub (f (k (SUC i)) x) (f (k i) x)) IN lspace s p) /\
      real_summable (:num)
      (\i. lnorm s p (\x. vector_sub (f (k (SUC i)) x) (f (k i) x))) [42]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LSPACE_SUB; ETA_AX; REAL_ARITH (parse_term "&1 <= p ==> &0 <= p")]),5,4,3,31,30,41;
      !g.
          g IN lspace s p /\
          (!e.
               real_lt (real_of_num 0) e
               ==> eventually
                   (\n.
                        real_lt
                        (lnorm s p
                        (\x.
                             vector_sub
                             (vsum (0..n)
                             (\i.
                                  vector_sub (f (k (SUC i)) x)
                                  (f (k i) x)))
                             (g x)))
                        e)
                   sequentially)
          ==> (?g.
                   g IN lspace s p /\
                   (!e.
                        real_lt (real_of_num 0) e
                        ==> (?N.
                                 !n.
                                     n >= N
                                     ==> real_lt
                                         (lnorm s p
                                         (\x. vector_sub (f n x) (g x)))
                                         e))) [43]
      proof
        let g be real^M->real^N;
        (!e.
             real_lt (real_of_num 0) e
             ==> eventually
                 (\n.
                      real_lt
                      (lnorm s p
                      (\x.
                           vector_sub
                           (vsum (0..n)
                           (\i.
                                vector_sub (f (k (SUC i)) x)
                                (f (k i) x)))
                           (g x)))
                      e)
                 sequentially)
        ==> g IN lspace s p
        ==> (?g.
                 g IN lspace s p /\
                 (!e.
                      real_lt (real_of_num 0) e
                      ==> (?N.
                               !n.
                                   n >= N
                                   ==> real_lt
                                       (lnorm s p
                                       (\x. vector_sub (f n x) (g x)))
                                       e))) [44]
        proof
          assume !e.
                     real_lt (real_of_num 0) e
                     ==> eventually
                         (\n.
                              real_lt
                              (lnorm s p
                              (\x.
                                   vector_sub
                                   (vsum (0..n)
                                   (\i.
                                        vector_sub (f (k (SUC i)) x)
                                        (f (k i) x)))
                                   (g x)))
                              e)
                         sequentially [45];
          assume g IN lspace s p [46];
          !e.
              real_lt (real_of_num 0) e
              ==> (?N.
                       !n.
                           n >= N
                           ==> real_lt
                               (lnorm s p
                               (\x.
                                    vector_sub (f n x)
                                    (vector_add (g x) (f (k 0) x))))
                               e) [47]
          proof
            let e be real;
            real_lt (real_of_num 0) e
            ==> (?N.
                     !n.
                         n >= N
                         ==> real_lt
                             (lnorm s p
                             (\x.
                                  vector_sub (f n x)
                                  (vector_add (g x) (f (k 0) x))))
                             e) [48]
            proof
              assume real_lt (real_of_num 0) e [49];
              !N1.
                  (!n.
                       N1 <= n
                       ==> real_lt
                           (lnorm s p
                           (\x.
                                vector_sub
                                (vector_sub (f (k (n + 1)) x)
                                (f (k 0) x))
                                (g x)))
                           (real_div e (real_of_num 2)))
                  ==> (?N.
                           !n.
                               n >= N
                               ==> real_lt
                                   (lnorm s p
                                   (\x.
                                        vector_sub (f n x)
                                        (vector_add (g x) (f (k 0) x))))
                                   e) [50]
              proof
                let N1 be num;
                assume !n.
                           N1 <= n
                           ==> real_lt
                               (lnorm s p
                               (\x.
                                    vector_sub
                                    (vector_sub (f (k (n + 1)) x)
                                    (f (k 0) x))
                                    (g x)))
                               (real_div e (real_of_num 2)) [51];
                !N2.
                    (!m n.
                         N2 <= m /\ N2 <= n
                         ==> real_lt
                             (lnorm s p
                             (\x. vector_sub (f m x) (f n x)))
                             (real_div e (real_of_num 2)))
                    ==> (?N.
                             !n.
                                 N <= n
                                 ==> real_lt
                                     (lnorm s p
                                     (\x.
                                          vector_sub (f n x)
                                          (vector_add (g x)
                                          (f (k 0) x))))
                                     e) [52]
                proof
                  let N2 be num;
                  assume !m n.
                             N2 <= m /\ N2 <= n
                             ==> real_lt
                                 (lnorm s p
                                 (\x. vector_sub (f m x) (f n x)))
                                 (real_div e (real_of_num 2)) [53];
                  !n.
                      MAX N1 N2 <= n
                      ==> real_lt
                          (lnorm s p
                          (\x.
                               vector_sub (f n x)
                               (vector_add (g x) (f (k 0) x))))
                          e [54]
                  proof
                    let n be num;
                    N2 <= n
                    ==> N1 <= n
                    ==> real_lt
                        (lnorm s p
                        (\x.
                             vector_sub (f n x)
                             (vector_add (g x) (f (k 0) x))))
                        e [55]
                    proof
                      assume N2 <= n [56];
                      assume N1 <= n [57];
                      N2 <= n + 1 [58]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,31,30,46,49,57,56;
                      0 <= k 0 [59]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [LE_0]),5,4,31,30,46,49,57,56;
                      !m. m <= k m ==> SUC m <= k (SUC m) [60]
                      proof
                        let m be num;
                        assume m <= k m [61];
                        m <= k m /\ k m < k (SUC m) [62]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,31,30,46,49,57,56,61;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term "m <= k m /\\ k m < k(SUC m) ==> SUC m <= k(SUC m)"))),5,4,31,30,46,49,57,56,61,62;
                      !m. m <= k m [63]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,31,30,46,49,57,56,59,60;
                      n + 1 <= k (n + 1) [64]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n + 1"), (parse_term "m:num"))),5,4,31,30,46,49,57,56,63;
                      N2 <= n + 1 /\ n + 1 <= k (n + 1) [65]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,31,30,46,49,57,56,58,64;
                      ?n'. N2 <= n' /\ n' <= k (n + 1) [66]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n + 1")),5,4,31,30,46,49,57,56,65;
                      N2 <= k (n + 1) [67]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),5,4,31,30,46,49,57,56,66;
                      real_lt
                      (lnorm s p
                      (\x.
                           vector_sub
                           (vector_sub (f (k (n + 1)) x) (f (k 0) x))
                           (g x)))
                      (real_div e (real_of_num 2))
                      ==> real_lt
                          (lnorm s p
                          (\x. vector_sub (f (k (n + 1)) x) (f n x)))
                          (real_div e (real_of_num 2))
                      ==> real_lt
                          (lnorm s p
                          (\x.
                               vector_sub (f n x)
                               (vector_add (g x) (f (k 0) x))))
                          e [68]
                      proof
                        assume real_lt
                               (lnorm s p
                               (\x.
                                    vector_sub
                                    (vector_sub (f (k (n + 1)) x)
                                    (f (k 0) x))
                                    (g x)))
                               (real_div e (real_of_num 2)) [69];
                        assume real_lt
                               (lnorm s p
                               (\x.
                                    vector_sub (f (k (n + 1)) x)
                                    (f n x)))
                               (real_div e (real_of_num 2)) [70];
                        real_lt
                        (lnorm s p
                        (\x.
                             vector_sub
                             (vector_sub (f (k (n + 1)) x) (f (k 0) x))
                             (g x)))
                        (real_div e (real_of_num 2)) /\
                        real_lt
                        (lnorm s p
                        (\x.
                             vector_neg
                             (vector_sub (f (k (n + 1)) x) (f n x))))
                        (real_div e (real_of_num 2)) [71]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [LNORM_NEG;
  LSPACE_SUB;
  ETA_AX;
  REAL_ARITH (parse_term "&1 <= p ==> &0 <= p")]),5,4,31,30,46,49,57,56,70,69;
                        real_le
                        (lnorm s p
                        (\x.
                             vector_add
                             (vector_sub
                              (vector_sub (f (k (n + 1)) x)
                              (f (k 0) x))
                             (g x))
                             (vector_neg
                             (vector_sub (f (k (n + 1)) x) (f n x)))))
                        (real_add
                         (lnorm s p
                         (\x.
                              vector_sub
                              (vector_sub (f (k (n + 1)) x)
                              (f (k 0) x))
                              (g x)))
                        (lnorm s p
                        (\x.
                             vector_neg
                             (vector_sub (f (k (n + 1)) x) (f n x)))))
                        ==> real_lt
                            (lnorm s p
                            (\x.
                                 vector_add
                                 (vector_sub
                                  (vector_sub (f (k (n + 1)) x)
                                  (f (k 0) x))
                                 (g x))
                                 (vector_neg
                                 (vector_sub (f (k (n + 1)) x) (f n x)))))
                            e [72]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "x < e / &2 /\\ y < e / &2 ==> z <= x + y ==> z < e"))),5,4,31,30,46,49,57,56,70,69,71;
                        ((\x.
                              vector_sub
                              (vector_sub (f (k (n + 1)) x)
                              (f (k 0) x))
                              (g x)) IN
                         lspace s p /\
                         (\x.
                              vector_neg
                              (vector_sub (f (k (n + 1)) x) (f n x))) IN
                         lspace s p /\
                         real_le (real_of_num 1) p
                         ==> real_le
                             (lnorm s p
                             (\x.
                                  vector_add
                                  (vector_sub
                                   (vector_sub (f (k (n + 1)) x)
                                   (f (k 0) x))
                                  (g x))
                                  (vector_neg
                                  (vector_sub (f (k (n + 1)) x)
                                  (f n x)))))
                             (real_add
                              (lnorm s p
                              (\x.
                                   vector_sub
                                   (vector_sub (f (k (n + 1)) x)
                                   (f (k 0) x))
                                   (g x)))
                             (lnorm s p
                             (\x.
                                  vector_neg
                                  (vector_sub (f (k (n + 1)) x)
                                  (f n x))))))
                        ==> real_lt
                            (lnorm s p
                            (\x.
                                 vector_add
                                 (vector_sub
                                  (vector_sub (f (k (n + 1)) x)
                                  (f (k 0) x))
                                 (g x))
                                 (vector_neg
                                 (vector_sub (f (k (n + 1)) x) (f n x)))))
                            e [73]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LSPACE_SUB;
  LSPACE_NEG;
  ETA_AX;
  REAL_ARITH (parse_term "&1 <= p ==> &0 <= p")]),5,4,31,30,46,49,57,56,70,69,72;
                        real_lt
                        (lnorm s p
                        (\x.
                             vector_add
                             (vector_sub
                              (vector_sub (f (k (n + 1)) x)
                              (f (k 0) x))
                             (g x))
                             (vector_neg
                             (vector_sub (f (k (n + 1)) x) (f n x)))))
                        e [74] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) LNORM_TRIANGLE)) lhand)
     snd)),5,4,31,30,46,49,57,56,70,69,73;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [VECTOR_ARITH
     (parse_term
        "f n x - (g x + f (k 0) x):real^N =\n        (f (k (n + 1)) x - f (k 0) x - g x) +\n        --(f (k (n + 1)) x - f n x)")]),5,4,31,30,46,49,57,56,70,69,74;
                      real_lt
                      (lnorm s p
                      (\x. vector_sub (f (k (n + 1)) x) (f n x)))
                      (real_div e (real_of_num 2))
                      ==> real_lt
                          (lnorm s p
                          (\x.
                               vector_sub
                               (vector_sub (f (k (n + 1)) x)
                               (f (k 0) x))
                               (g x)))
                          (real_div e (real_of_num 2))
                      ==> real_lt
                          (lnorm s p
                          (\x.
                               vector_sub (f n x)
                               (vector_add (g x) (f (k 0) x))))
                          e [75]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),5,4,31,30,46,49,57,56,68;
                      (N2 <= k (n + 1)
                       ==> real_lt
                           (lnorm s p
                           (\x. vector_sub (f (k (n + 1)) x) (f n x)))
                           (real_div e (real_of_num 2)))
                      ==> real_lt
                          (lnorm s p
                          (\x.
                               vector_sub
                               (vector_sub (f (k (n + 1)) x)
                               (f (k 0) x))
                               (g x)))
                          (real_div e (real_of_num 2))
                      ==> real_lt
                          (lnorm s p
                          (\x.
                               vector_sub (f n x)
                               (vector_add (g x) (f (k 0) x))))
                          e [76]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,31,30,46,49,57,56,67,75;
                      (N2 <= k (n + 1) /\ N2 <= n
                       ==> real_lt
                           (lnorm s p
                           (\x. vector_sub (f (k (n + 1)) x) (f n x)))
                           (real_div e (real_of_num 2)))
                      ==> (N1 <= n
                           ==> real_lt
                               (lnorm s p
                               (\x.
                                    vector_sub
                                    (vector_sub (f (k (n + 1)) x)
                                    (f (k 0) x))
                                    (g x)))
                               (real_div e (real_of_num 2)))
                      ==> real_lt
                          (lnorm s p
                          (\x.
                               vector_sub (f n x)
                               (vector_add (g x) (f (k 0) x))))
                          e [77]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,31,30,46,49,57,56,76;
                      (N1 <= n
                       ==> real_lt
                           (lnorm s p
                           (\x.
                                vector_sub
                                (vector_sub (f (k (n + 1)) x)
                                (f (k 0) x))
                                (g x)))
                           (real_div e (real_of_num 2)))
                      ==> real_lt
                          (lnorm s p
                          (\x.
                               vector_sub (f n x)
                               (vector_add (g x) (f (k 0) x))))
                          e [78]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPECL [parse_term "k(n + 1):num"; parse_term "n:num"]))),5,4,31,30,46,49,53,57,56,77;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; ""; ""] 1 (REMOVE_THEN "+" ((o) MP_TAC (SPEC (parse_term "n:num")))),5,4,31,30,46,49,51,53,57,56,78;
                    N1 <= n /\ N2 <= n
                    ==> real_lt
                        (lnorm s p
                        (\x.
                             vector_sub (f n x)
                             (vector_add (g x) (f (k 0) x))))
                        e [79]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""] 1 (STRIP_TAC),5,4,31,30,46,49,51,53,55;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "MAX N1 N2 <= n <=> N1 <= n /\\ N2 <= n")]),5,4,31,30,46,49,51,53,79;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""] 1 (EXISTS_TAC (parse_term "MAX N1 N2")),5,4,31,30,46,49,51,53,54;
                (?N.
                     !m n.
                         N <= m /\ N <= n
                         ==> real_lt
                             (lnorm s p
                             (\x. vector_sub (f m x) (f n x)))
                             (real_div e (real_of_num 2)))
                ==> (?N.
                         !n.
                             N <= n
                             ==> real_lt
                                 (lnorm s p
                                 (\x.
                                      vector_sub (f n x)
                                      (vector_add (g x) (f (k 0) x))))
                                 e) [80]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N2:num"))),5,4,31,30,46,49,51,52;
                (real_lt (real_of_num 0) (real_div e (real_of_num 2))
                 ==> (?N.
                          !m n.
                              m >= N /\ n >= N
                              ==> real_lt
                                  (lnorm s p
                                  (\x. vector_sub (f m x) (f n x)))
                                  (real_div e (real_of_num 2))))
                ==> (?N.
                         !n.
                             n >= N
                             ==> real_lt
                                 (lnorm s p
                                 (\x.
                                      vector_sub (f n x)
                                      (vector_add (g x) (f (k 0) x))))
                                 e) [81]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"] 1 (ASM_REWRITE_TAC [REAL_HALF; GE]),5,4,31,30,46,49,51,80;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "+"] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "e / &2")))),5,4,3,31,30,46,49,51,81;
              (?N.
                   !n.
                       N <= n
                       ==> real_lt
                           (lnorm s p
                           (\x.
                                vector_sub
                                (vector_sub (f (k (n + 1)) x)
                                (f (k 0) x))
                                (g x)))
                           (real_div e (real_of_num 2)))
              ==> (?N.
                       !n.
                           n >= N
                           ==> real_lt
                               (lnorm s p
                               (\x.
                                    vector_sub (f n x)
                                    (vector_add (g x) (f (k 0) x))))
                               e) [82]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "N1:num") (LABEL_TAC "+"))),5,4,3,31,30,46,49,50;
              (?N.
                   !n.
                       N <= n
                       ==> real_lt
                           (lnorm s p
                           (\x.
                                vector_sub
                                (vsum (0..n)
                                (\i.
                                     vector_sub (f (k (SUC i)) x)
                                     (f (k i) x)))
                                (g x)))
                           (real_div e (real_of_num 2)))
              ==> (?N.
                       !n.
                           n >= N
                           ==> real_lt
                               (lnorm s p
                               (\x.
                                    vector_sub (f n x)
                                    (vector_add (g x) (f (k 0) x))))
                               e) [83]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1; VSUM_DIFFS_ALT; LE_0]),5,4,3,31,30,46,49,82;
              (real_lt (real_of_num 0) (real_div e (real_of_num 2))
               ==> eventually
                   (\n.
                        real_lt
                        (lnorm s p
                        (\x.
                             vector_sub
                             (vsum (0..n)
                             (\i.
                                  vector_sub (f (k (SUC i)) x)
                                  (f (k i) x)))
                             (g x)))
                        (real_div e (real_of_num 2)))
                   sequentially)
              ==> (?N.
                       !n.
                           n >= N
                           ==> real_lt
                               (lnorm s p
                               (\x.
                                    vector_sub (f n x)
                                    (vector_add (g x) (f (k 0) x))))
                               e) [84]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_HALF; EVENTUALLY_SEQUENTIALLY]),5,4,3,31,30,46,49,83;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""] 1 (REMOVE_THEN "*" ((o) MP_TAC (SPEC (parse_term "e / &2")))),5,4,3,31,30,46,45,49,84;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"] 1 (DISCH_TAC),5,4,3,31,30,46,45,48;
          (\x. vector_add (g x) (f (k 0) x)) IN lspace s p /\
          (!e.
               real_lt (real_of_num 0) e
               ==> (?N.
                        !n.
                            n >= N
                            ==> real_lt
                                (lnorm s p
                                (\x.
                                     vector_sub (f n x)
                                     ((\x.
                                           vector_add (g x) (f (k 0) x))
                                     x)))
                                e)) [85]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"] 1 (ASM_SIMP_TAC
  [LSPACE_ADD; ETA_AX; REAL_ARITH (parse_term "&1 <= p ==> &0 <= p")])),5,4,3,31,30,46,45,47;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"] 1 (EXISTS_TAC (parse_term "\\x. (g:real^M->real^N) x + f (k 0:num) x")),5,4,3,31,30,46,45,85;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "*"))),5,4,3,31,30,44;
      (?g.
           g IN lspace s p /\
           (!e.
                real_lt (real_of_num 0) e
                ==> eventually
                    (\n.
                         real_lt
                         (lnorm s p
                         (\x.
                              vector_sub
                              (vsum (0..n)
                              (\i.
                                   vector_sub (f (k (SUC i)) x)
                                   (f (k i) x)))
                              (g x)))
                         e)
                    sequentially))
      ==> (?g.
               g IN lspace s p /\
               (!e.
                    real_lt (real_of_num 0) e
                    ==> (?N.
                             !n.
                                 n >= N
                                 ==> real_lt
                                     (lnorm s p
                                     (\x. vector_sub (f n x) (g x)))
                                     e))) [86]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "g:real^M->real^N") MP_TAC)),5,4,3,31,30,43;
      ((!i.
            (\x. vector_sub (f (k (SUC i)) x) (f (k i) x)) IN
            lspace s p) /\
       real_summable (:num)
       (\i. lnorm s p (\x. vector_sub (f (k (SUC i)) x) (f (k i) x)))
       ==> (?g.
                g IN lspace s p /\
                (!e.
                     real_lt (real_of_num 0) e
                     ==> eventually
                         (\n.
                              real_lt
                              (lnorm s p
                              (\x.
                                   vector_sub
                                   (vsum (0..n)
                                   (\i.
                                        vector_sub (f (k (SUC i)) x)
                                        (f (k i) x)))
                                   (g x)))
                              e)
                         sequentially)))
      ==> (?g.
               g IN lspace s p /\
               (!e.
                    real_lt (real_of_num 0) e
                    ==> (?N.
                             !n.
                                 n >= N
                                 ==> real_lt
                                     (lnorm s p
                                     (\x. vector_sub (f n x) (g x)))
                                     e))) [87]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,31,30,42,86;
      (real_le (real_of_num 1) p /\
       (!i.
            (\n x. vector_sub (f (k (SUC n)) x) (f (k n) x)) i IN
            lspace s p) /\
       real_summable (:num)
       (\i.
            lnorm s p
            ((\n x. vector_sub (f (k (SUC n)) x) (f (k n) x)) i))
       ==> (?g.
                g IN lspace s p /\
                (!e.
                     real_lt (real_of_num 0) e
                     ==> eventually
                         (\n.
                              real_lt
                              (lnorm s p
                              (\x.
                                   vector_sub
                                   (vsum (0..n)
                                   (\i.
                                        (\n x.
                                             vector_sub
                                             (f (k (SUC n)) x)
                                             (f (k n) x))
                                        i
                                        x))
                                   (g x)))
                              e)
                         sequentially)))
      ==> (?g.
               g IN lspace s p /\
               (!e.
                    real_lt (real_of_num 0) e
                    ==> (?N.
                             !n.
                                 n >= N
                                 ==> real_lt
                                     (lnorm s p
                                     (\x. vector_sub (f n x) (g x)))
                                     e))) [88]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),5,4,3,31,30,87;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\n x. f (k(SUC n)) x - (f:num->real^M->real^N) (k n) x";
     parse_term "p:real";
     parse_term "s:real^M->bool"] LSPACE_SUMMABLE_UNIV)),5,4,3,31,30,88;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?k:num->num.\n        (!n. k n < k (SUC n)) /\\\n        (!n. lnorm s p ((\\x. f (k(SUC n)) x - f (k n) x):real^M->real^N)\n             < inv(&2 pow n))")
  STRIP_ASSUME_TAC),5,4,3,28,29;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A sort of dominated convergence theorem for L_p spaces.                   *)
(* ------------------------------------------------------------------------- *)

let LSPACE_DOMINATED_CONVERGENCE = Miz3_inline.prove
 (`!f:num->real^M->real^N g h:real^M->real^N s p k.
        &0 < p /\
        (!n. (f n) IN lspace s p) /\ h IN lspace s p /\
        (!n x. x IN s ==> norm(f n x) <= norm(h x)) /\
        negligible k /\
        (!x. x IN s DIFF k ==> ((\n. f n x) --> g(x)) sequentially)
        ==> g IN lspace s p /\
            ((\n. lnorm s p (\x. f n x - g x)) ---> &0) sequentially`,
  ("@binding:Multivariate/lpspaces.ml:1348:4:LSPACE_DOMINATED_CONVERGENCE:0", {miz|!(f :num->real^M->real^N) g (h :real^M->real^N) s p k.
    real_lt (real_of_num 0) p /\
    (!n. (f :num->real^M->real^N) n IN lspace s p) /\
    (h :real^M->real^N) IN lspace s p /\
    (!n x.
         x IN s
         ==> real_le (vector_norm ((f :num->real^M->real^N) n x))
             (vector_norm ((h :real^M->real^N) x))) /\
    negligible k /\
    (!x.
         x IN s DIFF k
         ==> ((\n. (f :num->real^M->real^N) n x) --> g x) sequentially)
    ==> g IN lspace s p /\
        ((\n.
              lnorm s p
              (\x. vector_sub ((f :num->real^M->real^N) n x) (g x))) --->
         (real_of_num 0))
        sequentially [1]
proof
  !(h :real^M->real^N) g k s p (f :num->real^M->real^N).
      real_lt (real_of_num 0) p /\
      (!n. (f :num->real^M->real^N) n IN lspace s p) /\
      (h :real^M->real^N) IN lspace s p /\
      (!n x.
           x IN s
           ==> real_le (vector_norm ((f :num->real^M->real^N) n x))
               (vector_norm ((h :real^M->real^N) x))) /\
      negligible k /\
      (!x.
           x IN s DIFF k
           ==> ((\n. (f :num->real^M->real^N) n x) --> g x)
               sequentially)
      ==> g IN lspace s p /\
          ((\n.
                lnorm s p
                (\x. vector_sub ((f :num->real^M->real^N) n x) (g x))) --->
           (real_of_num 0))
          sequentially [2]
  proof
    let h g be real^M->real^N;
    let k s be real^M->bool;
    let p be real;
    let f be num->real^M->real^N;
    (!x. x IN s DIFF k ==> ((\n. f n x) --> g x) sequentially)
    ==> negligible k
    ==> (!n x. x IN s ==> real_le (vector_norm (f n x)) (vector_norm (h x)))
    ==> h IN lspace s p
    ==> (!n. f n IN lspace s p)
    ==> real_lt (real_of_num 0) p
    ==> g IN lspace s p /\
    ((\n. lnorm s p (\x. vector_sub (f n x) (g x))) ---> (real_of_num 0))
    sequentially [3]
    proof
      assume !x. x IN s DIFF k ==> ((\n. f n x) --> g x) sequentially [4];
      assume negligible k [5];
      assume !n x.
                 x IN s
                 ==> real_le (vector_norm (f n x)) (vector_norm (h x)) [6];
      assume h IN lspace s p [7];
      assume !n. f n IN lspace s p [8];
      assume real_lt (real_of_num 0) p [9];
      !k'.
          (\x. lift (vector_norm (f k' x) rpow p)) integrable_on
          s DIFF k [10]
      proof
        let k be num;
        s DIFF (s DIFF (k :real^M->bool)) UNION s DIFF (k :real^M->bool) DIFF s SUBSET (k :real^M->bool) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),9,8,7,6,4;
        negligible (s DIFF (s DIFF (k :real^M->bool)) UNION s DIFF (k :real^M->bool) DIFF s) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] NEGLIGIBLE_SUBSET)))),9,8,7,6,5,4,11;
        (\x. lift (vector_norm (f k x) rpow p)) integrable_on s
        ==> (\x. lift (vector_norm (f k x) rpow p)) integrable_on
            s DIFF (k :real^M->bool) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_SPIKE_SET),9,8,7,6,5,4,12;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (MATCH_MP LSPACE_IMP_INTEGRABLE))
     (SPEC (parse_term "k:num")))),9,8,7,6,5,4,13;
      s DIFF (s DIFF k) UNION s DIFF k DIFF s SUBSET k [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),9,8,7,6,4;
      negligible (s DIFF (s DIFF k) UNION s DIFF k DIFF s) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] NEGLIGIBLE_SUBSET)))),9,8,7,6,5,4,14;
      (\x. lift (vector_norm (h x) rpow p)) integrable_on s
      ==> (\x. lift (vector_norm (h x) rpow p)) integrable_on s DIFF k [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_SPIKE_SET),9,8,7,6,5,4,15;
      (\x. lift (vector_norm (h x) rpow p)) integrable_on s DIFF k [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP LSPACE_IMP_INTEGRABLE))),9,8,7,6,5,4,16;
      !k' x.
          x IN s DIFF k
          ==> real_le
              (vector_norm (lift (vector_norm (f k' x) rpow p)))
              (drop (lift (vector_norm (h x) rpow p))) [18]
      proof
        let k be num;
        let x be real^M;
        ~((x:real^M) IN (k:real^M->bool))
        ==> (x:real^M) IN (s:real^M->bool)
        ==> (real_le:real->real->bool)
            ((vector_norm:real^1->real)
            ((lift:real->real^1)
            ((vector_norm:real^N->real)
             ((f:num->real^M->real^N) (k:num) (x:real^M)) rpow
             (p:real))))
            ((drop:real^1->real)
            ((lift:real->real^1)
            ((vector_norm:real^N->real) ((h:real^M->real^N) (x:real^M)) rpow
             (p:real)))) [19]
        proof
          assume ~(x IN (k :real^M->bool)) [20];
          assume x IN s [21];
          real_le (real_of_num 0) (vector_norm (f k x)) /\
          real_le (vector_norm (f k x)) (vector_norm (h x)) /\
          real_le (real_of_num 0) p [22]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [NORM_POS_LE; REAL_LT_IMP_LE]),9,8,7,6,5,4,21,20;
          real_le (vector_norm (f k x) rpow p)
          (vector_norm (h x) rpow p) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RPOW_LE2),9,8,7,6,5,4,21,20,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_LIFT; REAL_ABS_RPOW; REAL_ABS_NORM; LIFT_DROP]),9,8,7,6,5,4,21,20,23;
        (x:real^M) IN (s:real^M->bool) /\
        ~((x:real^M) IN (k:real^M->bool))
        ==> (real_le:real->real->bool)
            ((vector_norm:real^1->real)
            ((lift:real->real^1)
            ((vector_norm:real^N->real)
             ((f:num->real^M->real^N) (k:num) (x:real^M)) rpow
             (p:real))))
            ((drop:real^1->real)
            ((lift:real->real^1)
            ((vector_norm:real^N->real) ((h:real^M->real^N) (x:real^M)) rpow
             (p:real)))) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,8,7,6,5,4,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF]),9,8,7,6,5,4,24;
      !x.
          x IN s DIFF k
          ==> ((\k. lift (vector_norm (f k x) rpow p)) -->
               lift (vector_norm (g x) rpow p))
              sequentially [25]
      proof
        let x be real^M;
        x IN s DIFF k
        ==> ((\k. lift (vector_norm (f k x) rpow p)) -->
             lift (vector_norm (g x) rpow p))
            sequentially [26]
        proof
          assume x IN s DIFF k [27];
          drop ((lift o vector_norm) (g x)) = (real_of_num 0)
          ==> real_le (real_of_num 0) p [28]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),9,8,7,6,5,27;
          (\k. k rpow p) real_continuous
          atreal (drop ((lift o vector_norm) (g x))) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_AT_RPOW),9,8,7,6,5,27,28;
          lift o (\k. k rpow p) o drop continuous
          at (lift (drop ((lift o vector_norm) (g x)))) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_CONTINUOUS_CONTINUOUS_ATREAL]),9,8,7,6,5,27,29;
          lift o (\k. k rpow p) o drop continuous
          at ((lift o vector_norm) (g x)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM LIFT_DROP]),9,8,7,6,5,27,30;
          lift o vector_norm continuous at (g x) /\
          lift o (\k. k rpow p) o drop continuous
          at ((lift o vector_norm) (g x)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONTINUOUS_AT_LIFT_NORM]),9,8,7,6,5,27,31;
          (lift o (\k. k rpow p) o drop) o lift o vector_norm continuous
          at (g x) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONTINUOUS_AT_COMPOSE),9,8,7,6,5,27,32;
          ((lift o (\x. x rpow p) o drop) o lift o vector_norm continuous
           at (g x)
           ==> ((\x'. lift (vector_norm (f x' x) rpow p)) -->
                lift (vector_norm (g x) rpow p))
               sequentially)
          ==> ((\k. lift (vector_norm (f k x) rpow p)) -->
               lift (vector_norm (g x) rpow p))
              sequentially [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),9,8,7,6,5,27,33;
          ((lift o (\x. x rpow p) o drop) o lift o vector_norm continuous
           at (g x)
           ==> ((\x'. lift (drop (lift (vector_norm (f x' x))) rpow p)) -->
                lift (drop (lift (vector_norm (g x))) rpow p))
               sequentially)
          ==> ((\k. lift (vector_norm (f k x) rpow p)) -->
               lift (vector_norm (g x) rpow p))
              sequentially [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; LIFT_DROP]),9,8,7,6,5,27,34;
          ((lift o (\x. x rpow p) o drop) o lift o vector_norm continuous
           at (g x)
           ==> ((\x'.
                     ((lift o (\x. x rpow p) o drop) o
                      lift o
                      vector_norm)
                     ((\n. f n x) x')) -->
                ((lift o (\x. x rpow p) o drop) o lift o vector_norm)
                (g x))
               sequentially)
          ==> ((\k. lift (vector_norm (f k x) rpow p)) -->
               lift (vector_norm (g x) rpow p))
              sequentially [36]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [o_THM; DROP_VEC; RPOW_ZERO; REAL_LT_IMP_NZ; LIFT_NUM])),9,8,7,6,5,27,35;
          ((\n. f n x) --> g x) sequentially
          ==> ((\k. lift (vector_norm (f k x) rpow p)) -->
               lift (vector_norm (g x) rpow p))
              sequentially [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o)
     ((o) MP_TAC
        (ISPEC
           (parse_term
              "(lift o (\\x. x rpow p) o  drop) o (lift o (norm:real^N->real))")))
     (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] LIM_CONTINUOUS_FUNCTION)))),9,8,7,6,5,27,36;
          (x IN s DIFF k ==> ((\n. f n x) --> g x) sequentially)
          ==> ((\k. lift (vector_norm (f k x) rpow p)) -->
               lift (vector_norm (g x) rpow p))
              sequentially [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,27,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:real^M")))),9,8,7,6,5,4,27,38;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),9,8,7,6,5,4,26;
      (!k'.
           (\x. lift (vector_norm (f k' x) rpow p)) integrable_on
           s DIFF k) /\
      (\x. lift (vector_norm (h x) rpow p)) integrable_on s DIFF k /\
      (!k' x.
           x IN s DIFF k
           ==> real_le
               (vector_norm (lift (vector_norm (f k' x) rpow p)))
               (drop (lift (vector_norm (h x) rpow p)))) /\
      (!x.
           x IN s DIFF k
           ==> ((\k. lift (vector_norm (f k x) rpow p)) -->
                lift (vector_norm (g x) rpow p))
               sequentially) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),9,8,7,6,5,4,10,17,18,25;
      ((\k'.
            integral (s DIFF k)
            (\x. lift (vector_norm (f k' x) rpow p))) -->
       integral (s DIFF k) (\x. lift (vector_norm (g x) rpow p)))
      sequentially
      ==> (\x. lift (vector_norm (g x) rpow p)) integrable_on s DIFF k
      ==> g IN lspace s p /\
          ((\n. lnorm s p (\x. vector_sub (f n x) (g x))) --->
           (real_of_num 0))
          sequentially [40]
      proof
        assume ((\k'.
                     integral (s DIFF k)
                     (\x. lift (vector_norm (f k' x) rpow p))) -->
                integral (s DIFF k)
                (\x. lift (vector_norm (g x) rpow p)))
               sequentially [41];
        assume (\x. lift (vector_norm (g x) rpow p)) integrable_on
               s DIFF k [42];
        ((\k'.
              integral (s DIFF k)
              (\x. lift (vector_norm (f k' x) rpow p))) -->
         integral (s DIFF k) (\x. lift (vector_norm (g x) rpow p)))
        sequentially
        ==> (\x. lift (vector_norm (g x) rpow p)) integrable_on
            s DIFF k
        ==> (!x. x IN s DIFF k ==> ((\n. f n x) --> g x) sequentially)
        ==> negligible k
        ==> (!n x.
                 x IN s
                 ==> real_le (vector_norm (f n x)) (vector_norm (h x)))
        ==> h measurable_on s /\
            (\x. lift (vector_norm (h x) rpow p)) integrable_on s
        ==> (!n.
                 f n measurable_on s /\
                 (\x. lift (vector_norm (f n x) rpow p)) integrable_on
                 s)
        ==> (!n. f n measurable_on s) [43]
        proof
          assume ((\k'.
                       integral (s DIFF k)
                       (\x. lift (vector_norm (f k' x) rpow p))) -->
                  integral (s DIFF k)
                  (\x. lift (vector_norm (g x) rpow p)))
                 sequentially [44];
          assume (\x. lift (vector_norm (g x) rpow p)) integrable_on
                 s DIFF k [45];
          assume !x.
                     x IN s DIFF k
                     ==> ((\n. f n x) --> g x) sequentially [46];
          assume negligible k [47];
          assume !n x.
                     x IN s
                     ==> real_le (vector_norm (f n x))
                         (vector_norm (h x)) [48];
          assume h measurable_on s /\
                 (\x. lift (vector_norm (h x) rpow p)) integrable_on s [49];
          assume !n.
                     f n measurable_on s /\
                     (\x. lift (vector_norm (f n x) rpow p)) integrable_on
                     s [50];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),9,50,49,48,47,46,45,44;
        !n. f n measurable_on s [51]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [lspace; IN_ELIM_THM])),9,8,7,6,5,4,42,41,43;
        (!n. f n measurable_on s) /\
        negligible k /\
        (!x. x IN s DIFF k ==> ((\n. f n x) --> g x) sequentially) [52]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,4,42,41,51;
        ?k.
            (!n. f n measurable_on s) /\
            negligible k /\
            (!x. x IN s DIFF k ==> ((\n. f n x) --> g x) sequentially) [53]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:real^M->bool")),9,8,7,6,5,4,42,41,52;
        ?f k.
            (!n. f n measurable_on s) /\
            negligible k /\
            (!x. x IN s DIFF k ==> ((\n. f n x) --> g x) sequentially) [54]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "f:num->real^M->real^N")),9,8,7,6,5,4,42,41,53;
        g measurable_on s [55]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_ON_LIMIT),9,8,7,6,5,4,42,41,54;
        s DIFF k DIFF s UNION s DIFF (s DIFF k) SUBSET k [56]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SET_TAC []),9,8,7,6,4,41;
        negligible (s DIFF k DIFF s UNION s DIFF (s DIFF k)) [57]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] NEGLIGIBLE_SUBSET)))),9,8,7,6,5,4,41,56;
        (\x. lift (vector_norm (g x) rpow p)) integrable_on s [58] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (REWRITE_RULE [TAUT (parse_term "a ==> b ==> c <=> b ==> a ==> c")]
           INTEGRABLE_SPIKE_SET)))),9,8,7,6,5,4,42,41,57;
        g measurable_on s /\
        (\x. lift (vector_norm (g x) rpow p)) integrable_on s [59]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,4,42,41,55,58;
        g IN lspace s p [60]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [lspace; IN_ELIM_THM]),9,8,7,6,5,4,42,41,59;
        g IN lspace s p
        ==> ((\n. lnorm s p (\x. vector_sub (f n x) (g x))) --->
             (real_of_num 0))
            sequentially [61]
        proof
          assume g IN lspace s p [62];
          !x.
              x IN s DIFF k
              ==> real_le (vector_norm (g x)) (vector_norm (h x)) [63]
          proof
            let x be real^M;
            x IN s DIFF k
            ==> real_le (vector_norm (g x)) (vector_norm (h x)) [64]
            proof
              assume x IN s DIFF k [65];
              x IN s /\ ~(x IN k)
              ==> g IN lspace s p
              ==> ((\k'.
                        integral (s DIFF k)
                        (\x. lift (vector_norm (f k' x) rpow p))) -->
                   integral (s DIFF k)
                   (\x. lift (vector_norm (g x) rpow p)))
                  sequentially
              ==> (\x. lift (vector_norm (g x) rpow p)) integrable_on
                  s DIFF k
              ==> (!x.
                       x IN s /\ ~(x IN k)
                       ==> ((\n. f n x) --> g x) sequentially)
              ==> (!x'.
                       (\x'.
                            real_le (vector_norm (f x' x))
                            (vector_norm (h x)))
                       x') [66]
              proof
                assume x IN s /\ ~(x IN k) [67];
                assume g IN lspace s p [68];
                assume ((\k'.
                             integral (s DIFF k)
                             (\x. lift (vector_norm (f k' x) rpow p))) -->
                        integral (s DIFF k)
                        (\x. lift (vector_norm (g x) rpow p)))
                       sequentially [69];
                assume (\x. lift (vector_norm (g x) rpow p)) integrable_on
                       s DIFF k [70];
                assume !x.
                           x IN s /\ ~(x IN k)
                           ==> ((\n. f n x) --> g x) sequentially [71];
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [])),9,8,7,6,5,71,70,69,68,67;
              !x'.
                  (\x'.
                       real_le (vector_norm (f x' x))
                       (vector_norm (h x)))
                  x' [72]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_DIFF]))),9,8,7,6,5,4,42,41,62,65,66;
              eventually
              (\x'. real_le (vector_norm (f x' x)) (vector_norm (h x)))
              sequentially [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALWAYS_EVENTUALLY),9,8,7,6,5,4,42,41,62,65,72;
              ~trivial_limit sequentially /\
              ((\n. f n x) --> g x) sequentially /\
              eventually
              (\x'.
                   real_le (vector_norm ((\n. f n x) x'))
                   (vector_norm (h x)))
              sequentially [74]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [TRIVIAL_LIMIT_SEQUENTIALLY])),9,8,7,6,5,4,42,41,62,65,73;
              ?f.
                  ~trivial_limit sequentially /\
                  (f --> g x) sequentially /\
                  eventually
                  (\x'.
                       real_le (vector_norm (f x')) (vector_norm (h x)))
                  sequentially [75]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. (f:num->real^M->real^N) n x")),9,8,7,6,5,4,42,41,62,65,74;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ISPEC (parse_term "sequentially") LIM_NORM_UBOUND)),9,8,7,6,5,4,42,41,62,65,75;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,8,7,6,5,4,42,41,62,64;
          (!x.
               x IN s DIFF k
               ==> real_le (vector_norm (g x)) (vector_norm (h x)))
          ==> ((\n. lnorm s p (\x. vector_sub (f n x) (g x))) --->
               (real_of_num 0))
              sequentially [76]
          proof
            assume !x.
                       x IN s DIFF k
                       ==> real_le (vector_norm (g x))
                           (vector_norm (h x)) [77];
            !k'.
                (\x.
                     lift
                     (vector_norm (vector_sub (f k' x) (g x)) rpow p)) integrable_on
                s DIFF k [78]
            proof
              let k be num;
              (\x. vector_sub (f k x) (g x)) IN lspace s p [79]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LSPACE_SUB; REAL_LT_IMP_LE; ETA_AX]),9,8,7,6,5,4,42,41,62,77;
              (\x.
                   lift (vector_norm (vector_sub (f k x) (g x)) rpow p)) integrable_on
              s
              ==> (\x.
                       lift
                       (vector_norm (vector_sub (f k x) (g x)) rpow p)) integrable_on
                  s DIFF (k :real^M->bool) [80]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_SPIKE_SET),9,8,7,6,5,4,42,41,62,77,15;
              (\x.
                   lift
                   (vector_norm ((\x. vector_sub (f k x) (g x)) x) rpow
                    p)) integrable_on
              s
              ==> (\x.
                       lift
                       (vector_norm (vector_sub (f k x) (g x)) rpow p)) integrable_on
                  s DIFF (k :real^M->bool) [81]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),9,8,7,6,5,4,42,41,62,77,80;
              (\x. vector_sub (f k x) (g x)) IN lspace s p
              ==> (\x.
                       lift
                       (vector_norm (vector_sub (f k x) (g x)) rpow p)) integrable_on
                  s DIFF (k :real^M->bool) [82]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP LSPACE_IMP_INTEGRABLE))),9,8,7,6,5,4,42,41,62,77,81;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(\\x. (f:num->real^M->real^N) k x - g x) IN lspace s p")
  MP_TAC),9,8,7,6,5,4,42,41,62,77,79,82;
            (\x.
                 real_abs (real_of_num 2) rpow p %
                 lift (vector_norm (h x) rpow p)) integrable_on
            s DIFF k [83]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_CMUL),9,8,7,6,5,4,42,41,62,77,17;
            (\x. lift (vector_norm ((real_of_num 2) % h x) rpow p)) integrable_on
            s DIFF k [84]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_MUL; RPOW_MUL; LIFT_CMUL]),9,8,7,6,5,4,42,41,62,77,83;
            !k' x.
                x IN s DIFF k
                ==> real_le
                    (vector_norm
                    (lift
                    (vector_norm (vector_sub (f k' x) (g x)) rpow p)))
                    (drop
                    (lift (vector_norm ((real_of_num 2) % h x) rpow p))) [85]
            proof
              let k be num;
              let x be real^M;
              ~((x:real^M) IN (k:real^M->bool))
              ==> (x:real^M) IN (s:real^M->bool)
              ==> (real_le:real->real->bool)
                  ((vector_norm:real^1->real)
                  ((lift:real->real^1)
                  ((vector_norm:real^N->real)
                   ((vector_sub:real^N->real^N->real^N)
                    ((f:num->real^M->real^N) (k:num) (x:real^M))
                   ((g:real^M->real^N) (x:real^M))) rpow
                   (p:real))))
                  ((drop:real^1->real)
                  ((lift:real->real^1)
                  ((vector_norm:real^N->real)
                   (((real_of_num:num->real) 2) %
                    (h:real^M->real^N) (x:real^M)) rpow
                   (p:real)))) [86]
              proof
                assume ~(x IN (k :real^M->bool)) [87];
                assume x IN s [88];
                real_le (vector_norm (f k x)) (vector_norm (h x)) /\
                real_le (vector_norm (g x)) (vector_norm (h x)) [89]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [IN_DIFF]),9,8,7,6,5,4,42,41,62,77,88,87;
                real_le (vector_norm (vector_sub (f k x) (g x)))
                (vector_norm ((real_of_num 2) % h x)) [90]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NORM_ARITH
     (parse_term
        "norm(x:real^N) <= norm(z) /\\ norm(y) <= norm z\n         ==> norm(x - y) <= norm(&2 % z:real^N)"))),9,8,7,6,5,4,42,41,62,77,88,87,89;
                real_le (real_of_num 0)
                (vector_norm (vector_sub (f k x) (g x))) /\
                real_le (vector_norm (vector_sub (f k x) (g x)))
                (vector_norm ((real_of_num 2) % h x)) /\
                real_le (real_of_num 0) p [91]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NORM_POS_LE; REAL_LT_IMP_LE]),9,8,7,6,5,4,42,41,62,77,88,87,90;
                real_le (vector_norm (vector_sub (f k x) (g x)) rpow p)
                (vector_norm ((real_of_num 2) % h x) rpow p) [92]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RPOW_LE2),9,8,7,6,5,4,42,41,62,77,88,87,91;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_LIFT; REAL_ABS_RPOW; REAL_ABS_NORM; LIFT_DROP]),9,8,7,6,5,4,42,41,62,77,88,87,92;
              (x:real^M) IN (s:real^M->bool) /\
              ~((x:real^M) IN (k:real^M->bool))
              ==> (real_le:real->real->bool)
                  ((vector_norm:real^1->real)
                  ((lift:real->real^1)
                  ((vector_norm:real^N->real)
                   ((vector_sub:real^N->real^N->real^N)
                    ((f:num->real^M->real^N) (k:num) (x:real^M))
                   ((g:real^M->real^N) (x:real^M))) rpow
                   (p:real))))
                  ((drop:real^1->real)
                  ((lift:real->real^1)
                  ((vector_norm:real^N->real)
                   (((real_of_num:num->real) 2) %
                    (h:real^M->real^N) (x:real^M)) rpow
                   (p:real)))) [93]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,8,7,6,5,4,42,41,62,77,86;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF]),9,8,7,6,5,4,42,41,62,77,93;
            !x.
                x IN s DIFF k
                ==> ((\k.
                          lift
                          (vector_norm (vector_sub (f k x) (g x)) rpow
                           p)) -->
                     vec 0)
                    sequentially [94]
            proof
              let x be real^M;
              x IN s DIFF k
              ==> ((\k.
                        lift
                        (vector_norm (vector_sub (f k x) (g x)) rpow p)) -->
                   vec 0)
                  sequentially [95]
              proof
                assume x IN s DIFF k [96];
                drop ((lift o (vector_norm :real^N->real)) (vec 0)) =
                (real_of_num 0)
                ==> real_le (real_of_num 0) p [97]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),9,8,7,6,5,42,41,62,77,96;
                (\k. k rpow p) real_continuous
                atreal
                (drop ((lift o (vector_norm :real^N->real)) (vec 0))) [98]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_AT_RPOW),9,8,7,6,5,42,41,62,77,96,97;
                lift o (\k. k rpow p) o drop continuous
                at
                (lift
                (drop ((lift o (vector_norm :real^N->real)) (vec 0)))) [99]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_CONTINUOUS_CONTINUOUS_ATREAL]),9,8,7,6,5,42,41,62,77,96,98;
                lift o (\k. k rpow p) o drop continuous
                at ((lift o (vector_norm :real^N->real)) (vec 0)) [100]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM LIFT_DROP]),9,8,7,6,5,42,41,62,77,96,99;
                lift o (vector_norm :real^N->real) continuous
                at (vec 0) /\
                lift o (\k. k rpow p) o drop continuous
                at ((lift o (vector_norm :real^N->real)) (vec 0)) [101]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONTINUOUS_AT_LIFT_NORM]),9,8,7,6,5,42,41,62,77,96,100;
                (lift o (\k. k rpow p) o drop) o
                lift o
                (vector_norm :real^N->real) continuous
                at (vec 0) [102]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONTINUOUS_AT_COMPOSE),9,8,7,6,5,42,41,62,77,96,101;
                ((lift o (\x. x rpow p) o drop) o lift o vector_norm continuous
                 at (vec 0 :real^N)
                 ==> ((\x'.
                           lift
                           (vector_norm (vector_sub (f x' x) (g x)) rpow
                            p)) -->
                      vec 0)
                     sequentially)
                ==> ((\k.
                          lift
                          (vector_norm (vector_sub (f k x) (g x)) rpow
                           p)) -->
                     vec 0)
                    sequentially [103]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),9,8,7,6,5,42,41,62,77,96,102;
                ((lift o (\x. x rpow p) o drop) o lift o vector_norm continuous
                 at (vec 0 :real^N)
                 ==> ((\x'.
                           lift
                           (drop
                            (lift
                            (vector_norm (vector_sub (f x' x) (g x)))) rpow
                            p)) -->
                      lift
                      (drop (lift (vector_norm (vec 0 :real^N))) rpow
                       p))
                     sequentially)
                ==> ((\k.
                          lift
                          (vector_norm (vector_sub (f k x) (g x)) rpow
                           p)) -->
                     vec 0)
                    sequentially [104]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NORM_0; RPOW_ZERO; REAL_LT_IMP_NZ; LIFT_DROP; LIFT_NUM]),9,8,7,6,5,42,41,62,77,96,103;
                ((lift o (\x. x rpow p) o drop) o lift o vector_norm continuous
                 at (vec 0 :real^N)
                 ==> ((\x'.
                           ((lift o (\x. x rpow p) o drop) o
                            lift o
                            vector_norm)
                           ((\x'. vector_sub ((\n. f n x) x') (g x))
                           x')) -->
                      ((lift o (\x. x rpow p) o drop) o
                       lift o
                       vector_norm)
                      (vec 0 :real^N))
                     sequentially)
                ==> ((\k.
                          lift
                          (vector_norm (vector_sub (f k x) (g x)) rpow
                           p)) -->
                     vec 0)
                    sequentially [105]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [o_THM; DROP_VEC; RPOW_ZERO; REAL_LT_IMP_NZ; LIFT_NUM])),9,8,7,6,5,42,41,62,77,96,104;
                ((\x'. vector_sub ((\n. f n x) x') (g x)) --> vec 0)
                sequentially
                ==> ((\k.
                          lift
                          (vector_norm (vector_sub (f k x) (g x)) rpow
                           p)) -->
                     vec 0)
                    sequentially [106]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o)
     ((o) MP_TAC
        (ISPEC
           (parse_term
              "(lift o (\\x. x rpow p) o  drop) o (lift o (norm:real^N->real))")))
     (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] LIM_CONTINUOUS_FUNCTION))))),9,8,7,6,5,42,41,62,77,96,105;
                ((\n. f n x) --> g x) sequentially
                ==> ((\k.
                          lift
                          (vector_norm (vector_sub (f k x) (g x)) rpow
                           p)) -->
                     vec 0)
                    sequentially [107]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [LIM_NULL]),9,8,7,6,5,42,41,62,77,96,106;
                (x IN s DIFF k ==> ((\n. f n x) --> g x) sequentially)
                ==> ((\k.
                          lift
                          (vector_norm (vector_sub (f k x) (g x)) rpow
                           p)) -->
                     vec 0)
                    sequentially [108]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,42,41,62,77,96,107;
                (!x.
                     x IN s DIFF k
                     ==> ((\n. f n x) --> g x) sequentially)
                ==> ((\k.
                          lift
                          (vector_norm (vector_sub (f k x) (g x)) rpow
                           p)) -->
                     vec 0)
                    sequentially [109]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "x:real^M")))),9,8,7,6,5,42,41,62,77,96,108;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!x. x IN s DIFF k\n            ==> ((\\n. (f:num->real^M->real^N) n x) --> g x) sequentially")),9,8,7,6,5,4,42,41,62,77,96,109;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),9,8,7,6,5,4,42,41,62,77,95;
            (!k'.
                 (\x.
                      lift
                      (vector_norm (vector_sub (f k' x) (g x)) rpow p)) integrable_on
                 s DIFF k) /\
            (\x. lift (vector_norm ((real_of_num 2) % h x) rpow p)) integrable_on
            s DIFF k /\
            (!k' x.
                 x IN s DIFF k
                 ==> real_le
                     (vector_norm
                     (lift
                     (vector_norm (vector_sub (f k' x) (g x)) rpow p)))
                     (drop
                     (lift
                     (vector_norm ((real_of_num 2) % h x) rpow p)))) /\
            (!x.
                 x IN s DIFF k
                 ==> ((\k.
                           lift
                           (vector_norm (vector_sub (f k x) (g x)) rpow
                            p)) -->
                      vec 0)
                     sequentially) [110]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),9,8,7,6,5,4,42,41,62,77,78,84,85,94;
            drop (vec 0) = (real_of_num 0)
            ==> real_le (real_of_num 0) p [111]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),9,8,7,6,5,4,42,41,62,77;
            drop (vec 0) = (real_of_num 0)
            ==> real_le (real_of_num 0) (real_inv p) [112]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_INV_EQ]),9,8,7,6,5,4,42,41,62,77,111;
            (\x. x rpow real_inv p) real_continuous
            atreal (drop (vec 0)) [113]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_AT_RPOW),9,8,7,6,5,4,42,41,62,77,112;
            lift o (\x. x rpow real_inv p) o drop continuous
            at (lift (drop (vec 0))) [114]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_CONTINUOUS_CONTINUOUS_ATREAL]),9,8,7,6,5,4,42,41,62,77,113;
            lift o (\x. x rpow real_inv p) o drop continuous at (vec 0) [115]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM LIFT_DROP]),9,8,7,6,5,4,42,41,62,77,114;
            !k'.
                (\x.
                     (\x.
                          vector_sub
                          ((\x.
                                lift
                                (drop
                                 (integral (s DIFF k)
                                 (\x'.
                                      lift
                                      (vector_norm
                                       (vector_sub (f x x') (g x')) rpow
                                       p))) rpow
                                 real_inv p))
                          x)
                          ((\x.
                                lift
                                (drop
                                 (integral s
                                 (\x'.
                                      lift
                                      (vector_norm
                                       (vector_sub (f x x') (g x')) rpow
                                       p))) rpow
                                 real_inv p))
                          x))
                     x =
                     vec 0)
                k' [116]
            proof
              let k be num;
              (integral:(real^M->bool)->(real^M->real^1)->real^1)
              ((s:real^M->bool) DIFF (k:real^M->bool))
              (\(x:real^M).
                   (lift:real->real^1)
                   ((vector_norm:real^N->real)
                    ((vector_sub:real^N->real^N->real^N)
                     ((f:num->real^M->real^N) (k:num) (x:real^M))
                    ((g:real^M->real^N) (x:real^M))) rpow
                    (p:real))) =
              (integral:(real^M->bool)->(real^M->real^1)->real^1)
              (s:real^M->bool)
              (\(x:real^M).
                   (lift:real->real^1)
                   ((vector_norm:real^N->real)
                    ((vector_sub:real^N->real^N->real^N)
                     ((f:num->real^M->real^N) (k:num) (x:real^M))
                    ((g:real^M->real^N) (x:real^M))) rpow
                    (p:real))) [117]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRAL_SPIKE_SET),9,8,7,6,5,4,42,41,62,77,57;
              (drop:real^1->real)
              ((integral:(real^M->bool)->(real^M->real^1)->real^1)
               ((s:real^M->bool) DIFF (k:real^M->bool))
              (\(x:real^M).
                   (lift:real->real^1)
                   ((vector_norm:real^N->real)
                    ((vector_sub:real^N->real^N->real^N)
                     ((f:num->real^M->real^N) (k:num) (x:real^M))
                    ((g:real^M->real^N) (x:real^M))) rpow
                    (p:real)))) =
              (drop:real^1->real)
              ((integral:(real^M->bool)->(real^M->real^1)->real^1)
               (s:real^M->bool)
              (\(x:real^M).
                   (lift:real->real^1)
                   ((vector_norm:real^N->real)
                    ((vector_sub:real^N->real^N->real^N)
                     ((f:num->real^M->real^N) (k:num) (x:real^M))
                    ((g:real^M->real^N) (x:real^M))) rpow
                    (p:real)))) [118]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),9,8,7,6,5,4,42,41,62,77,117;
              ((rpow):real->real->real)
              ((drop:real^1->real)
              ((integral:(real^M->bool)->(real^M->real^1)->real^1)
               ((s:real^M->bool) DIFF (k:real^M->bool))
              (\(x:real^M).
                   (lift:real->real^1)
                   ((vector_norm:real^N->real)
                    ((vector_sub:real^N->real^N->real^N)
                     ((f:num->real^M->real^N) (k:num) (x:real^M))
                    ((g:real^M->real^N) (x:real^M))) rpow
                    (p:real))))) =
              ((rpow):real->real->real)
              ((drop:real^1->real)
              ((integral:(real^M->bool)->(real^M->real^1)->real^1)
               (s:real^M->bool)
              (\(x:real^M).
                   (lift:real->real^1)
                   ((vector_norm:real^N->real)
                    ((vector_sub:real^N->real^N->real^N)
                     ((f:num->real^M->real^N) (k:num) (x:real^M))
                    ((g:real^M->real^N) (x:real^M))) rpow
                    (p:real))))) [119]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),9,8,7,6,5,4,42,41,62,77,118;
              (drop:real^1->real)
              ((integral:(real^M->bool)->(real^M->real^1)->real^1)
               ((s:real^M->bool) DIFF (k:real^M->bool))
              (\(x:real^M).
                   (lift:real->real^1)
                   ((vector_norm:real^N->real)
                    ((vector_sub:real^N->real^N->real^N)
                     ((f:num->real^M->real^N) (k:num) (x:real^M))
                    ((g:real^M->real^N) (x:real^M))) rpow
                    (p:real)))) rpow
              (real_inv:real->real) (p:real) =
              (drop:real^1->real)
              ((integral:(real^M->bool)->(real^M->real^1)->real^1)
               (s:real^M->bool)
              (\(x:real^M).
                   (lift:real->real^1)
                   ((vector_norm:real^N->real)
                    ((vector_sub:real^N->real^N->real^N)
                     ((f:num->real^M->real^N) (k:num) (x:real^M))
                    ((g:real^M->real^N) (x:real^M))) rpow
                    (p:real)))) rpow
              (real_inv:real->real) (p:real) [120]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),9,8,7,6,5,4,42,41,62,77,119;
              (lift:real->real^1)
              ((drop:real^1->real)
               ((integral:(real^M->bool)->(real^M->real^1)->real^1)
                ((s:real^M->bool) DIFF (k:real^M->bool))
               (\(x:real^M).
                    (lift:real->real^1)
                    ((vector_norm:real^N->real)
                     ((vector_sub:real^N->real^N->real^N)
                      ((f:num->real^M->real^N) (k:num) (x:real^M))
                     ((g:real^M->real^N) (x:real^M))) rpow
                     (p:real)))) rpow
               (real_inv:real->real) (p:real)) =
              (lift:real->real^1)
              ((drop:real^1->real)
               ((integral:(real^M->bool)->(real^M->real^1)->real^1)
                (s:real^M->bool)
               (\(x:real^M).
                    (lift:real->real^1)
                    ((vector_norm:real^N->real)
                     ((vector_sub:real^N->real^N->real^N)
                      ((f:num->real^M->real^N) (k:num) (x:real^M))
                     ((g:real^M->real^N) (x:real^M))) rpow
                     (p:real)))) rpow
               (real_inv:real->real) (p:real)) [121]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),9,8,7,6,5,4,42,41,62,77,120;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_SUB_EQ])),9,8,7,6,5,4,42,41,62,77,121;
            !x.
                (\x.
                     (\x.
                          vector_sub
                          ((\x.
                                lift
                                (drop
                                 (integral (s DIFF k)
                                 (\x'.
                                      lift
                                      (vector_norm
                                       (vector_sub (f x x') (g x')) rpow
                                       p))) rpow
                                 real_inv p))
                          x)
                          ((\x.
                                lift
                                (drop
                                 (integral s
                                 (\x'.
                                      lift
                                      (vector_norm
                                       (vector_sub (f x x') (g x')) rpow
                                       p))) rpow
                                 real_inv p))
                          x))
                     x =
                     vec 0)
                x [122]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num"))),9,8,7,6,5,4,42,41,62,77,116;
            eventually
            (\x.
                 (\x.
                      vector_sub
                      ((\x.
                            lift
                            (drop
                             (integral (s DIFF k)
                             (\x'.
                                  lift
                                  (vector_norm
                                   (vector_sub (f x x') (g x')) rpow
                                   p))) rpow
                             real_inv p))
                      x)
                      ((\x.
                            lift
                            (drop
                             (integral s
                             (\x'.
                                  lift
                                  (vector_norm
                                   (vector_sub (f x x') (g x')) rpow
                                   p))) rpow
                             real_inv p))
                      x))
                 x =
                 vec 0)
            sequentially [123]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALWAYS_EVENTUALLY)),9,8,7,6,5,4,42,41,62,77,122;
            ((\x.
                  vector_sub
                  ((\x.
                        lift
                        (drop
                         (integral (s DIFF k)
                         (\x'.
                              lift
                              (vector_norm (vector_sub (f x x') (g x')) rpow
                               p))) rpow
                         real_inv p))
                  x)
                  ((\x.
                        lift
                        (drop
                         (integral s
                         (\x'.
                              lift
                              (vector_norm (vector_sub (f x x') (g x')) rpow
                               p))) rpow
                         real_inv p))
                  x)) -->
             vec 0)
            sequentially [124]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LIM_EVENTUALLY)),9,8,7,6,5,4,42,41,62,77,123;
            ((\x.
                  lift
                  (drop
                   (integral (s DIFF k)
                   (\x'.
                        lift
                        (vector_norm (vector_sub (f x x') (g x')) rpow
                         p))) rpow
                   real_inv p)) -->
             vec 0)
            sequentially
            ==> ((\x.
                      lift
                      (drop
                       (integral s
                       (\x'.
                            lift
                            (vector_norm (vector_sub (f x x') (g x')) rpow
                             p))) rpow
                       real_inv p)) -->
                 vec 0)
                sequentially [125]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] LIM_TRANSFORM)),9,8,7,6,5,4,42,41,62,77,124;
            (lift o (\x. x rpow real_inv p) o drop continuous
             at (vec 0)
             ==> ((\x.
                       lift
                       (drop
                        (integral (s DIFF k)
                        (\x'.
                             lift
                             (vector_norm (vector_sub (f x x') (g x')) rpow
                              p))) rpow
                        real_inv p)) -->
                  vec 0)
                 sequentially)
            ==> ((\x.
                      lift
                      (drop
                       (integral s
                       (\x'.
                            lift
                            (vector_norm (vector_sub (f x x') (g x')) rpow
                             p))) rpow
                       real_inv p)) -->
                 vec 0)
                sequentially [126]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),9,8,7,6,5,4,42,41,62,77,115,125;
            (lift o (\x. x rpow real_inv p) o drop continuous
             at (vec 0)
             ==> ((\x.
                       lift
                       (drop
                        (integral (s DIFF k)
                        (\x'.
                             lift
                             (vector_norm (vector_sub (f x x') (g x')) rpow
                              p))) rpow
                        real_inv p)) -->
                  lift
                  (if real_inv p = (real_of_num 0)
                   then (real_of_num 1)
                   else (real_of_num 0)))
                 sequentially)
            ==> ((\x.
                      lift
                      (drop
                       (integral s
                       (\x'.
                            lift
                            (vector_norm (vector_sub (f x x') (g x')) rpow
                             p))) rpow
                       real_inv p)) -->
                 vec 0)
                sequentially [127]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_INV_EQ_0; REAL_LT_IMP_NZ; LIFT_NUM]),9,8,7,6,5,4,42,41,62,77,126;
            (lift o (\x. x rpow real_inv p) o drop continuous
             at (vec 0)
             ==> ((\x.
                       (lift o (\x. x rpow real_inv p) o drop)
                       ((\k'.
                             integral (s DIFF k)
                             (\x.
                                  lift
                                  (vector_norm
                                   (vector_sub (f k' x) (g x)) rpow
                                   p)))
                       x)) -->
                  (lift o (\x. x rpow real_inv p) o drop) (vec 0))
                 sequentially)
            ==> ((\x.
                      lift
                      (drop
                       (integral s
                       (\x'.
                            lift
                            (vector_norm (vector_sub (f x x') (g x')) rpow
                             p))) rpow
                       real_inv p)) -->
                 vec 0)
                sequentially [128]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [o_THM; DROP_VEC; RPOW_ZERO; REAL_LT_IMP_NZ; LIFT_NUM])),9,8,7,6,5,4,42,41,62,77,127;
            ((\k'.
                  integral (s DIFF k)
                  (\x.
                       lift
                       (vector_norm (vector_sub (f k' x) (g x)) rpow p))) -->
             vec 0)
            sequentially
            ==> ((\x.
                      lift
                      (drop
                       (integral s
                       (\x'.
                            lift
                            (vector_norm (vector_sub (f x x') (g x')) rpow
                             p))) rpow
                       real_inv p)) -->
                 vec 0)
                sequentially [129]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (ISPEC (parse_term "lift o (\\x. x rpow inv p) o  drop")))
     (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] LIM_CONTINUOUS_FUNCTION)))),9,8,7,6,5,4,42,41,62,77,128;
            ((\k'.
                  integral (s DIFF k)
                  (\x.
                       lift
                       (vector_norm (vector_sub (f k' x) (g x)) rpow p))) -->
             integral (s DIFF k) (\x. vec 0))
            sequentially
            ==> ((\n. lnorm s p (\x. vector_sub (f n x) (g x))) --->
                 (real_of_num 0))
                sequentially [130]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTEGRAL_0; TENDSTO_REAL; lnorm; o_DEF; LIFT_DROP; LIFT_NUM]),9,8,7,6,5,4,42,41,62,77,129;
            (\x. (vec 0 :real^1)) integrable_on s DIFF k /\
            ((\k'.
                  integral (s DIFF k)
                  (\x.
                       lift
                       (vector_norm (vector_sub (f k' x) (g x)) rpow p))) -->
             integral (s DIFF k) (\x. (vec 0 :real^1)))
            sequentially
            ==> ((\n. lnorm s p (\x. vector_sub (f n x) (g x))) --->
                 (real_of_num 0))
                sequentially [131]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),9,8,7,6,5,4,42,41,62,77,130;
            ((!k'.
                  (\x.
                       lift
                       (vector_norm (vector_sub (f k' x) (g x)) rpow p)) integrable_on
                  s DIFF k) /\
             (\x. lift (vector_norm ((real_of_num 2) % h x) rpow p)) integrable_on
             s DIFF k /\
             (!k' x.
                  x IN s DIFF k
                  ==> real_le
                      (vector_norm
                      (lift
                      (vector_norm (vector_sub (f k' x) (g x)) rpow p)))
                      (drop
                      (lift
                      (vector_norm ((real_of_num 2) % h x) rpow p)))) /\
             (!x.
                  x IN s DIFF k
                  ==> ((\k.
                            lift
                            (vector_norm (vector_sub (f k x) (g x)) rpow
                             p)) -->
                       (vec 0 :real^1))
                      sequentially)
             ==> (\x. (vec 0 :real^1)) integrable_on s DIFF k /\
                 ((\k'.
                       integral (s DIFF k)
                       (\x.
                            lift
                            (vector_norm (vector_sub (f k' x) (g x)) rpow
                             p))) -->
                  integral (s DIFF k) (\x. (vec 0 :real^1)))
                 sequentially)
            ==> ((\n. lnorm s p (\x. vector_sub (f n x) (g x))) --->
                 (real_of_num 0))
                sequentially [132]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),9,8,7,6,5,4,42,41,62,77,110,131;
            ((!k'.
                  (\n x.
                       lift
                       (vector_norm (vector_sub (f n x) (g x)) rpow p))
                  k' integrable_on
                  s DIFF k) /\
             (\x. lift (vector_norm ((real_of_num 2) % h x) rpow p)) integrable_on
             s DIFF k /\
             (!k' x.
                  x IN s DIFF k
                  ==> real_le
                      (vector_norm
                      ((\n x.
                            lift
                            (vector_norm (vector_sub (f n x) (g x)) rpow
                             p))
                       k'
                      x))
                      (drop
                      ((\x.
                            lift
                            (vector_norm ((real_of_num 2) % h x) rpow
                             p))
                      x))) /\
             (!x.
                  x IN s DIFF k
                  ==> ((\k.
                            (\n x.
                                 lift
                                 (vector_norm
                                  (vector_sub (f n x) (g x)) rpow
                                  p))
                            k
                            x) -->
                       (\x. (vec 0 :real^1)) x)
                      sequentially)
             ==> (\x. (vec 0 :real^1)) integrable_on s DIFF k /\
                 ((\k'.
                       integral (s DIFF k)
                       ((\n x.
                             lift
                             (vector_norm (vector_sub (f n x) (g x)) rpow
                              p))
                       k')) -->
                  integral (s DIFF k) (\x. (vec 0 :real^1)))
                 sequentially)
            ==> ((\n. lnorm s p (\x. vector_sub (f n x) (g x))) --->
                 (real_of_num 0))
                sequentially [133]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),9,8,7,6,5,4,42,41,62,77,132;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term
        "\\n x. lift(norm((f:num->real^M->real^N) n x - g x) rpow p)";
     parse_term "(\\x. vec 0):real^M->real^1";
     parse_term "\\x. lift(norm(&2 % (h:real^M->real^N) x) rpow p)";
     parse_term "s DIFF k:real^M->bool"] DOMINATED_CONVERGENCE)),9,8,7,6,5,4,42,41,62,77,133;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x. x IN s DIFF k\n        ==> norm((g:real^M->real^N) x) <= norm((h:real^M->real^N) x)")
  ASSUME_TAC),9,8,7,6,5,4,42,41,62,63,76;
        g IN lspace s p /\
        (g IN lspace s p
         ==> ((\n. lnorm s p (\x. vector_sub (f n x) (g x))) --->
              (real_of_num 0))
             sequentially) [134]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,4,42,41,60,61;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),9,8,7,6,5,4,42,41,134;
      (\x. lift (vector_norm (g x) rpow p)) integrable_on s DIFF k /\
      ((\k'.
            integral (s DIFF k)
            (\x. lift (vector_norm (f k' x) rpow p))) -->
       integral (s DIFF k) (\x. lift (vector_norm (g x) rpow p)))
      sequentially
      ==> g IN lspace s p /\
          ((\n. lnorm s p (\x. vector_sub (f n x) (g x))) --->
           (real_of_num 0))
          sequentially [135]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,8,7,6,5,4,40;
      ((!k'.
            (\x. lift (vector_norm (f k' x) rpow p)) integrable_on
            s DIFF k) /\
       (\x. lift (vector_norm (h x) rpow p)) integrable_on s DIFF k /\
       (!k' x.
            x IN s DIFF k
            ==> real_le
                (vector_norm (lift (vector_norm (f k' x) rpow p)))
                (drop (lift (vector_norm (h x) rpow p)))) /\
       (!x.
            x IN s DIFF k
            ==> ((\k. lift (vector_norm (f k x) rpow p)) -->
                 lift (vector_norm (g x) rpow p))
                sequentially)
       ==> (\x. lift (vector_norm (g x) rpow p)) integrable_on s DIFF k /\
           ((\k'.
                 integral (s DIFF k)
                 (\x. lift (vector_norm (f k' x) rpow p))) -->
            integral (s DIFF k) (\x. lift (vector_norm (g x) rpow p)))
           sequentially)
      ==> g IN lspace s p /\
          ((\n. lnorm s p (\x. vector_sub (f n x) (g x))) --->
           (real_of_num 0))
          sequentially [136]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),9,8,7,6,5,4,39,135;
      ((!k'.
            (\n x. lift (vector_norm (f n x) rpow p)) k' integrable_on
            s DIFF k) /\
       (\x. lift (vector_norm (h x) rpow p)) integrable_on s DIFF k /\
       (!k' x.
            x IN s DIFF k
            ==> real_le
                (vector_norm
                ((\n x. lift (vector_norm (f n x) rpow p)) k' x))
                (drop ((\x. lift (vector_norm (h x) rpow p)) x))) /\
       (!x.
            x IN s DIFF k
            ==> ((\k. (\n x. lift (vector_norm (f n x) rpow p)) k x) -->
                 (\x. lift (vector_norm (g x) rpow p)) x)
                sequentially)
       ==> (\x. lift (vector_norm (g x) rpow p)) integrable_on s DIFF k /\
           ((\k'.
                 integral (s DIFF k)
                 ((\n x. lift (vector_norm (f n x) rpow p)) k')) -->
            integral (s DIFF k) (\x. lift (vector_norm (g x) rpow p)))
           sequentially)
      ==> g IN lspace s p /\
          ((\n. lnorm s p (\x. vector_sub (f n x) (g x))) --->
           (real_of_num 0))
          sequentially [137]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),9,8,7,6,5,4,136;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\n x. lift(norm((f:num->real^M->real^N) n x) rpow p)";
     parse_term "\\x. lift(norm((g:real^M->real^N) x) rpow p)";
     parse_term "\\x. lift(norm((h:real^M->real^N) x) rpow p)";
     parse_term "s DIFF k:real^M->bool"] DOMINATED_CONVERGENCE)),9,8,7,6,5,4,137;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Approximation of functions in L_p by bounded ones and continuous ones,    *)
(* and (for bounded domain sets) by purely polynomial ones.                  *)
(* ------------------------------------------------------------------------- *)

let LSPACE_APPROXIMATE_BOUNDED = Miz3_inline.prove
 (`!f:real^M->real^N s p e.
        &0 < p /\ measurable s /\ f IN lspace s p /\ &0 < e
        ==> ?g. g IN lspace s p /\
                bounded (IMAGE g s) /\
                lnorm s p (\x. f x - g x) < e`,
  ("@binding:Multivariate/lpspaces.ml:1486:4:LSPACE_APPROXIMATE_BOUNDED:0", {miz|!(f:real^M->real^N) s p e. (&0 < p /\ measurable s /\ f IN lspace s p /\ &0 < e
==> (exists g.
         g IN lspace s p /\
         bounded (IMAGE g s) /\
         lnorm s p (\x. f x - g x) < e))
proof
  let f be real^M->real^N;
  let s be real^M->bool;
  let p e be real;
  assume &0 < p /\ measurable s /\ f IN lspace s p /\ &0 < e [hyp];
  forall n x.
      x IN s
      ==> (norm :real^N->real) (lambda i. max (-- &n) (min (&n) (f x$i))) <=
          (norm :real^N->real) (f x) [branch]
  proof
    let n be num;
    let x be real^M;
    assume x IN s [hyp2];
    forall i.
        1 <= i /\ i <= dimindex (:N)
        ==> abs (((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N)$i) <=
            abs (f x$i) [sufficient4] by (SIMP_TAC [LAMBDA_BETA] THEN REAL_ARITH_TAC), hyp, hyp2;
  qed by MATCH_MP_TAC NORM_LE_COMPONENTWISE, sufficient4;
  forall x.
      x IN s DIFF {}
      ==> ((\n. lambda i. max (-- &n) (min (&n) (f x$i))) --> f x)
          sequentially [branch2]
  proof
    let x be real^M;
    x IN s
    ==> ((\n. lambda i. max (-- &n) (min (&n) (f x$i))) --> f x)
        sequentially [sufficient5]
    proof
      assume x IN s [hyp3];
      now [sufficient10]
        let N be num;
        thus sup (IMAGE (\i. abs (f x$i)) (1..dimindex (:N))) <= &N
        ==> (forall n'.
                 N <= n' ==> (lambda i. max (-- &n') (min (&n') (f x$i))) = f x)
        proof
          (forall x'. 1 <= x' /\ x' <= dimindex (:N) ==> abs (f x$x') <= &N)
          ==> (forall n'.
                   N <= n'
                   ==> (forall i.
                            1 <= i /\ i <= dimindex (:N)
                            ==> max (-- &n') (min (&n') (f x$i)) = f x$i)) [sufficient12]
          proof
            assume forall x'. 1 <= x' /\ x' <= dimindex (:N) ==> abs (f x$x') <= &N [hyp4];
            now [sufficient13]
              let n be num;
              thus N <= n
              ==> (forall i.
                       1 <= i /\ i <= dimindex (:N)
                       ==> max (-- &n) (min (&n) (f x$i)) = f x$i)
              proof
                assume N <= n [hyp5];
                let i be num;
                assume 1 <= i /\ i <= dimindex (:N) [hyp6];
                abs (f x$i) <= &n [sufficient14] by ASM_MESON_TAC [REAL_OF_NUM_LE; REAL_LE_TRANS], hyp, hyp3, hyp4, hyp5, hyp6;
              qed by MATCH_MP_TAC
                (REAL_ARITH `abs(x) <= n ==> max (--n) (min n x) = x`), sufficient14;
            end;
          qed by X_GEN_TAC `n:num`, hyp, hyp3, hyp4, sufficient13;
          (forall x'.
               x' IN IMAGE (\i. abs (f x$i)) (1..dimindex (:N)) ==> x' <= &N)
          ==> (forall n'.
                   N <= n' ==> (lambda i. max (-- &n') (min (&n') (f x$i))) = f x) [sufficient11] by SIMP_TAC [FORALL_IN_IMAGE; IN_NUMSEG; CART_EQ; LAMBDA_BETA], hyp, hyp3, sufficient12;
        qed by SIMP_TAC
          [REAL_SUP_LE_FINITE;
          FINITE_NUMSEG;
          NUMSEG_EMPTY;
          NOT_LT;
          DIMINDEX_GE_1;
          FINITE_IMAGE;
          IMAGE_EQ_EMPTY], hyp, hyp3, sufficient11;
      end;
      forall n.
          sup (IMAGE (\i. abs (f x$i)) (1..dimindex (:N))) <= &n
          ==> (forall n'.
                   n <= n'
                   ==> (lambda i. max (-- &n') (min (&n') (f x$i))) = f x) [sufficient9] by X_GEN_TAC `N:num`, hyp, hyp3, sufficient10;
      (exists n. sup (IMAGE (\i. abs (f x$i)) (1..dimindex (:N))) <= &n)
      ==> (exists N.
               forall n.
                   N <= n
                   ==> (lambda i. max (-- &n) (min (&n) (f x$i))) = f x) [sufficient8] by MATCH_MP_TAC MONO_EXISTS, sufficient9;
      exists N.
          forall n.
              N <= n ==> (lambda i. max (-- &n) (min (&n) (f x$i))) = f x [sufficient7] by MP_TAC
        (ISPEC
           `sup(IMAGE (\i. abs((f:real^M->real^N) x$i)) (1..dimindex(:N)))`
           REAL_ARCH_SIMPLE), hyp, hyp3, sufficient8;
      eventually
      (\x'. (\n. lambda i. max (-- &n) (min (&n) (f x$i))) x' = f x)
      sequentially [sufficient6] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient7;
    qed by MATCH_MP_TAC LIM_EVENTUALLY, sufficient6;
  qed by REWRITE_TAC [DIFF_EMPTY], sufficient5;
  forall n.
      (\x. lambda i. max (-- &n) (min (&n) (f x$i))) IN
      (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p [branch3]
  proof
    let n be num;
    (\x.
         lambda i.
             max (--(vec n :real^N)$i)
             (((lambda i. min (f x$i) ((vec n :real^N)$i)) :real^N)$i)) =
    (\x. ((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N)) [sufficient25] by (SIMP_TAC
      [FUN_EQ_THM; CART_EQ; LAMBDA_BETA; VEC_COMPONENT; VECTOR_NEG_COMPONENT] THEN REAL_ARITH_TAC), hyp;
    (\x.
         lambda i.
             max (--(vec n :real^N)$i)
             (((lambda i. min (f x$i) ((vec n :real^N)$i)) :real^N)$i)) IN
    (lspace s p :(real^M->real^N)->bool)
    ==> (\x. lambda i. max (-- &n) (min (&n) (f x$i))) IN
        (lspace s p :(real^M->real^N)->bool) [sufficient24] by MATCH_MP_TAC (MESON [] `x = y ==> x IN s ==> y IN s`), sufficient25;
    (&0 < p
     ==> (\x.
              lambda i.
                  max ((\x. --(vec n :real^N)) x$i)
                  ((\x.
                        ((lambda i. min (f x$i) ((vec n :real^N)$i)) :real^N))
                   x$
                   i)) IN
         (lspace s p :(real^M->real^N)->bool))
    ==> (\x. lambda i. max (-- &n) (min (&n) (f x$i))) IN
        (lspace s p :(real^M->real^N)->bool) [sufficient23] by ASM_REWRITE_TAC [], hyp, sufficient24;
    (\x. --(vec :num->real^N) n) IN
    (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p /\
    (\x. lambda i. min (f x$i) ((vec :num->real^N) n$i)) IN
    (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p
    ==> (\x. lambda i. max (-- &n) (min (&n) (f x$i))) IN
        (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p [sufficient22] by DISCH_THEN
      ((o) MP_TAC
         (MATCH_MP
            (REWRITE_RULE
               [TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`]
               LSPACE_MAX))), hyp, sufficient23;
    (measurable s
     ==> (\x. --(vec :num->real^N) n) IN
         (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p)
    ==> (\x. lambda i. min (f x$i) ((vec :num->real^N) n$i)) IN
        (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p
    ==> (\x. lambda i. max (-- &n) (min (&n) (f x$i))) IN
        (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p [sufficient21] by ASM_REWRITE_TAC [IMP_IMP], hyp, sufficient22;
    (\x. lambda i. min (f x$i) ((vec :num->real^N) n$i)) IN
    (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p
    ==> (\x. lambda i. max (-- &n) (min (&n) (f x$i))) IN
        (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p [sufficient20] by MP_TAC
      (ISPECL
         [`s:real^M->bool`;
         `p:real`;
         `--vec n:real^N`] LSPACE_CONST), hyp, sufficient21;
    (&0 < p
     ==> (\x. lambda i. min (f x$i) ((\x. (vec :num->real^N) n) x$i)) IN
         (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p)
    ==> (\x. lambda i. max (-- &n) (min (&n) (f x$i))) IN
        (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p [sufficient19] by ASM_REWRITE_TAC [], hyp, sufficient20;
    f IN (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p /\
    (\x. vec n) IN
    (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p
    ==> (\x. lambda i. max (-- &n) (min (&n) (f x$i))) IN
        (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p [sufficient18] by DISCH_THEN
      ((o) MP_TAC
         (MATCH_MP
            (REWRITE_RULE
               [TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`]
               LSPACE_MIN))), hyp, sufficient19;
    f IN (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p
    ==> (\x. vec n) IN
        (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p
    ==> (\x. lambda i. max (-- &n) (min (&n) (f x$i))) IN
        (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p [sufficient17] by REWRITE_TAC [IMP_IMP], sufficient18;
    (\x. vec n) IN
    (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p
    ==> (\x. lambda i. max (-- &n) (min (&n) (f x$i))) IN
        (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p [sufficient16] by MATCH_MP_TAC, sufficient17, hyp;
    (measurable s
     ==> (\x. vec n) IN
         (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p)
    ==> (\x. lambda i. max (-- &n) (min (&n) (f x$i))) IN
        (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p [sufficient15] by ASM_REWRITE_TAC [], hyp, sufficient16;
  qed by MP_TAC
    (ISPECL
       [`s:real^M->bool`;
       `p:real`;
       `vec n:real^N`] LSPACE_CONST), hyp, sufficient15;
  (forall n.
       (\x. lambda i. max (-- &n) (min (&n) (f x$i))) IN
       (lspace s p :(real^M->real^N)->bool)) /\
  ((\n. lnorm s p (\x. (lambda i. max (-- &n) (min (&n) (f x$i))) - f x)) --->
   &0)
  sequentially
  ==> (exists g.
           g IN (lspace s p :(real^M->real^N)->bool) /\
           bounded (IMAGE g s) /\
           lnorm s p (\x. f x - g x) < e) [branch4]
  proof
    now [sufficient26]
      assume forall n.
          (\x. lambda i. max (-- &n) (min (&n) (f x$i))) IN
          (lspace :(real^M->bool)->real->(real^M->real^N)->bool) s p [hyp7];
      thus ((\n. lnorm s p (\x. (lambda i. max (-- &n) (min (&n) (f x$i))) - f x)) --->
       &0)
      sequentially
      ==> (exists g.
               g IN lspace s p /\
               bounded (IMAGE g s) /\
               lnorm s p (\x. f x - g x) < e)
      proof
        now [sufficient30]
          let n be num;
          thus (n <= n
           ==> abs
               (lnorm s p (\x. (lambda i. max (-- &n) (min (&n) (f x$i))) - f x) -
                &0) <
               e)
          ==> (exists g.
                   g IN lspace s p /\
                   bounded (IMAGE g s) /\
                   lnorm s p (\x. f x - g x) < e)
          proof
            abs (lnorm s p (\x. (lambda i. max (-- &n) (min (&n) (f x$i))) - f x)) <
            e
            ==> (exists g.
                     g IN lspace s p /\
                     bounded (IMAGE g s) /\
                     lnorm s p (\x. f x - g x) < e) [sufficient31]
            proof
              assume abs (lnorm s p (\x. (lambda i. max (-- &n) (min (&n) (f x$i))) - f x)) <
              e [hyp8];
              take \x. ((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N);
              (bounded :(real^N->bool)->bool)
              (IMAGE (\x. lambda i. max (-- &n) (min (&n) (f x$i))) s) /\
              lnorm s p (\x. f x - (lambda i. max (-- &n) (min (&n) (f x$i)))) < e [sufficient32]
              proof
                thus (bounded :(real^N->bool)->bool)
                (IMAGE (\x. lambda i. max (-- &n) (min (&n) (f x$i))) s)
                proof
                  exists a.
                      forall x.
                          x IN s
                          ==> (norm :real^N->real)
                              (lambda i. max (-- &n) (min (&n) (f x$i))) <=
                              a [sufficient34]
                  proof
                    take &(dimindex (:N)) * &n;
                    let x be real^M;
                    assume x IN s [hyp9];
                    FINITE (1..dimindex (:N)) /\
                    (forall x'.
                         x' IN 1..dimindex (:N)
                         ==> (\i.
                                  abs
                                  (((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N)$i))
                             x' <=
                             &n) [sufficient38] by (SIMP_TAC [FINITE_NUMSEG; IN_NUMSEG; LAMBDA_BETA] THEN REAL_ARITH_TAC), hyp, hyp7, hyp8, hyp9;
                    sum (1..dimindex (:N))
                    (\i. abs (((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N)$i)) <=
                    &(CARD (1..dimindex (:N))) * &n [sufficient37] by MATCH_MP_TAC SUM_BOUND, sufficient38;
                    sum (1..dimindex (:N))
                    (\i. abs (((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N)$i)) <=
                    &(dimindex (:N)) * &n [sufficient36] by GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) RAND_CONV)
                      [GSYM CARD_NUMSEG_1], hyp, hyp7, hyp8, hyp9, sufficient37;
                    norm ((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N) <=
                    sum (1..dimindex (:N))
                    (\i. abs (((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N)$i))
                    ==> norm ((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N) <=
                        &(dimindex (:N)) * &n [sufficient35] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] REAL_LE_TRANS), sufficient36;
                  qed by W ((o) ((o) ((o) MP_TAC (PART_MATCH lhand NORM_LE_L1)) lhand) snd), hyp, hyp7, hyp8, hyp9, sufficient35;
                qed by REWRITE_TAC [bounded; FORALL_IN_IMAGE], sufficient34;
                thus lnorm s p (\x. f x - (lambda i. max (-- &n) (min (&n) (f x$i)))) < e
                proof
                  abs (lnorm s p (\x. f x - (lambda i. max (-- &n) (min (&n) (f x$i))))) <
                  e [sufficient33] by (ONCE_REWRITE_TAC [GSYM LNORM_NEG] THEN ASM_REWRITE_TAC [VECTOR_NEG_SUB]), hyp, hyp7, hyp8;
                qed by MATCH_MP_TAC (REAL_ARITH `abs(x) < e ==> x < e`), sufficient33;
              end;
            qed by ASM_REWRITE_TAC [], hyp, hyp7, hyp8, sufficient32;
          qed by REWRITE_TAC [LE_REFL; REAL_SUB_RZERO], sufficient31;
        end;
        (exists N.
             forall n.
                 N <= n
                 ==> abs
                     (lnorm s p
                      (\x. (lambda i. max (-- &n) (min (&n) (f x$i))) - f x) -
                      &0) <
                     e)
        ==> (exists g.
                 g IN lspace s p /\
                 bounded (IMAGE g s) /\
                 lnorm s p (\x. f x - g x) < e) [sufficient29] by DISCH_THEN
          (X_CHOOSE_THEN `n:num`
             ((o) MP_TAC (SPEC `n:num`))), hyp, hyp7, sufficient30;
        (&0 < e
         ==> (exists N.
                  forall n.
                      N <= n
                      ==> abs
                          (lnorm s p
                           (\x.
                                (lambda i. max (-- &n) (min (&n) (f x$i))) -
                                f x) -
                           &0) <
                          e))
        ==> (exists g.
                 g IN lspace s p /\
                 bounded (IMAGE g s) /\
                 lnorm s p (\x. f x - g x) < e) [sufficient28] by ASM_REWRITE_TAC [], hyp, hyp7, sufficient29;
        (forall e.
             &0 < e
             ==> (exists N.
                      forall n.
                          N <= n
                          ==> abs
                              (lnorm s p
                               (\x.
                                    (lambda i. max (-- &n) (min (&n) (f x$i))) -
                                    f x) -
                               &0) <
                              e))
        ==> (exists g.
                 g IN lspace s p /\
                 bounded (IMAGE g s) /\
                 lnorm s p (\x. f x - g x) < e) [sufficient27] by DISCH_THEN ((o) MP_TAC (SPEC `e:real`)), hyp, hyp7, sufficient28;
      qed by REWRITE_TAC [REALLIM_SEQUENTIALLY], sufficient27;
    end;
  qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, sufficient26;
  (forall n x.
       x IN s
       ==> norm ((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N) <=
           norm (f x)) /\
  (forall x.
       x IN s DIFF {}
       ==> ((\n. ((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N)) -->
            f x)
           sequentially) /\
  (forall n.
       (\x. ((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N)) IN
       lspace s p) /\
  ((forall n.
        (\x. ((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N)) IN
        lspace s p) /\
   ((\n.
         lnorm s p
         (\x. ((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N) - f x)) --->
    &0)
   sequentially
   ==> (exists g.
            g IN lspace s p /\
            bounded (IMAGE g s) /\
            lnorm s p (\x. f x - g x) < e)) [sufficient3] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3, branch4;
  ((forall n.
        (\x. ((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N)) IN
        lspace s p) /\
   (forall n x.
        x IN s
        ==> norm ((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N) <=
            norm (f x)) /\
   (forall x.
        x IN s DIFF {}
        ==> ((\n. ((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N)) -->
             f x)
            sequentially)
   ==> ((\n.
             lnorm s p
             (\x.
                  ((lambda i. max (-- &n) (min (&n) (f x$i))) :real^N) -
                  f x)) --->
        &0)
       sequentially)
  ==> (exists g.
           g IN lspace s p /\
           bounded (IMAGE g s) /\
           lnorm s p (\x. f x - g x) < e) [sufficient2] by MATCH_MP_TAC
    (TAUT
       `b /\ c /\ a /\ (a /\ d ==> e)
      ==> (a /\ b /\ c ==> d) ==> e`), sufficient3;
  (&0 < p /\
   (forall n.
        (\n x. lambda i. max (-- &n) (min (&n) (f x$i))) n IN
        (lspace s p :(real^M->real^N)->bool)) /\
   f IN (lspace s p :(real^M->real^N)->bool) /\
   (forall n x.
        x IN s
        ==> (norm :real^N->real)
            ((\n x. lambda i. max (-- &n) (min (&n) (f x$i))) n x) <=
            (norm :real^N->real) (f x)) /\
   negligible ({} :real^M->bool) /\
   (forall x.
        x IN s DIFF ({} :real^M->bool)
        ==> ((\n. (\n x. lambda i. max (-- &n) (min (&n) (f x$i))) n x) -->
             f x)
            sequentially)
   ==> f IN (lspace s p :(real^M->real^N)->bool) /\
       ((\n.
             lnorm s p
             (\x.
                  (\n x. lambda i. max (-- &n) (min (&n) (f x$i))) n x -
                  f x)) --->
        &0)
       sequentially)
  ==> (exists g.
           g IN (lspace s p :(real^M->real^N)->bool) /\
           bounded (IMAGE g s) /\
           lnorm s p (\x. f x - g x) < e) [sufficient] by ASM_REWRITE_TAC [NEGLIGIBLE_EMPTY], hyp, sufficient2;
qed by MP_TAC
  (ISPECL
     [`(\n x. (lambda i. max (--(&n)) (min (&n) ((f:real^M->real^N)(x)$i))))
     :num->real^M->real^N`;
     `f:real^M->real^N`;
     `f:real^M->real^N`;
     `s:real^M->bool`;
     `p:real`;
     `{}:real^M->bool`] LSPACE_DOMINATED_CONVERGENCE), hyp, sufficient;
|miz}));;

let LSPACE_APPROXIMATE_CONTINUOUS =  Miz3_inline.prove
 (`!f:real^M->real^N s p e.
        &1 <= p /\ measurable s /\ f IN lspace s p /\ &0 < e
        ==> ?g. g continuous_on (:real^M) /\
                g IN lspace s p /\
                lnorm s p (\x. f x - g x) < e`,
  ("@binding:Multivariate/lpspaces.ml:1561:4:LSPACE_APPROXIMATE_CONTINUOUS:0", {miz|!(f:real^M->real^N) s p e. (&1 <= p /\ measurable s /\ f IN lspace s p /\ &0 < e
==> (exists g.
         g continuous_on (:real^M) /\
         g IN lspace s p /\
         lnorm s p (\x. f x - g x) < e))
proof
  let f be real^M->real^N;
  let s be real^M->bool;
  let p e be real;
  assume &1 <= p /\ measurable s /\ f IN lspace s p /\ &0 < e [hyp];
  &1 <= p [part] by MESON_TAC, hyp;
  measurable s [part2] by MESON_TAC, hyp;
  f IN lspace s p [part3] by MESON_TAC, hyp;
  &0 < e [part4] by MESON_TAC, hyp;
  &0 < p [fact] by (FIRST_ASSUM
    ((o) ASSUME_TAC (MATCH_MP (REAL_ARITH `&1 <= p ==> &0 < p`))) THEN FIRST_ASSUM ACCEPT_TAC), part, part2, part3, part4;
  now [sufficient3]
    let h be real^M->real^N;
    assume h IN lspace s p [hyp2];
    assume bounded (IMAGE h s) [hyp3];
    assume lnorm s p (\x. f x - h x) < e / &2 [hyp4];
    thus exists g.
        g continuous_on (:real^M) /\
        g IN lspace s p /\
        lnorm s p (\x. f x - g x) < e
    proof
      now [sufficient6]
        let B be real;
        assume &0 < B [hyp5];
        assume forall x. x IN s ==> norm (h x) <= B [hyp6];
        thus exists g.
            g continuous_on (:real^M) /\
            g IN lspace s p /\
            lnorm s p (\x. f x - g x) < e
        proof
          exists k g.
              negligible k /\
              (forall n. g n continuous_on (:real^M)) /\
              (forall n x. x IN s ==> norm (g n x) <= norm (B % (vec 1 :real^N))) /\
              (forall x. x IN s DIFF k ==> ((\n. g n x) --> h x) sequentially) [first]
          proof
            h measurable_on s [first2]
            proof
              now [sufficient7]
                assume f measurable_on s /\ (\x. lift (norm (f x) rpow p)) integrable_on s [hyp7];
                assume h measurable_on s /\ (\x. lift (norm (h x) rpow p)) integrable_on s [hyp8];
                thus h measurable_on s by ASM_REWRITE_TAC [], part, part2, hyp7, part4, fact, hyp8, hyp4, hyp5, hyp6;
              end;
            qed by RULE_ASSUM_TAC (REWRITE_RULE [lspace; IN_ELIM_THM]), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, sufficient7;
            h measurable_on s
            ==> (exists k g.
                     negligible k /\
                     (forall n. g n continuous_on (:real^M)) /\
                     (forall n x.
                          x IN s ==> norm (g n x) <= norm (B % (vec 1 :real^N))) /\
                     (forall x.
                          x IN s DIFF k ==> ((\n. g n x) --> h x) sequentially)) [second]
            proof
              forall k.
                  (exists g.
                       negligible k /\
                       (forall n. g n continuous_on (:real^M)) /\
                       (forall x.
                            ~(x IN k)
                            ==> ((\n. g n x) --> (if x IN s then h x else vec 0))
                                sequentially))
                  ==> (exists g.
                           negligible k /\
                           (forall n. g n continuous_on (:real^M)) /\
                           (forall n x.
                                x IN s ==> norm (g n x) <= norm (B % (vec 1 :real^N))) /\
                           (forall x.
                                x IN s DIFF k ==> ((\n. g n x) --> h x) sequentially)) [sufficient9]
              proof
                let k be real^M->bool;
                now [sufficient10]
                  let g be num->real^M->real^N;
                  assume negligible k [hyp9];
                  assume forall n. g n continuous_on (:real^M) [hyp10];
                  assume forall x.
                      ~(x IN k)
                      ==> ((\n. g n x) --> (if x IN s then h x else vec 0)) sequentially [hyp11];
                  thus exists g.
                      negligible k /\
                      (forall n. g n continuous_on (:real^M)) /\
                      (forall n x. x IN s ==> norm (g n x) <= norm (B % (vec 1 :real^N))) /\
                      (forall x. x IN s DIFF k ==> ((\n. g n x) --> h x) sequentially)
                  proof
                    take \n x. ((lambda i. max (--B) (min B (g n x$i))) :real^N);
                    forall n.
                        (\x. ((lambda i. max (--B) (min B (g n x$i))) :real^N)) continuous_on
                        (:real^M) [branch]
                    proof
                      let n be num;
                      g n continuous_on (:real^M) [fact2] by SPEC `n:num`, hyp10;
                      ((continuous_on) :(real^M->real^N)->(real^M->bool)->bool)
                      (\x.
                           lambda i.
                               max ((\x. ((lambda i. --B) :real^N)) x$i)
                               ((\x.
                                     ((lambda i. min (((lambda i. B) :real^N)$i) (g n x$i)) :real^N))
                                x$
                                i)) =
                      ((continuous_on) :(real^M->real^N)->(real^M->bool)->bool)
                      (\x. lambda i. max (--B) (min B (g n x$i))) [sufficient20] by (AP_TERM_TAC THEN SIMP_TAC [FUN_EQ_THM; CART_EQ; LAMBDA_BETA]), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp9, hyp11;
                      (\x.
                           ((lambda i.
                                 max ((\x. ((lambda i. --B) :real^N)) x$i)
                                 ((\x.
                                       ((lambda i. min (((lambda i. B) :real^N)$i) (g n x$i)) :real^N))
                                  x$
                                  i)) :real^N)) continuous_on
                      (:real^M) <=>
                      (\x. ((lambda i. max (--B) (min B (g n x$i))) :real^N)) continuous_on
                      (:real^M) [sufficient19] by AP_THM_TAC, part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp9, hyp11, sufficient20;
                      (\x.
                           ((lambda i.
                                 max ((\x. ((lambda i. --B) :real^N)) x$i)
                                 ((\x.
                                       ((lambda i. min (((lambda i. B) :real^N)$i) (g n x$i)) :real^N))
                                  x$
                                  i)) :real^N)) continuous_on
                      (:real^M)
                      ==> (\x. ((lambda i. max (--B) (min B (g n x$i))) :real^N)) continuous_on
                          (:real^M) [sufficient18] by MATCH_MP_TAC EQ_IMP, sufficient19;
                      (\x. ((lambda i. --B) :real^N)) continuous_on (:real^M) /\
                      (\x. ((lambda i. min (((lambda i. B) :real^N)$i) (g n x$i)) :real^N)) continuous_on
                      (:real^M)
                      ==> (\x. ((lambda i. max (--B) (min B (g n x$i))) :real^N)) continuous_on
                          (:real^M) [sufficient17] by DISCH_THEN ((o) MP_TAC (MATCH_MP CONTINUOUS_ON_MAX)), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp9, hyp11, sufficient18;
                      (\x. ((lambda i. --B) :real^N)) continuous_on (:real^M)
                      ==> (\x.
                               ((lambda i. min ((\x. ((lambda i. B) :real^N)) x$i) (g n x$i)) :real^N)) continuous_on
                          (:real^M)
                      ==> (\x. ((lambda i. max (--B) (min B (g n x$i))) :real^N)) continuous_on
                          (:real^M) [sufficient16] by REWRITE_TAC [IMP_IMP], sufficient17;
                      (\x.
                           ((lambda i. min ((\x. ((lambda i. B) :real^N)) x$i) (g n x$i)) :real^N)) continuous_on
                      (:real^M)
                      ==> (\x. ((lambda i. max (--B) (min B (g n x$i))) :real^N)) continuous_on
                          (:real^M) [sufficient15] by MP_TAC
                        (ISPECL [`(:real^M)`; `(lambda i. --B):real^N`]
                           CONTINUOUS_ON_CONST), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp9, hyp11, sufficient16;
                      (\x. ((lambda i. B) :real^N)) continuous_on (:real^M) /\
                      g n continuous_on (:real^M)
                      ==> (\x. ((lambda i. max (--B) (min B (g n x$i))) :real^N)) continuous_on
                          (:real^M) [sufficient14] by DISCH_THEN ((o) MP_TAC (MATCH_MP CONTINUOUS_ON_MIN)), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp9, hyp11, sufficient15;
                      (\x. ((lambda i. B) :real^N)) continuous_on (:real^M)
                      ==> g n continuous_on (:real^M)
                      ==> (\x. ((lambda i. max (--B) (min B (g n x$i))) :real^N)) continuous_on
                          (:real^M) [sufficient13] by REWRITE_TAC [IMP_IMP], sufficient14;
                      g n continuous_on (:real^M)
                      ==> (\x. ((lambda i. max (--B) (min B (g n x$i))) :real^N)) continuous_on
                          (:real^M) [sufficient12] by MP_TAC
                        (ISPECL [`(:real^M)`; `(lambda i. B):real^N`]
                           CONTINUOUS_ON_CONST), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp9, hyp11, sufficient13;
                    qed by MATCH_MP_TAC, sufficient12, fact2;
                    forall n x.
                        x IN s
                        ==> (norm :real^N->real) (lambda i. max (--B) (min B (g n x$i))) <=
                            (norm :real^N->real) (B % vec 1) [branch2]
                    proof
                      let n be num;
                      let x be real^M;
                      assume x IN s [hyp12];
                      forall i.
                          1 <= i /\ i <= dimindex (:N)
                          ==> abs (((lambda i. max (--B) (min B (g n x$i))) :real^N)$i) <=
                              abs ((B % (vec 1 :real^N))$i) [sufficient21] by (SIMP_TAC [LAMBDA_BETA; VEC_COMPONENT; VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp9, hyp10, hyp11, hyp12;
                    qed by MATCH_MP_TAC NORM_LE_COMPONENTWISE, sufficient21;
                    forall x.
                        x IN s DIFF k
                        ==> ((\n. lambda i. max (--B) (min B (g n x$i))) --> h x)
                            sequentially [branch3]
                    proof
                      let x be real^M;
                      x IN s /\ ~(x IN k)
                      ==> ((\n. lambda i. max (--B) (min B (g n x$i))) --> h x) sequentially [sufficient22]
                      proof
                        assume x IN s /\ ~(x IN k) [hyp13];
                        x IN s [part5] by MESON_TAC, hyp13;
                        ~(x IN k) [part6] by MESON_TAC, hyp13;
                        ~(x IN k)
                        ==> ((\n. g n x) --> (if x IN s then h x else vec 0)) sequentially [fact3] by SPEC `x:real^M`, hyp11;
                        now [sufficient27]
                          let ee be real;
                          thus (&0 < ee ==> (exists N. forall n. N <= n ==> dist (g n x,h x) < ee))
                          ==> &0 < ee
                          ==> (exists N.
                                   forall n.
                                       N <= n
                                       ==> dist ((lambda i. max (--B) (min B (g n x$i))),h x) <
                                           ee)
                          proof
                            forall N.
                                (forall n. N <= n ==> dist (g n x,h x) < ee)
                                ==> (forall n.
                                         N <= n
                                         ==> dist ((lambda i. max (--B) (min B (g n x$i))),h x) <
                                             ee) [sufficient30]
                            proof
                              let N be num;
                              forall n.
                                  (N <= n ==> dist (g n x,h x) < ee)
                                  ==> N <= n
                                  ==> dist ((lambda i. max (--B) (min B (g n x$i))),h x) < ee [sufficient31]
                              proof
                                let n be num;
                                now [sufficient37]
                                  let k be num;
                                  thus 1 <= k /\ k <= dimindex (:N)
                                  ==> abs (max (--B) (min B (g n x$k)) - h x$k) <= abs (g n x$k - h x$k)
                                  proof
                                    assume 1 <= k /\ k <= dimindex (:N) [hyp14];
                                    1 <= k [part7] by MESON_TAC, hyp14;
                                    k <= dimindex (:N) [part8] by MESON_TAC, hyp14;
                                    x IN s ==> norm (h x) <= B [fact4] by SPEC `x:real^M`, hyp6;
                                    (1 <= k /\ k <= dimindex (:N) ==> abs (h x$k) <= B)
                                    ==> abs (max (--B) (min B (g n x$k)) - h x$k) <= abs (g n x$k - h x$k) [sufficient41] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp9, hyp10, part5, part6, part7, part8;
                                    (forall i. 1 <= i /\ i <= dimindex (:N) ==> abs (h x$i) <= B)
                                    ==> abs (max (--B) (min B (g n x$k)) - h x$k) <= abs (g n x$k - h x$k) [sufficient40] by DISCH_THEN ((o) MP_TAC (SPEC `k:num`)), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp9, hyp10, part5, part6, part7, part8, sufficient41;
                                    norm (h x) <= B
                                    ==> abs (max (--B) (min B (g n x$k)) - h x$k) <= abs (g n x$k - h x$k) [sufficient39] by DISCH_THEN ((o) MP_TAC (MATCH_MP NORM_BOUND_COMPONENT_LE)), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp9, hyp10, part5, part6, part7, part8, sufficient40;
                                    (x IN s ==> norm (h x) <= B)
                                    ==> abs (max (--B) (min B (g n x$k)) - h x$k) <= abs (g n x$k - h x$k) [sufficient38] by ASM_REWRITE_TAC [], part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp9, hyp10, part5, part6, part7, part8, sufficient39;
                                  qed by MATCH_MP_TAC, sufficient38, fact4;
                                end;
                                forall i.
                                    1 <= i /\ i <= dimindex (:N)
                                    ==> abs (max (--B) (min B (g n x$i)) - h x$i) <=
                                        abs (g n x$i - h x$i) [sufficient36] by X_GEN_TAC `k:num`, part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp9, hyp10, part5, part6, sufficient37;
                                forall i.
                                    1 <= i /\ i <= dimindex (:N)
                                    ==> abs (((lambda i. max (--B) (min B (g n x$i))) - h x)$i) <=
                                        abs ((g n x - h x)$i) [sufficient35] by SIMP_TAC [LAMBDA_BETA; VECTOR_SUB_COMPONENT], part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp9, hyp10, part5, part6, sufficient36;
                                norm ((lambda i. max (--B) (min B (g n x$i))) - h x) <=
                                norm (g n x - h x) [sufficient34] by MATCH_MP_TAC NORM_LE_COMPONENTWISE, sufficient35;
                                dist (g n x,h x) < ee
                                ==> dist ((lambda i. max (--B) (min B (g n x$i))),h x) < ee [sufficient33] by MATCH_MP_TAC
                                  (NORM_ARITH
                                     `norm(c - a:real^N) <= norm(b - a)
                                        ==> dist(b,a) < ee ==> dist(c,a) < ee`), sufficient34;
                                (N <= n ==> N <= n) /\
                                (dist (g n x,h x) < ee
                                 ==> dist ((lambda i. max (--B) (min B (g n x$i))),h x) < ee) [sufficient32] by REWRITE_TAC [], sufficient33;
                              qed by MATCH_MP_TAC MONO_IMP, sufficient32;
                            qed by MATCH_MP_TAC MONO_FORALL, sufficient31;
                            (exists N. forall n. N <= n ==> dist (g n x,h x) < ee)
                            ==> (exists N.
                                     forall n.
                                         N <= n
                                         ==> dist ((lambda i. max (--B) (min B (g n x$i))),h x) <
                                             ee) [sufficient29] by MATCH_MP_TAC MONO_EXISTS, sufficient30;
                            (&0 < ee ==> &0 < ee) /\
                            ((exists N. forall n. N <= n ==> dist (g n x,h x) < ee)
                             ==> (exists N.
                                      forall n.
                                          N <= n
                                          ==> dist ((lambda i. max (--B) (min B (g n x$i))),h x) <
                                              ee)) [sufficient28] by REWRITE_TAC [], sufficient29;
                          qed by MATCH_MP_TAC MONO_IMP, sufficient28;
                        end;
                        forall e.
                            (&0 < e ==> (exists N. forall n. N <= n ==> dist (g n x,h x) < e))
                            ==> &0 < e
                            ==> (exists N.
                                     forall n.
                                         N <= n
                                         ==> dist ((lambda i. max (--B) (min B (g n x$i))),h x) <
                                             e) [sufficient26] by X_GEN_TAC `ee:real`, part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp9, hyp10, part5, part6, sufficient27;
                        (forall e.
                             &0 < e ==> (exists N. forall n. N <= n ==> dist (g n x,h x) < e))
                        ==> (forall e.
                                 &0 < e
                                 ==> (exists N.
                                          forall n.
                                              N <= n
                                              ==> dist
                                                  ((lambda i. max (--B) (min B (g n x$i))),h x) <
                                                  e)) [sufficient25] by MATCH_MP_TAC MONO_FORALL, sufficient26;
                        ((\n. g n x) --> h x) sequentially
                        ==> ((\n. lambda i. max (--B) (min B (g n x$i))) --> h x) sequentially [sufficient24] by REWRITE_TAC [LIM_SEQUENTIALLY], sufficient25;
                        (~(x IN k)
                         ==> ((\n. g n x) --> (if x IN s then h x else vec 0)) sequentially)
                        ==> ((\n. lambda i. max (--B) (min B (g n x$i))) --> h x) sequentially [sufficient23] by ASM_REWRITE_TAC [], part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp9, hyp10, part5, part6, sufficient24;
                      qed by MATCH_MP_TAC, sufficient23, fact3;
                    qed by REWRITE_TAC [IN_DIFF], sufficient22;
                    (forall n.
                         (\x. ((lambda i. max (--B) (min B (g n x$i))) :real^N)) continuous_on
                         (:real^M)) /\
                    (forall n x.
                         x IN s
                         ==> norm ((lambda i. max (--B) (min B (g n x$i))) :real^N) <=
                             norm (B % (vec 1 :real^N))) /\
                    (forall x.
                         x IN s DIFF k
                         ==> ((\n. ((lambda i. max (--B) (min B (g n x$i))) :real^N)) -->
                              h x)
                             sequentially) [sufficient11] by REPEAT CONJ_TAC, part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp9, hyp10, hyp11, branch, branch2, branch3;
                  qed by ASM_REWRITE_TAC [], part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp9, hyp10, hyp11, sufficient11;
                end;
              qed by DISCH_THEN
                (X_CHOOSE_THEN `g:num->real^M->real^N` STRIP_ASSUME_TAC), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, sufficient10;
              (exists k g.
                   negligible k /\
                   (forall n. g n continuous_on (:real^M)) /\
                   (forall x.
                        ~(x IN k)
                        ==> ((\n. g n x) --> (if x IN s then h x else vec 0))
                            sequentially))
              ==> (exists k g.
                       negligible k /\
                       (forall n. g n continuous_on (:real^M)) /\
                       (forall n x.
                            x IN s ==> norm (g n x) <= norm (B % (vec 1 :real^N))) /\
                       (forall x.
                            x IN s DIFF k ==> ((\n. g n x) --> h x) sequentially)) [sufficient8] by MATCH_MP_TAC MONO_EXISTS, sufficient9;
            qed by REWRITE_TAC [measurable_on], sufficient8;
          qed by SUBGOAL_THEN `(h:real^M->real^N) measurable_on s` MP_TAC, part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, first2, second;
          now [second2]
            let g be num->real^M->real^N;
            let k be real^M->bool;
            assume negligible k [hyp15];
            assume forall n. g n continuous_on (:real^M) [hyp16];
            assume forall n x.
                x IN s
                ==> (norm :real^N->real) (g n x) <=
                    (norm :real^N->real) (B % vec 1) [hyp17];
            assume forall x. x IN s DIFF k ==> ((\n. g n x) --> h x) sequentially [hyp18];
            thus exists g.
                g continuous_on (:real^M) /\
                g IN lspace s p /\
                lnorm s p (\x. f x - g x) < e
            proof
              forall n. g n IN lspace s p [fact5]
              proof
                let n be num;
                exists (g' :real^M->real^N).
                    &0 < p /\
                    g n measurable_on s /\
                    (g' :real^M->real^N) IN lspace s p /\
                    (forall x.
                         x IN s ==> norm (g n x) <= norm ((g' :real^M->real^N) x)) [sufficient53]
                proof
                  take \(x :real^M). B % (vec 1 :real^N);
                  (\x. if x IN s then (vec :num->real^1) 1 else (vec :num->real^1) 0) integrable_on
                  (:real^M) [sufficient58] by ASM_REWRITE_TAC [GSYM MEASURABLE_INTEGRABLE], part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18;
                  (\x. if x IN s then (vec :num->real^1) 1 else (vec :num->real^1) 0) measurable_on
                  (:real^M) [sufficient57] by MATCH_MP_TAC INTEGRABLE_IMP_MEASURABLE, sufficient58;
                  (\x. g n x) measurable_on (:real^M) /\
                  (\x. if x IN s then (vec :num->real^1) 1 else (vec :num->real^1) 0) measurable_on
                  (:real^M) [sufficient56] by ASM_SIMP_TAC [CONTINUOUS_IMP_MEASURABLE_ON; ETA_AX], part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18, sufficient57;
                  (\x. if x IN s then g n x else vec 0) measurable_on (:real^M) [sufficient55] by MATCH_MP_TAC
                    (REWRITE_RULE [lebesgue_measurable; indicator] MEASURABLE_ON_RESTRICT), sufficient56;
                  g n measurable_on s [sufficient54] by ONCE_REWRITE_TAC [GSYM MEASURABLE_ON_UNIV], sufficient55;
                qed by ASM_SIMP_TAC [LSPACE_CONST], part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18, sufficient54;
              qed by MATCH_MP_TAC
                (INST_TYPE [((parse_type "N"), (parse_type "P"))] LSPACE_BOUNDED_MEASURABLE), sufficient53;
              now [sufficient47]
                let n be num;
                thus (n <= n ==> abs (lnorm s p (\x. g n x - h x)) < e / &2)
                ==> (exists g.
                         g continuous_on (:real^M) /\
                         g IN lspace s p /\
                         lnorm s p (\x. f x - g x) < e)
                proof
                  abs (lnorm s p (\x. g n x - h x)) < e / &2
                  ==> (exists g.
                           g continuous_on (:real^M) /\
                           g IN lspace s p /\
                           lnorm s p (\x. f x - g x) < e) [sufficient48]
                  proof
                    assume abs (lnorm s p (\x. g n x - h x)) < e / &2 [hyp19];
                    take g n;
                    (\x. f x - g n x) = (\x. f x - h x + --(g n x - h x)) [first3] by (SIMP_TAC [FUN_EQ_THM] THEN VECTOR_ARITH_TAC), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18, fact5, hyp19;
                    lnorm s p (\x. f x - h x + --(g n x - h x)) < e [second3]
                    proof
                      lnorm s p (\x. f x - h x) < e / &2 /\
                      lnorm s p (\x. --(g n x - h x)) < e / &2 [sufficient52] by ASM_SIMP_TAC [LNORM_NEG; REAL_ARITH `abs x < e ==> x < e`], part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18, fact5, hyp19;
                      lnorm s p (\x. f x - h x + --(g n x - h x)) <=
                      lnorm s p (\x. f x - h x) + lnorm s p (\x. --(g n x - h x))
                      ==> lnorm s p (\x. f x - h x + --(g n x - h x)) < e [sufficient51] by MATCH_MP_TAC
                        (REAL_ARITH
                           `y < e / &2 /\ z < e / &2 ==> x <= y + z ==> x < e`), sufficient52;
                      ((\x. f x - h x) IN lspace s p /\
                       (\x. --(g n x - h x)) IN lspace s p /\
                       &1 <= p
                       ==> lnorm s p (\x. f x - h x + --(g n x - h x)) <=
                           lnorm s p (\x. f x - h x) + lnorm s p (\x. --(g n x - h x)))
                      ==> lnorm s p (\x. f x - h x + --(g n x - h x)) < e [sufficient50] by ASM_SIMP_TAC [LSPACE_SUB; ETA_AX; REAL_LT_IMP_LE; LSPACE_NEG], part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18, fact5, hyp19, sufficient51;
                    qed by W
                      ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) LNORM_TRIANGLE)) lhand)
                         snd), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18, fact5, hyp19, sufficient50;
                    lnorm s p (\x. f x - g n x) < e [sufficient49] by SUBGOAL_THEN
                      `(\x. f x - (g:num->real^M->real^N) n x) =
                        (\x. (f x - h x) + --(g n x - h x))`
                      SUBST1_TAC, part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18, fact5, hyp19, first3, second3;
                  qed by ASM_REWRITE_TAC [], part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18, fact5, hyp19, sufficient49;
                qed by REWRITE_TAC [LE_REFL], sufficient48;
              end;
              (exists N.
                   forall n. N <= n ==> abs (lnorm s p (\x. g n x - h x)) < e / &2)
              ==> (exists g.
                       g continuous_on (:real^M) /\
                       g IN lspace s p /\
                       lnorm s p (\x. f x - g x) < e) [sufficient46] by DISCH_THEN
                (X_CHOOSE_THEN `n:num`
                   ((o) MP_TAC (SPEC `n:num`))), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18, fact5, sufficient47;
              (&0 < e / &2
               ==> (exists N.
                        forall n.
                            N <= n ==> abs (lnorm s p (\x. g n x - h x)) < e / &2))
              ==> (exists g.
                       g continuous_on (:real^M) /\
                       g IN lspace s p /\
                       lnorm s p (\x. f x - g x) < e) [sufficient45] by ASM_REWRITE_TAC [REAL_HALF], part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18, fact5, sufficient46;
              (forall e.
                   &0 < e
                   ==> (exists N.
                            forall n.
                                N <= n ==> abs (lnorm s p (\x. g n x - h x)) < e))
              ==> (exists g.
                       g continuous_on (:real^M) /\
                       g IN lspace s p /\
                       lnorm s p (\x. f x - g x) < e) [sufficient44] by DISCH_THEN ((o) MP_TAC (SPEC `e / &2`)), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18, fact5, sufficient45;
              ((\n. lnorm s p (\x. g n x - h x)) ---> &0) sequentially
              ==> (exists g.
                       g continuous_on (:real^M) /\
                       g IN lspace s p /\
                       lnorm s p (\x. f x - g x) < e) [sufficient43] by REWRITE_TAC [REALLIM_SEQUENTIALLY; REAL_SUB_RZERO], sufficient44;
              (&0 < p /\
               (forall n. g n IN lspace s p) /\
               (\x. B % (vec 1 :real^N)) IN lspace s p /\
               (forall n x.
                    x IN s ==> norm (g n x) <= norm ((\x. B % (vec 1 :real^N)) x)) /\
               negligible k /\
               (forall x. x IN s DIFF k ==> ((\n. g n x) --> h x) sequentially)
               ==> h IN lspace s p /\
                   ((\n. lnorm s p (\x. g n x - h x)) ---> &0) sequentially)
              ==> (exists g.
                       g continuous_on (:real^M) /\
                       g IN lspace s p /\
                       lnorm s p (\x. f x - g x) < e) [sufficient42] by ASM_SIMP_TAC [LSPACE_CONST], part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18, fact5, sufficient43;
            qed by MP_TAC
              (ISPECL
                 [`g:num->real^M->real^N`;
                 `h:real^M->real^N`;
                 `(\x. B % vec 1):real^M->real^N`;
                 `s:real^M->bool`;
                 `p:real`;
                 `k:real^M->bool`] LSPACE_DOMINATED_CONVERGENCE), part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, hyp15, hyp16, hyp17, hyp18, fact5, sufficient42;
          end;
        qed by SUBGOAL_THEN
          `?k g. negligible k /\
                  (!n. g n continuous_on (:real^M)) /\
                  (!n x. x IN s ==> norm(g n x:real^N) <= norm(B % vec 1:real^N)) /\
                  (!x. x IN (s DIFF k)  ==> ((\n. g n x) --> h x) sequentially)`
          STRIP_ASSUME_TAC, part, part2, part3, part4, fact, hyp2, hyp4, hyp5, hyp6, first, second2;
      end;
      (exists b. &0 < b /\ (forall x. x IN s ==> norm (h x) <= b))
      ==> (exists g.
               g continuous_on (:real^M) /\
               g IN lspace s p /\
               lnorm s p (\x. f x - g x) < e) [sufficient5] by DISCH_THEN (X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC), part, part2, part3, part4, fact, hyp2, hyp4, sufficient6;
      (exists b. &0 < b /\ (forall x. x IN IMAGE h s ==> norm x <= b))
      ==> (exists g.
               g continuous_on (:real^M) /\
               g IN lspace s p /\
               lnorm s p (\x. f x - g x) < e) [sufficient4] by REWRITE_TAC [FORALL_IN_IMAGE], sufficient5;
    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [BOUNDED_POS])), part, part2, part3, part4, fact, hyp2, hyp3, hyp4, sufficient4;
  end;
  (exists g.
       g IN lspace s p /\
       bounded (IMAGE g s) /\
       lnorm s p (\x. f x - g x) < e / &2)
  ==> (exists g.
           g continuous_on (:real^M) /\
           g IN lspace s p /\
           lnorm s p (\x. f x - g x) < e) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `h:real^M->real^N` STRIP_ASSUME_TAC), part, part2, part3, part4, fact, sufficient3;
  (&0 < p /\ measurable s /\ f IN lspace s p /\ &0 < e / &2
   ==> (exists g.
            g IN lspace s p /\
            bounded (IMAGE g s) /\
            lnorm s p (\x. f x - g x) < e / &2))
  ==> (exists g.
           g continuous_on (:real^M) /\
           g IN lspace s p /\
           lnorm s p (\x. f x - g x) < e) [sufficient] by ASM_REWRITE_TAC [REAL_HALF], part, part2, part3, part4, fact, sufficient2;
qed by MP_TAC
  (ISPECL
     [`f:real^M->real^N`;
     `s:real^M->bool`;
     `p:real`;
     `e / &2`] LSPACE_APPROXIMATE_BOUNDED), part, part2, part3, part4, fact, sufficient;
|miz}));;

let LSPACE_APPROXIMATE_VECTOR_POLYNOMIAL_FUNCTION = Miz3_inline.prove
 (`!f:real^M->real^N s p e.
        &1 <= p /\ bounded s /\ measurable s /\ f IN lspace s p /\ &0 < e
        ==> ?g. vector_polynomial_function g /\
                g IN lspace s p /\
                lnorm s p (\x. f x - g x) < e`,
  ("@binding:Multivariate/lpspaces.ml:1659:4:LSPACE_APPROXIMATE_VECTOR_POLYNOMIAL_FUNCTION:0", {miz|!(f:real^M->real^N) s p e. (&1 <= p /\ bounded s /\ measurable s /\ f IN lspace s p /\ &0 < e
==> (exists g.
         vector_polynomial_function g /\
         g IN lspace s p /\
         lnorm s p (\x. f x - g x) < e))
proof
  let f be real^M->real^N;
  let s be real^M->bool;
  let p e be real;
  assume &1 <= p /\ bounded s /\ measurable s /\ f IN lspace s p /\ &0 < e [hyp];
  &1 <= p [part] by MESON_TAC, hyp;
  bounded s [part2] by MESON_TAC, hyp;
  measurable s [part3] by MESON_TAC, hyp;
  f IN lspace s p [part4] by MESON_TAC, hyp;
  &0 < e [part5] by MESON_TAC, hyp;
  forall g.
      g continuous_on (:real^M) /\
      g IN lspace s p /\
      lnorm s p (\x. f x - g x) < e / &2
      ==> (exists g.
               vector_polynomial_function g /\
               g IN lspace s p /\
               lnorm s p (\x. f x - g x) < e) [sufficient2]
  proof
    let g be real^M->real^N;
    assume g continuous_on (:real^M) /\
    g IN lspace s p /\
    lnorm s p (\x. f x - g x) < e / &2 [hyp2];
    g continuous_on (:real^M) [part6] by MESON_TAC, hyp2;
    g IN lspace s p [part7] by MESON_TAC, hyp2;
    lnorm s p (\x. f x - g x) < e / &2 [part8] by MESON_TAC, hyp2;
    g continuous_on closure s /\ &0 < e / &2 / (measure s rpow inv p + &1) [first]
    proof
      thus g continuous_on closure s by ASM_MESON_TAC [CONTINUOUS_ON_SUBSET; SUBSET_UNIV], part, part2, part3, part4, part5, part6, part7, part8;
      thus &0 < e / &2 / (measure s rpow inv p + &1)
      proof
        &0 <= measure s rpow inv p [sufficient7] by ASM_SIMP_TAC [RPOW_POS_LE; MEASURE_POS_LE], part, part2, part3, part4, part5, part6, part7, part8;
        &0 < measure s rpow inv p + &1 [sufficient6] by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> &0 < x + &1`), sufficient7;
        &0 < e / &2 /\ &0 < measure s rpow inv p + &1 [sufficient5] by ASM_REWRITE_TAC [REAL_HALF], part, part2, part3, part4, part5, part6, part7, part8, sufficient6;
      qed by MATCH_MP_TAC REAL_LT_DIV, sufficient5;
    end;
    (exists g'.
         vector_polynomial_function g' /\
         (forall x.
              x IN closure s
              ==> norm (g x - g' x) < e / &2 / (measure s rpow inv p + &1)))
    ==> (exists g.
             vector_polynomial_function g /\
             g IN lspace s p /\
             lnorm s p (\x. f x - g x) < e) [second]
    proof
      now [sufficient9]
        let h be real^M->real^N;
        thus vector_polynomial_function h /\
        (forall x.
             x IN closure s
             ==> norm (g x - h x) < e / &2 / (measure s rpow inv p + &1))
        ==> vector_polynomial_function h /\
            h IN lspace s p /\
            lnorm s p (\x. f x - h x) < e
        proof
          assume vector_polynomial_function h /\
          (forall x.
               x IN closure s
               ==> norm (g x - h x) < e / &2 / (measure s rpow inv p + &1)) [hyp3];
          vector_polynomial_function h [part9] by MESON_TAC, hyp3;
          forall x.
              x IN closure s
              ==> norm (g x - h x) < e / &2 / (measure s rpow inv p + &1) [part10] by MESON_TAC, hyp3;
          h IN lspace s p /\ (h IN lspace s p ==> lnorm s p (\x. f x - h x) < e) [sufficient11]
          proof
            thus h IN lspace s p
            proof
              &0 < p /\ h measurable_on s /\ measurable s /\ bounded (IMAGE h s) [sufficient24]
              proof
                thus &0 < p by ASM_REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10;
                thus h measurable_on s /\ measurable s /\ bounded (IMAGE h s)
                proof
                  exists t. bounded t /\ IMAGE h s SUBSET t [sufficient27]
                  proof
                    take IMAGE h (closure s);
                    h continuous_on closure s /\ compact (closure s) [sufficient30] by ASM_SIMP_TAC [CONTINUOUS_ON_VECTOR_POLYNOMIAL_FUNCTION; COMPACT_CLOSURE], part, part2, part3, part4, part5, part6, part7, part8, part9, part10;
                    compact (IMAGE h (closure s)) [sufficient29] by MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE, sufficient30;
                    bounded (IMAGE h (closure s)) [sufficient28] by MATCH_MP_TAC COMPACT_IMP_BOUNDED, sufficient29;
                  qed by SIMP_TAC [IMAGE_SUBSET; CLOSURE_SUBSET], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient28;
                  bounded (IMAGE h s) [sufficient26] by MATCH_MP_TAC BOUNDED_SUBSET, sufficient27;
                  h measurable_on s /\ bounded (IMAGE h s) [sufficient25] by ASM_SIMP_TAC
                    [CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
                    MEASURABLE_IMP_LEBESGUE_MEASURABLE;
                    CONTINUOUS_ON_VECTOR_POLYNOMIAL_FUNCTION], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient26;
                qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient25;
              end;
            qed by MATCH_MP_TAC LSPACE_BOUNDED_MEASURABLE_SIMPLE, sufficient24;
            thus h IN lspace s p ==> lnorm s p (\x. f x - h x) < e
            proof
              assume h IN lspace s p [hyp4];
              lnorm s p (\x. f x - h x) <=
              lnorm s p (\x. f x - g x) + lnorm s p (\x. g x - h x) /\
              lnorm s p (\x. f x - g x) + lnorm s p (\x. g x - h x) < e [sufficient12]
              proof
                thus lnorm s p (\x. f x - h x) <=
                lnorm s p (\x. f x - g x) + lnorm s p (\x. g x - h x)
                proof
                  lnorm s p (\x. f x - g x + g x - h x) <=
                  lnorm s p (\x. f x - g x) + lnorm s p (\x. g x - h x)
                  ==> lnorm s p (\x. f x - h x) <=
                      lnorm s p (\x. f x - g x) + lnorm s p (\x. g x - h x) [sufficient23] by REWRITE_TAC [VECTOR_ARITH `(f - g) + (g - h):real^N = f - h`];
                  ((\x. f x - g x) IN lspace s p /\
                   (\x. g x - h x) IN lspace s p /\
                   &1 <= p
                   ==> lnorm s p (\x. (\x. f x - g x) x + (\x. g x - h x) x) <=
                       lnorm s p (\x. f x - g x) + lnorm s p (\x. g x - h x))
                  ==> lnorm s p (\x. f x - h x) <=
                      lnorm s p (\x. f x - g x) + lnorm s p (\x. g x - h x) [sufficient22] by ASM_SIMP_TAC [LSPACE_SUB; REAL_ARITH `&1 <= p ==> &0 <= p`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp4, sufficient23;
                qed by W
                  ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) rand rand) LNORM_TRIANGLE)) rand)
                     snd), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp4, sufficient22;
                thus lnorm s p (\x. f x - g x) + lnorm s p (\x. g x - h x) < e
                proof
                  lnorm s p (\x. g x - h x) <=
                  lnorm s p (\x. lift (e / &2 / (measure s rpow inv p + &1))) /\
                  lnorm s p (\x. lift (e / &2 / (measure s rpow inv p + &1))) <= e / &2 [sufficient14]
                  proof
                    thus lnorm s p (\x. g x - h x) <=
                    lnorm s p (\x. lift (e / &2 / (measure s rpow inv p + &1)))
                    proof
                      exists t.
                          &0 <= p /\
                          (\x. g x - h x) IN lspace s p /\
                          (\x. lift (e / &2 / (measure s rpow inv p + &1))) IN lspace s p /\
                          negligible t /\
                          (forall x.
                               x IN s DIFF t
                               ==> norm ((\x. g x - h x) x) <=
                                   norm ((\x. lift (e / &2 / (measure s rpow inv p + &1))) x)) [sufficient20]
                      proof
                        take ({} :real^M->bool);
                        &0 <= p /\
                        (\x. g x - h x) IN lspace s p /\
                        (\x. lift (e / &2 / (measure s rpow inv p + &1))) IN lspace s p /\
                        (forall x.
                             x IN s
                             ==> norm (g x - h x) <=
                                 norm (lift (e / &2 / (measure s rpow inv p + &1)))) [sufficient21]
                        proof
                          thus &0 <= p by ASM_REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, part7, part9, part10, hyp4;
                          thus (\x. g x - h x) IN lspace s p /\
                          (\x. lift (e / &2 / (measure s rpow inv p + &1))) IN lspace s p /\
                          (forall x.
                               x IN s
                               ==> norm (g x - h x) <=
                                   norm (lift (e / &2 / (measure s rpow inv p + &1)))) by ASM_SIMP_TAC
                            [LSPACE_SUB;
                            LSPACE_CONST;
                            REAL_ARITH `&1 <= p ==> &0 <= p`;
                            NORM_LIFT;
                            REAL_ARITH `x < y ==> x <= abs y`;
                            REWRITE_RULE [SUBSET] CLOSURE_SUBSET], part, part2, part3, part4, part5, part6, part7, part9, part10, hyp4;
                        end;
                      qed by REWRITE_TAC [NEGLIGIBLE_EMPTY; DIFF_EMPTY], sufficient21;
                    qed by MATCH_MP_TAC LNORM_MONO, sufficient20;
                    thus lnorm s p (\x. lift (e / &2 / (measure s rpow inv p + &1))) <= e / &2
                    proof
                      e * measure s rpow inv p <= e * (measure s rpow inv p + &1) [sufficient19] by (ASM_SIMP_TAC [REAL_LE_LMUL_EQ] THEN REAL_ARITH_TAC), part, part2, part3, part4, part5, part6, part7, part9, part10, hyp4;
                      measure s rpow inv p * e / &2 <= e / &2 * (measure s rpow inv p + &1) [sufficient18] by REWRITE_TAC
                        [REAL_ARITH `m * e / &2 <= e / &2 * n <=> e * m <= e * n`], sufficient19;
                      (measure s rpow inv p * e / &2) / abs (measure s rpow inv p + &1) <=
                      e / &2 [sufficient17] by ASM ((o) CONV_TAC (GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 4))
                        [MEASURE_POS_LE;
                        RPOW_POS_LE;
                        REAL_LE_LDIV_EQ;
                        REAL_ARITH `abs x = if &0 < x then x else --x`;
                        REAL_ARITH `&0 <= x ==> &0 < x + &1`], part, part2, part3, part4, part5, part6, part7, part9, part10, hyp4, sufficient18;
                      measure s rpow inv p * abs e / &2 / abs (measure s rpow inv p + &1) <=
                      e / &2 [sufficient16] by ASM_SIMP_TAC
                        [REAL_ARITH `&0 < e ==> x * abs e / &2 / y = (x * e / &2) / y`], part, part2, part3, part4, part5, part6, part7, part9, part10, hyp4, sufficient17;
                      measure s rpow inv p *
                      norm (lift (e / &2 / (measure s rpow inv p + &1))) <=
                      e / &2 [sufficient15] by REWRITE_TAC [NORM_LIFT; REAL_ABS_DIV; REAL_ABS_NUM], sufficient16;
                    qed by ASM_SIMP_TAC [LNORM_CONST; REAL_ARITH `&1 <= p ==> &0 < p`], part, part2, part3, part4, part5, part6, part7, part9, part10, hyp4, sufficient15;
                  end;
                  lnorm s p (\x. g x - h x) <= e / &2 [sufficient13] by TRANS_TAC REAL_LE_TRANS
                    `lnorm (s:real^M->bool) p
                            (\x. lift(e / &2 / (measure s rpow inv p + &1)))`, part, part2, part3, part4, part5, part6, part7, part9, part10, hyp4, sufficient14;
                qed by FIRST_X_ASSUM
                  ((o) MATCH_MP_TAC
                     (MATCH_MP
                        (REAL_ARITH `x < e / &2 ==> y <= e / &2 ==> x + y < e`))), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp4, sufficient13;
              end;
            qed by TRANS_TAC REAL_LET_TRANS
              `lnorm s p (\x. (f:real^M->real^N) x - g x) +
                lnorm s p (\x. g x - h x)`, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp4, sufficient12;
          end;
          h IN lspace s p /\ lnorm s p (\x. f x - h x) < e [sufficient10] by MATCH_MP_TAC (TAUT `p /\ (p ==> q) ==> p /\ q`), sufficient11;
        qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient10;
      end;
      forall g'.
          vector_polynomial_function g' /\
          (forall x.
               x IN closure s
               ==> norm (g x - g' x) < e / &2 / (measure s rpow inv p + &1))
          ==> vector_polynomial_function g' /\
              g' IN lspace s p /\
              lnorm s p (\x. f x - g' x) < e [sufficient8] by X_GEN_TAC `h:real^M->real^N`, part, part2, part3, part4, part5, part6, part7, part8, sufficient9;
    qed by MATCH_MP_TAC MONO_EXISTS, sufficient8;
    (g continuous_on closure s /\ &0 < e / &2 / (measure s rpow inv p + &1)
     ==> (exists g'.
              vector_polynomial_function g' /\
              (forall x.
                   x IN closure s
                   ==> norm (g x - g' x) <
                       e / &2 / (measure s rpow inv p + &1))))
    ==> (exists g.
             vector_polynomial_function g /\
             g IN lspace s p /\
             lnorm s p (\x. f x - g x) < e) [sufficient4] by ANTS_TAC, part, part2, part3, part4, part5, part6, part7, part8, first, second;
    (compact (closure s) /\
     g continuous_on closure s /\
     &0 < e / &2 / (measure s rpow inv p + &1)
     ==> (exists g'.
              vector_polynomial_function g' /\
              (forall x.
                   x IN closure s
                   ==> norm (g x - g' x) <
                       e / &2 / (measure s rpow inv p + &1))))
    ==> (exists g.
             vector_polynomial_function g /\
             g IN lspace s p /\
             lnorm s p (\x. f x - g x) < e) [sufficient3] by ASM_REWRITE_TAC [REAL_HALF; COMPACT_CLOSURE], part, part2, part3, part4, part5, part6, part7, part8, sufficient4;
  qed by MP_TAC
    (ISPECL
       [`g:real^M->real^N`;
       `closure s:real^M->bool`;
       `e / &2 / (measure(s:real^M->bool) rpow (inv p) + &1)`]
       STONE_WEIERSTRASS_VECTOR_POLYNOMIAL_FUNCTION), part, part2, part3, part4, part5, part6, part7, part8, sufficient3;
  (&1 <= p /\ measurable s /\ f IN lspace s p /\ &0 < e / &2
   ==> (exists g.
            g continuous_on (:real^M) /\
            g IN lspace s p /\
            lnorm s p (\x. f x - g x) < e / &2))
  ==> (exists g.
           vector_polynomial_function g /\
           g IN lspace s p /\
           lnorm s p (\x. f x - g x) < e) [sufficient] by ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM; REAL_HALF], part, part2, part3, part4, part5, sufficient2;
qed by MP_TAC
  (ISPECL
     [`f:real^M->real^N`;
     `s:real^M->bool`;
     `p:real`;
     `e / &2`] LSPACE_APPROXIMATE_CONTINUOUS), part, part2, part3, part4, part5, sufficient;
|miz}));;

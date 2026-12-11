(* ========================================================================= *)
(* Simple universal variant of Bob Solovay's procedure for vector spaces.    *)
(* ========================================================================= *)

needs "Multivariate/misc.ml";;
needs "Multivariate/vectors.ml";;

(* ------------------------------------------------------------------------- *)
(* Initial simplification so we just use dot products between vectors.       *)
(* ------------------------------------------------------------------------- *)

let VECTOR_SUB_ELIM_THM = Miz3_inline.prove
 (`(--x = --(&1) % x) /\
   (x - y = x + --(&1) % y)`,
  ("@binding:Examples/solovay.ml:12:4:VECTOR_SUB_ELIM_THM:0", {miz|parameter x y be real^?283918;
--x = -- &1 % x /\ x - y = x + -- &1 % y by VECTOR_ARITH_TAC;
|miz}));;

let NORM_ELIM_THM = Miz3_inline.prove
 (`!P t. P (norm t) = !x. &0 <= x /\ (x pow 2 = (t:real^N) dot t) ==> P x`,
  ("@binding:Examples/solovay.ml:17:4:NORM_ELIM_THM:0", {miz|!P (t:real^N). (P (norm t) <=> (forall x. &0 <= x /\ x pow 2 = t dot t ==> P x))
proof
  let P be real->bool;
qed by (REWRITE_TAC [vector_norm] THEN MESON_TAC
  [DOT_POS_LE;
  SQRT_POW2;
  SQRT_UNIQUE;
  REAL_POW_2;
  REAL_POW2_ABS;
  REAL_ABS_POS]);
|miz}));;

let NORM_ELIM_CONV =
  let dest_norm tm =
    let nm,v = dest_comb tm in
    if fst(dest_const nm) <> "vector_norm" then failwith "dest_norm"
    else v in
  let is_norm = can dest_norm in
  fun tm ->
    let t = find_term (fun t -> is_norm t && free_in t tm) tm in
    let v = dest_norm t in
    let w = genvar(type_of t) in
    let th1 = ISPECL [mk_abs(w,subst[w,t] tm); v] NORM_ELIM_THM in
    CONV_RULE(COMB2_CONV (RAND_CONV BETA_CONV)
                         (BINDER_CONV(RAND_CONV BETA_CONV))) th1;;

let NORM_ELIM_TAC =
  CONV_TAC NORM_ELIM_CONV THEN GEN_TAC;;

let SOLOVAY_TAC =
  REWRITE_TAC[orthogonal; GSYM DOT_EQ_0] THEN
  REWRITE_TAC[VECTOR_EQ] THEN
  REWRITE_TAC[VECTOR_SUB_ELIM_THM] THEN
  REWRITE_TAC[NORM_EQ; NORM_LE; NORM_LT; real_gt; real_ge] THEN
  REPEAT NORM_ELIM_TAC THEN
  REWRITE_TAC[DOT_LADD; DOT_RADD; DOT_LMUL; DOT_RMUL];;

(* ------------------------------------------------------------------------- *)
(* Iterative Gram-Schmidt type process.                                      *)
(* ------------------------------------------------------------------------- *)

let component = new_definition
  `component (b:real^N) x = (b dot x) / (b dot b)`;;

let COMPONENT_ORTHOGONAL = Miz3_inline.prove
 (`!b:real^N x. orthogonal b (x - (component b x) % b)`,
  ("@binding:Examples/solovay.ml:55:4:COMPONENT_ORTHOGONAL:0", {miz|!(b:real^N) x. (orthogonal b (x - component b x % b))
proof
  let b x be real^N;
  cases;
  suppose b = vec 0 [case_hyp];
  qed by ASM_REWRITE_TAC [orthogonal; DOT_LZERO], case_hyp;
  suppose ~(b = vec 0) [case_hyp2];
    b dot (x - (b dot x) / (b dot b) % b) = &0 [sufficient] by (REWRITE_TAC [DOT_RSUB; DOT_RMUL] THEN ASM_SIMP_TAC [REAL_SUB_REFL; REAL_DIV_RMUL; DOT_EQ_0]), case_hyp2;
  qed by ASM_SIMP_TAC [orthogonal; component], case_hyp2, sufficient;
end;
|miz}));;

let ORTHOGONAL_SUM_LEMMA = Miz3_inline.prove
 (`!cs vs.
       ALL (orthogonal x) vs /\ orthogonal x z /\ (LENGTH cs = LENGTH vs)
        ==> orthogonal x (ITLIST2 (\a v s. a % v + s) cs vs z)`,
  ("@binding:Examples/solovay.ml:63:4:ORTHOGONAL_SUM_LEMMA:0", {miz|parameter x z be real^?284069;
forall cs vs.
    ALL (orthogonal x) vs /\ orthogonal x z /\ LENGTH cs = LENGTH vs
    ==> orthogonal x (ITLIST2 (\a v s. a % v + s) cs vs z)
proof
  forall vs.
      ALL (orthogonal x) vs /\
      orthogonal x z /\
      LENGTH ([] :(real)list) = LENGTH vs
      ==> orthogonal x
          (ITLIST2 (\a v s. a % v + s) ([] :(real)list) vs z) [base]
  proof
    ALL (orthogonal x) ([] :(real^?284069)list) /\
    orthogonal x z /\
    LENGTH ([] :(real)list) = LENGTH ([] :(real^?284069)list)
    ==> orthogonal x
        (ITLIST2 (\a v s. a % v + s) ([] :(real)list)
         ([] :(real^?284069)list)
        z) [base2] by REWRITE_TAC [NOT_CONS_NIL; NOT_SUC; ITLIST2; LENGTH; ALL];
    now [step]
      let h be real^?284069;
      let t be (real^?284069)list;
      thus ALL (orthogonal x) (CONS h t) /\
      orthogonal x z /\
      LENGTH ([] :(real)list) = LENGTH (CONS h t)
      ==> orthogonal x
          (ITLIST2 (\a v s. a % v + s) ([] :(real)list) (CONS h t) z) by REWRITE_TAC [NOT_CONS_NIL; NOT_SUC; ITLIST2; LENGTH; ALL];
    end;
  qed by LIST_INDUCT_TAC, base2, step;
  now [step2]
    let h be real;
    let t be (real)list;
    assume forall vs.
        ALL (orthogonal x) vs /\ orthogonal x z /\ LENGTH t = LENGTH vs
        ==> orthogonal x (ITLIST2 (\a v s. a % v + s) t vs z) [hyp2];
    thus forall vs.
        ALL (orthogonal x) vs /\
        orthogonal x z /\
        LENGTH (CONS h t) = LENGTH vs
        ==> orthogonal x (ITLIST2 (\a v s. a % v + s) (CONS h t) vs z)
    proof
      ALL (orthogonal x) ([] :(real^?284069)list) /\
      orthogonal x z /\
      LENGTH (CONS h t) = LENGTH ([] :(real^?284069)list)
      ==> orthogonal x
          (ITLIST2 (\a v s. a % v + s) (CONS h t) ([] :(real^?284069)list) z) [base3] by REWRITE_TAC [NOT_CONS_NIL; NOT_SUC; ITLIST2; LENGTH; ALL];
      now [step3]
        let h' be real^?284069;
        let t' be (real^?284069)list;
        assume ALL (orthogonal x) t' /\
        orthogonal x z /\
        LENGTH (CONS h t) = LENGTH t'
        ==> orthogonal x (ITLIST2 (\a v s. a % v + s) (CONS h t) t' z) [hyp3];
        thus ALL (orthogonal x) (CONS h' t') /\
        orthogonal x z /\
        LENGTH (CONS h t) = LENGTH (CONS h' t')
        ==> orthogonal x
            (ITLIST2 (\a v s. a % v + s) (CONS h t) (CONS h' t') z) by (REWRITE_TAC [NOT_CONS_NIL; NOT_SUC; ITLIST2; LENGTH; ALL] THEN ASM_SIMP_TAC [ORTHOGONAL_CLAUSES; SUC_INJ]), hyp2, hyp3;
      end;
    qed by LIST_INDUCT_TAC, base3, step3;
  end;
qed by LIST_INDUCT_TAC, base, step2;
|miz}));;

let GRAM_SCHMIDT_LEMMA = Miz3_inline.prove
 (`!w:real^N vs. ?u as.
        ALL (orthogonal u) vs /\ (LENGTH as = LENGTH vs) /\
        (w = ITLIST2 (\a v s. a % v + s) as vs u)`,
  ("@binding:Examples/solovay.ml:71:4:GRAM_SCHMIDT_LEMMA:0", {miz|!(w:real^N) vs. (exists u as.
    ALL (orthogonal u) vs /\
    LENGTH as = LENGTH vs /\
    w = ITLIST2 (\a v s. a % v + s) as vs u)
proof
  (forall (w :real^N).
       exists u as.
           as = [] /\ (w :real^N) = ITLIST2 (\a v s. a % v + s) as [] u) /\
  (forall a0 a1.
       (forall (w :real^N).
            exists u as.
                ALL (orthogonal u) a1 /\
                LENGTH as = LENGTH a1 /\
                (w :real^N) = ITLIST2 (\a v s. a % v + s) as a1 u)
       ==> (forall (w :real^N).
                exists u as.
                    (orthogonal u a0 /\ ALL (orthogonal u) a1) /\
                    LENGTH as = SUC (LENGTH a1) /\
                    (w :real^N) =
                    ITLIST2 (\a v s. a % v + s) as (CONS a0 a1) u)) [sufficient3]
  proof
    thus forall (w :real^N).
        exists u as.
            as = [] /\ (w :real^N) = ITLIST2 (\a v s. a % v + s) as [] u
    proof
      let w be real^N;
      take w;
      take ([] :(real)list);
    qed by REWRITE_TAC [ITLIST2];
    thus forall a0 a1.
        (forall w.
             exists (u :real^N) as.
                 ALL (orthogonal (u :real^N)) a1 /\
                 LENGTH as = LENGTH a1 /\
                 w = ITLIST2 (\a v s. a % v + s) as a1 (u :real^N))
        ==> (forall w.
                 exists (u :real^N) as.
                     (orthogonal (u :real^N) a0 /\
                      ALL (orthogonal (u :real^N)) a1) /\
                     LENGTH as = SUC (LENGTH a1) /\
                     w =
                     ITLIST2 (\a v s. a % v + s) as (CONS a0 a1)
                     (u :real^N))
    proof
      now [sufficient4]
        let v be real^N;
        let vs be (real^N)list;
        thus (forall w.
             exists u as.
                 ALL (orthogonal u) vs /\
                 LENGTH as = LENGTH vs /\
                 w = ITLIST2 (\a v s. a % v + s) as vs u)
        ==> (forall w.
                 exists u as.
                     (orthogonal u v /\ ALL (orthogonal u) vs) /\
                     LENGTH as = SUC (LENGTH vs) /\
                     w = ITLIST2 (\a v s. a % v + s) as (CONS v vs) u)
        proof
          (forall w.
               exists u as.
                   ALL (orthogonal u) vs /\
                   LENGTH as = LENGTH vs /\
                   w = ITLIST2 (\a v s. a % v + s) as vs u)
          ==> (forall w.
                   exists u as.
                       (orthogonal u v /\ ALL (orthogonal u) vs) /\
                       (exists h t. as = CONS h t /\ LENGTH t = LENGTH vs) /\
                       w = ITLIST2 (\a v s. a % v + s) as (CONS v vs) u) [sufficient5]
          proof
            assume forall w.
                exists u as.
                    ALL (orthogonal u) vs /\
                    LENGTH as = LENGTH vs /\
                    w = ITLIST2 (\a v s. a % v + s) as vs u [hyp];
            let w be real^N;
            now [sufficient7]
              let cs be (real)list;
              let z be real^N;
              assume ALL (orthogonal z) vs [hyp2];
              assume LENGTH vs = LENGTH cs [hyp3];
              assume ITLIST2 (\a v s. a % v + s) cs vs z = v [hyp4];
              thus (exists u as.
                   ALL (orthogonal u) vs /\
                   LENGTH as = LENGTH vs /\
                   w = ITLIST2 (\a v s. a % v + s) as vs u)
              ==> (exists u as.
                       (orthogonal u v /\ ALL (orthogonal u) vs) /\
                       (exists h t. as = CONS h t /\ LENGTH t = LENGTH vs) /\
                       w = ITLIST2 (\a v s. a % v + s) as (CONS v vs) u)
              proof
                now [sufficient8]
                  let as be (real)list;
                  let u be real^N;
                  assume ALL (orthogonal u) vs [hyp5];
                  assume LENGTH vs = LENGTH as [hyp6];
                  assume ITLIST2 (\a v s. a % v + s) as vs u = w [hyp7];
                  thus exists u as.
                      (orthogonal u v /\ ALL (orthogonal u) vs) /\
                      (exists h t. as = CONS h t /\ LENGTH t = LENGTH vs) /\
                      w = ITLIST2 (\a v s. a % v + s) as (CONS v vs) u
                  proof
                    orthogonal z (u - component z u % z)
                    ==> (exists u as.
                             (orthogonal u v /\ ALL (orthogonal u) vs) /\
                             (exists h t. as = CONS h t /\ LENGTH t = LENGTH vs) /\
                             w = ITLIST2 (\a v s. a % v + s) as (CONS v vs) u) [sufficient9]
                    proof
                      set k = component z u [definition];
                      component z u = k [fold] by SYM, definition;
                      orthogonal z (u - k % z)
                      ==> (exists u as.
                               (orthogonal u v /\ ALL (orthogonal u) vs) /\
                               (exists h t. as = CONS h t /\ LENGTH t = LENGTH vs) /\
                               w = ITLIST2 (\a v s. a % v + s) as (CONS v vs) u) [result2]
                      proof
                        set x = u - k % z [definition2];
                        u - k % z = x [fold2] by SYM, definition2;
                        orthogonal z x
                        ==> (exists u as.
                                 (orthogonal u v /\ ALL (orthogonal u) vs) /\
                                 (exists h t. as = CONS h t /\ LENGTH t = LENGTH vs) /\
                                 w = ITLIST2 (\a v s. a % v + s) as (CONS v vs) u) [result]
                        proof
                          assume orthogonal z x [hyp8];
                          ALL (orthogonal x) vs [fact]
                          proof
                            forall x'. orthogonal u x' /\ orthogonal z x' ==> orthogonal x x' [sufficient26] by (EXPAND_TAC "x" THEN SIMP_TAC [ORTHOGONAL_CLAUSES]), hyp3, hyp4, hyp6, hyp7, fold, fold2, hyp8;
                            forall x'.
                                (\x. orthogonal u x /\ orthogonal z x) x' ==> orthogonal x x' [sufficient25] by REWRITE_TAC [], sufficient26;
                            ALL (\x. orthogonal u x /\ orthogonal z x) vs ==> ALL (orthogonal x) vs [sufficient24] by MATCH_MP_TAC MONO_ALL, sufficient25;
                            ALL (orthogonal u) vs
                            ==> ALL (orthogonal z) vs
                            ==> ALL (orthogonal x) vs [sufficient23] by REWRITE_TAC [IMP_IMP; AND_ALL], sufficient24;
                            ALL (orthogonal z) vs ==> ALL (orthogonal x) vs [sufficient22] by MATCH_MP_TAC, sufficient23, hyp5;
                          qed by MATCH_MP_TAC, sufficient22, hyp2;
                          orthogonal x v [branch]
                          proof
                            ALL (orthogonal x) vs /\ orthogonal x z /\ LENGTH cs = LENGTH vs [sufficient13] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [ORTHOGONAL_SYM]), hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, fold2, hyp8, fact;
                            orthogonal x (ITLIST2 (\a v s. a % v + s) cs vs z) [sufficient12] by MATCH_MP_TAC ORTHOGONAL_SUM_LEMMA, sufficient13;
                          qed by EXPAND_TAC "v", hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, fold2, hyp8, fact, sufficient12;
                          LENGTH (MAP2 (\a c. a - k * c) as cs) = LENGTH vs [branch2] by ASM_MESON_TAC [LENGTH_MAP2], hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, fold2, hyp8, fact;
                          w =
                          ITLIST2 (\a v s. a % v + s) (CONS k (MAP2 (\a c. a - k * c) as cs))
                          (CONS v vs)
                          x [branch3]
                          proof
                            forall cs vs.
                                LENGTH vs = LENGTH ([] :(real)list)
                                ==> LENGTH vs = LENGTH cs
                                ==> ITLIST2 (\a v s. a % v + s)
                                    (MAP2 (\a c. a - k * c) ([] :(real)list) cs)
                                    vs
                                    (u - k % z) =
                                    ITLIST2 (\a v s. a % v + s) ([] :(real)list) vs u -
                                    k % ITLIST2 (\a v s. a % v + s) cs vs z [base]
                            proof
                              forall vs.
                                  LENGTH vs = LENGTH ([] :(real)list)
                                  ==> LENGTH vs = LENGTH ([] :(real)list)
                                  ==> ITLIST2 (\a v s. a % v + s)
                                      (MAP2 (\a c. a - k * c) ([] :(real)list) ([] :(real)list))
                                      vs
                                      (u - k % z) =
                                      ITLIST2 (\a v s. a % v + s) ([] :(real)list) vs u -
                                      k % ITLIST2 (\a v s. a % v + s) ([] :(real)list) vs z [base2]
                              proof
                                LENGTH ([] :(real^N)list) = LENGTH ([] :(real)list)
                                ==> LENGTH ([] :(real^N)list) = LENGTH ([] :(real)list)
                                ==> ITLIST2 (\a v s. a % v + s)
                                    (MAP2 (\a c. a - k * c) ([] :(real)list) ([] :(real)list))
                                    ([] :(real^N)list)
                                    (u - k % z) =
                                    ITLIST2 (\a v s. a % v + s) ([] :(real)list) ([] :(real^N)list) u -
                                    k %
                                    ITLIST2 (\a v s. a % v + s) ([] :(real)list) ([] :(real^N)list) z [base3] by REWRITE_TAC [NOT_CONS_NIL; NOT_SUC; ITLIST2; LENGTH; ALL; SUC_INJ; MAP2];
                                now [step]
                                  let h be real^N;
                                  let t be (real^N)list;
                                  thus LENGTH (CONS h t) = LENGTH ([] :(real)list)
                                  ==> LENGTH (CONS h t) = LENGTH ([] :(real)list)
                                  ==> ITLIST2 (\a v s. a % v + s)
                                      (MAP2 (\a c. a - k * c) ([] :(real)list) ([] :(real)list))
                                      (CONS h t)
                                      (u - k % z) =
                                      ITLIST2 (\a v s. a % v + s) ([] :(real)list) (CONS h t) u -
                                      k % ITLIST2 (\a v s. a % v + s) ([] :(real)list) (CONS h t) z by REWRITE_TAC [NOT_CONS_NIL; NOT_SUC; ITLIST2; LENGTH; ALL; SUC_INJ; MAP2];
                                end;
                              qed by LIST_INDUCT_TAC, base3, step;
                              now [step2]
                                let h be real;
                                let t be (real)list;
                                thus forall vs.
                                    LENGTH vs = LENGTH ([] :(real)list)
                                    ==> LENGTH vs = LENGTH (CONS h t)
                                    ==> ITLIST2 (\a v s. a % v + s)
                                        (MAP2 (\a c. a - k * c) ([] :(real)list) (CONS h t))
                                        vs
                                        (u - k % z) =
                                        ITLIST2 (\a v s. a % v + s) ([] :(real)list) vs u -
                                        k % ITLIST2 (\a v s. a % v + s) (CONS h t) vs z
                                proof
                                  LENGTH ([] :(real^N)list) = LENGTH ([] :(real)list)
                                  ==> LENGTH ([] :(real^N)list) = LENGTH (CONS h t)
                                  ==> ITLIST2 (\a v s. a % v + s)
                                      (MAP2 (\a c. a - k * c) ([] :(real)list) (CONS h t))
                                      ([] :(real^N)list)
                                      (u - k % z) =
                                      ITLIST2 (\a v s. a % v + s) ([] :(real)list) ([] :(real^N)list) u -
                                      k % ITLIST2 (\a v s. a % v + s) (CONS h t) ([] :(real^N)list) z [base4] by REWRITE_TAC [NOT_CONS_NIL; NOT_SUC; ITLIST2; LENGTH; ALL; SUC_INJ; MAP2];
                                  now [step3]
                                    let h' be real^N;
                                    let t' be (real^N)list;
                                    thus LENGTH (CONS h' t') = LENGTH ([] :(real)list)
                                    ==> LENGTH (CONS h' t') = LENGTH (CONS h t)
                                    ==> ITLIST2 (\a v s. a % v + s)
                                        (MAP2 (\a c. a - k * c) ([] :(real)list) (CONS h t))
                                        (CONS h' t')
                                        (u - k % z) =
                                        ITLIST2 (\a v s. a % v + s) ([] :(real)list) (CONS h' t') u -
                                        k % ITLIST2 (\a v s. a % v + s) (CONS h t) (CONS h' t') z by REWRITE_TAC [NOT_CONS_NIL; NOT_SUC; ITLIST2; LENGTH; ALL; SUC_INJ; MAP2];
                                  end;
                                qed by LIST_INDUCT_TAC, base4, step3;
                              end;
                            qed by LIST_INDUCT_TAC, base2, step2;
                            now [step4]
                              let h be real;
                              let t be (real)list;
                              assume forall cs vs.
                                  LENGTH vs = LENGTH t
                                  ==> LENGTH vs = LENGTH cs
                                  ==> ITLIST2 (\a v s. a % v + s) (MAP2 (\a c. a - k * c) t cs) vs
                                      (u - k % z) =
                                      ITLIST2 (\a v s. a % v + s) t vs u -
                                      k % ITLIST2 (\a v s. a % v + s) cs vs z [hyp12];
                              thus forall cs vs.
                                  LENGTH vs = LENGTH (CONS h t)
                                  ==> LENGTH vs = LENGTH cs
                                  ==> ITLIST2 (\a v s. a % v + s)
                                      (MAP2 (\a c. a - k * c) (CONS h t) cs)
                                      vs
                                      (u - k % z) =
                                      ITLIST2 (\a v s. a % v + s) (CONS h t) vs u -
                                      k % ITLIST2 (\a v s. a % v + s) cs vs z
                              proof
                                forall vs.
                                    LENGTH vs = LENGTH (CONS h t)
                                    ==> LENGTH vs = LENGTH ([] :(real)list)
                                    ==> ITLIST2 (\a v s. a % v + s)
                                        (MAP2 (\a c. a - k * c) (CONS h t) ([] :(real)list))
                                        vs
                                        (u - k % z) =
                                        ITLIST2 (\a v s. a % v + s) (CONS h t) vs u -
                                        k % ITLIST2 (\a v s. a % v + s) ([] :(real)list) vs z [base5]
                                proof
                                  LENGTH ([] :(real^N)list) = LENGTH (CONS h t)
                                  ==> LENGTH ([] :(real^N)list) = LENGTH ([] :(real)list)
                                  ==> ITLIST2 (\a v s. a % v + s)
                                      (MAP2 (\a c. a - k * c) (CONS h t) ([] :(real)list))
                                      ([] :(real^N)list)
                                      (u - k % z) =
                                      ITLIST2 (\a v s. a % v + s) (CONS h t) ([] :(real^N)list) u -
                                      k %
                                      ITLIST2 (\a v s. a % v + s) ([] :(real)list) ([] :(real^N)list) z [base6] by REWRITE_TAC [NOT_CONS_NIL; NOT_SUC; ITLIST2; LENGTH; ALL; SUC_INJ; MAP2];
                                  now [step5]
                                    let h' be real^N;
                                    let t' be (real^N)list;
                                    thus LENGTH (CONS h' t') = LENGTH (CONS h t)
                                    ==> LENGTH (CONS h' t') = LENGTH ([] :(real)list)
                                    ==> ITLIST2 (\a v s. a % v + s)
                                        (MAP2 (\a c. a - k * c) (CONS h t) ([] :(real)list))
                                        (CONS h' t')
                                        (u - k % z) =
                                        ITLIST2 (\a v s. a % v + s) (CONS h t) (CONS h' t') u -
                                        k % ITLIST2 (\a v s. a % v + s) ([] :(real)list) (CONS h' t') z by REWRITE_TAC [NOT_CONS_NIL; NOT_SUC; ITLIST2; LENGTH; ALL; SUC_INJ; MAP2];
                                  end;
                                qed by LIST_INDUCT_TAC, base6, step5;
                                now [step6]
                                  let h' be real;
                                  let t' be (real)list;
                                  assume forall vs.
                                      LENGTH vs = LENGTH (CONS h t)
                                      ==> LENGTH vs = LENGTH t'
                                      ==> ITLIST2 (\a v s. a % v + s)
                                          (MAP2 (\a c. a - k * c) (CONS h t) t')
                                          vs
                                          (u - k % z) =
                                          ITLIST2 (\a v s. a % v + s) (CONS h t) vs u -
                                          k % ITLIST2 (\a v s. a % v + s) t' vs z [hyp14];
                                  thus forall vs.
                                      LENGTH vs = LENGTH (CONS h t)
                                      ==> LENGTH vs = LENGTH (CONS h' t')
                                      ==> ITLIST2 (\a v s. a % v + s)
                                          (MAP2 (\a c. a - k * c) (CONS h t) (CONS h' t'))
                                          vs
                                          (u - k % z) =
                                          ITLIST2 (\a v s. a % v + s) (CONS h t) vs u -
                                          k % ITLIST2 (\a v s. a % v + s) (CONS h' t') vs z
                                  proof
                                    LENGTH ([] :(real^N)list) = LENGTH (CONS h t)
                                    ==> LENGTH ([] :(real^N)list) = LENGTH (CONS h' t')
                                    ==> ITLIST2 (\a v s. a % v + s)
                                        (MAP2 (\a c. a - k * c) (CONS h t) (CONS h' t'))
                                        ([] :(real^N)list)
                                        (u - k % z) =
                                        ITLIST2 (\a v s. a % v + s) (CONS h t) ([] :(real^N)list) u -
                                        k % ITLIST2 (\a v s. a % v + s) (CONS h' t') ([] :(real^N)list) z [base7] by REWRITE_TAC [NOT_CONS_NIL; NOT_SUC; ITLIST2; LENGTH; ALL; SUC_INJ; MAP2];
                                    now [step7]
                                      let h'' be real^N;
                                      let t'' be (real^N)list;
                                      assume LENGTH t'' = LENGTH (CONS h t)
                                      ==> LENGTH t'' = LENGTH (CONS h' t')
                                      ==> ITLIST2 (\a v s. a % v + s)
                                          (MAP2 (\a c. a - k * c) (CONS h t) (CONS h' t'))
                                          t''
                                          (u - k % z) =
                                          ITLIST2 (\a v s. a % v + s) (CONS h t) t'' u -
                                          k % ITLIST2 (\a v s. a % v + s) (CONS h' t') t'' z [hyp15];
                                      thus LENGTH (CONS h'' t'') = LENGTH (CONS h t)
                                      ==> LENGTH (CONS h'' t'') = LENGTH (CONS h' t')
                                      ==> ITLIST2 (\a v s. a % v + s)
                                          (MAP2 (\a c. a - k * c) (CONS h t) (CONS h' t'))
                                          (CONS h'' t'')
                                          (u - k % z) =
                                          ITLIST2 (\a v s. a % v + s) (CONS h t) (CONS h'' t'') u -
                                          k % ITLIST2 (\a v s. a % v + s) (CONS h' t') (CONS h'' t'') z
                                      proof
                                        LENGTH t'' = LENGTH t
                                        ==> LENGTH t = LENGTH t'
                                        ==> (h - k * h') % h'' +
                                            ITLIST2 (\a v s. a % v + s) t t'' u -
                                            k % ITLIST2 (\a v s. a % v + s) t' t'' z =
                                            (h % h'' + ITLIST2 (\a v s. a % v + s) t t'' u) -
                                            k % (h' % h'' + ITLIST2 (\a v s. a % v + s) t' t'' z) [sufficient21]
                                        proof
                                          assume LENGTH t'' = LENGTH t [hyp16];
                                          assume LENGTH t = LENGTH t' [hyp17];
                                        qed by VECTOR_ARITH_TAC, hyp12, hyp14, hyp15, hyp16, hyp17;
                                        LENGTH t'' = LENGTH t
                                        ==> LENGTH t'' = LENGTH t'
                                        ==> (h - k * h') % h'' +
                                            ITLIST2 (\a v s. a % v + s) (MAP2 (\a c. a - k * c) t t') t''
                                            (u - k % z) =
                                            (h % h'' + ITLIST2 (\a v s. a % v + s) t t'' u) -
                                            k % (h' % h'' + ITLIST2 (\a v s. a % v + s) t' t'' z) [sufficient20] by ASM_SIMP_TAC [], hyp12, hyp14, hyp15, sufficient21;
                                      qed by REWRITE_TAC [NOT_CONS_NIL; NOT_SUC; ITLIST2; LENGTH; ALL; SUC_INJ; MAP2], sufficient20;
                                    end;
                                  qed by LIST_INDUCT_TAC, base7, step7;
                                end;
                              qed by LIST_INDUCT_TAC, base5, step6;
                            end;
                            forall as cs vs.
                                LENGTH vs = LENGTH as
                                ==> LENGTH vs = LENGTH cs
                                ==> ITLIST2 (\a v s. a % v + s) (MAP2 (\a c. a - k * c) as cs) vs
                                    (u - k % z) =
                                    ITLIST2 (\a v s. a % v + s) as vs u -
                                    k % ITLIST2 (\a v s. a % v + s) cs vs z [sufficient19] by LIST_INDUCT_TAC, base, step4;
                            forall as cs vs.
                                LENGTH vs = LENGTH as
                                ==> LENGTH vs = LENGTH cs
                                ==> ITLIST2 (\a v s. a % v + s) (MAP2 (\a c. a - k * c) as cs) vs
                                    (u - k % z) =
                                    ITLIST2 (\a v s. a % v + s) as vs u -
                                    k % ITLIST2 (\a v s. a % v + s) cs vs z [sufficient18] by POP_ASSUM_LIST (K ALL_TAC), hyp2, hyp4, hyp5, hyp7, fold, fold2, hyp8, fact, sufficient19;
                            LENGTH vs = LENGTH as
                            ==> LENGTH vs = LENGTH cs
                            ==> ITLIST2 (\a v s. a % v + s) (MAP2 (\a c. a - k * c) as cs) vs
                                (u - k % z) =
                                ITLIST2 (\a v s. a % v + s) as vs u -
                                k % ITLIST2 (\a v s. a % v + s) cs vs z [sufficient17] by MAP_EVERY (fun v -> SPEC_TAC (v, v))
                              [`vs:(real^N)list`;
                              `cs:real list`;
                              `as:real list`], hyp2, hyp4, hyp5, hyp7, fold, fold2, hyp8, fact, sufficient18;
                            LENGTH vs = LENGTH cs
                            ==> ITLIST2 (\a v s. a % v + s) (MAP2 (\a c. a - k * c) as cs) vs
                                (u - k % z) =
                                ITLIST2 (\a v s. a % v + s) as vs u -
                                k % ITLIST2 (\a v s. a % v + s) cs vs z [sufficient16] by MATCH_MP_TAC, sufficient17, hyp6;
                            ITLIST2 (\a v s. a % v + s) (MAP2 (\a c. a - k * c) as cs) vs
                            (u - k % z) =
                            ITLIST2 (\a v s. a % v + s) as vs u -
                            k % ITLIST2 (\a v s. a % v + s) cs vs z [sufficient15] by MATCH_MP_TAC, sufficient16, hyp3;
                            ITLIST2 (\a v s. a % v + s) (MAP2 (\a c. a - k * c) as cs) vs x =
                            w - k % v [sufficient14] by MAP_EVERY EXPAND_TAC ["v"; "w"; "x"], hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, fold2, hyp8, fact, sufficient15;
                          qed by REWRITE_TAC
                            [ITLIST2; VECTOR_ARITH `(a = b + c:real^N) = (c = a - b)`], sufficient14;
                          orthogonal x v /\
                          ALL (orthogonal x) vs /\
                          LENGTH (MAP2 (\a c. a - k * c) as cs) = LENGTH vs /\
                          w =
                          ITLIST2 (\a v s. a % v + s) (CONS k (MAP2 (\a c. a - k * c) as cs))
                          (CONS v vs)
                          x [sufficient11] by REPEAT CONJ_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, fold2, hyp8, fact, branch, fact, branch2, branch3;
                          (orthogonal x v /\ ALL (orthogonal x) vs) /\
                          (exists h t.
                               CONS k (MAP2 (\a c. a - k * c) as cs) = CONS h t /\
                               LENGTH t = LENGTH vs) /\
                          w =
                          ITLIST2 (\a v s. a % v + s) (CONS k (MAP2 (\a c. a - k * c) as cs))
                          (CONS v vs)
                          x [sufficient10] by REWRITE_TAC [CONS_11; RIGHT_EXISTS_AND_THM; GSYM CONJ_ASSOC; UNWIND_THM1], sufficient11;
                        qed by MAP_EVERY EXISTS_TAC
                          [`x:real^N`;
                          `CONS k (MAP2 (\a c. a - k * c) as cs)`], hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, fold2, hyp8, sufficient10;
                      qed by SUBS, definition2, result;
                    qed by SUBS, definition, result2;
                  qed by MP_TAC
                    (ISPECL [`z:real^N`; `u:real^N`] COMPONENT_ORTHOGONAL), hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient9;
                end;
              qed by DISCH_THEN
                (X_CHOOSE_THEN `u:real^N`
                   (X_CHOOSE_THEN `as:real list` ((o) STRIP_ASSUME_TAC GSYM))), hyp2, hyp3, hyp4, sufficient8;
            end;
            (exists u as.
                 ALL (orthogonal u) vs /\
                 LENGTH as = LENGTH vs /\
                 v = ITLIST2 (\a v s. a % v + s) as vs u)
            ==> (exists u as.
                     ALL (orthogonal u) vs /\
                     LENGTH as = LENGTH vs /\
                     w = ITLIST2 (\a v s. a % v + s) as vs u)
            ==> (exists u as.
                     (orthogonal u v /\ ALL (orthogonal u) vs) /\
                     (exists h t. as = CONS h t /\ LENGTH t = LENGTH vs) /\
                     w = ITLIST2 (\a v s. a % v + s) as (CONS v vs) u) [sufficient6] by DISCH_THEN
              (X_CHOOSE_THEN `z:real^N`
                 (X_CHOOSE_THEN `cs:real list` ((o) STRIP_ASSUME_TAC GSYM))), sufficient7;
          qed by FIRST_X_ASSUM
            (fun th ->
               then_ (MP_TAC (SPEC `w:real^N` th))
                 (MP_TAC (SPEC `v:real^N` th))), hyp, sufficient6;
        qed by REWRITE_TAC [LENGTH_EQ_CONS], sufficient5;
      end;
    qed by MAP_EVERY X_GEN_TAC [`v:real^N`; `vs:(real^N)list`], sufficient4;
  end;
  (forall w.
       exists (u :real^N) as.
           ALL (orthogonal (u :real^N)) ([] :(real^N)list) /\
           LENGTH as = LENGTH ([] :(real^N)list) /\
           w =
           ITLIST2 (\a v s. a % v + s) as ([] :(real^N)list) (u :real^N)) /\
  (forall a0 a1.
       (forall w.
            exists (u :real^N) as.
                ALL (orthogonal (u :real^N)) a1 /\
                LENGTH as = LENGTH a1 /\
                w = ITLIST2 (\a v s. a % v + s) as a1 (u :real^N))
       ==> (forall w.
                exists (u :real^N) as.
                    ALL (orthogonal (u :real^N)) (CONS a0 a1) /\
                    LENGTH as = LENGTH (CONS a0 a1) /\
                    w =
                    ITLIST2 (\a v s. a % v + s) as (CONS a0 a1)
                    (u :real^N))) [sufficient2] by SIMP_TAC [ALL; LENGTH; ITLIST2; LENGTH_EQ_NIL], sufficient3;
  forall vs w.
      exists (u :real^N) as.
          ALL (orthogonal (u :real^N)) vs /\
          LENGTH as = LENGTH vs /\
          w = ITLIST2 (\a v s. a % v + s) as vs (u :real^N) [sufficient] by MATCH_MP_TAC list_INDUCT, sufficient2;
qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence this is a simple equality.                                          *)
(* ------------------------------------------------------------------------- *)

let SOLOVAY_LEMMA = Miz3_inline.prove
 (`!P vs. (!w:real^N. P w vs) =
          (!as u. ALL (orthogonal u) vs /\ (LENGTH as = LENGTH vs)
                  ==> P (ITLIST2 (\a v s. a % v + s) as vs u) vs)`,
  ("@binding:Examples/solovay.ml:123:4:SOLOVAY_LEMMA:0", {miz|!(P:real^N->(real^N)list->bool) vs. ((forall w. P w vs) <=>
(forall as u.
     ALL (orthogonal u) vs /\ LENGTH as = LENGTH vs
     ==> P (ITLIST2 (\a v s. a % v + s) as vs u) vs))
proof
  let P be real^N->(real^N)list->bool;
  let vs be (real^N)list;
  (forall w. P w vs)
  ==> (forall as u.
           ALL (orthogonal u) vs /\ LENGTH as = LENGTH vs
           ==> P (ITLIST2 (\a v s. a % v + s) as vs u) vs) [forward] by MESON_TAC [];
  (forall as u.
       ALL (orthogonal u) vs /\ LENGTH as = LENGTH vs
       ==> P (ITLIST2 (\a v s. a % v + s) as vs u) vs)
  ==> (forall w. P w vs) [backward]
  proof
    assume forall as u.
        ALL (orthogonal u) vs /\ LENGTH as = LENGTH vs
        ==> P (ITLIST2 (\a v s. a % v + s) as vs u) vs [hyp];
    let w be real^N;
  qed by (MP_TAC
    (ISPECL [`w:real^N`; `vs:(real^N)list`]
       GRAM_SCHMIDT_LEMMA) THEN ASM_MESON_TAC []), hyp;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Set up the specific instances to get rid of list stuff.                   *)
(* ------------------------------------------------------------------------- *)

let FORALL_LENGTH_CLAUSES = Miz3_inline.prove
 (`((!l. (LENGTH l = 0) ==> P l) = P []) /\
   ((!l. (LENGTH l = SUC n) ==> P l) =
         (!h t. (LENGTH t = n) ==> P (CONS h t)))`,
  ("@binding:Examples/solovay.ml:136:4:FORALL_LENGTH_CLAUSES:0", {miz|parameter n be num;
parameter P be (?284380)list->bool;
((forall l. LENGTH l = 0 ==> P l) <=> P []) /\
((forall l. LENGTH l = SUC n ==> P l) <=>
 (forall h t. LENGTH t = n ==> P (CONS h t))) by MESON_TAC [LENGTH; LENGTH_EQ_NIL; NOT_SUC; LENGTH_EQ_CONS];
|miz}));;

let ORTHOGONAL_SIMP_CLAUSES = Miz3_inline.prove
 (`orthogonal u x
   ==> (u dot x = &0) /\ (x dot u = &0) /\
       (u dot (a % x) = &0) /\ ((a % x) dot u = &0) /\
       (u dot (a % x + y) = u dot y) /\ ((a % x + y) dot u = y dot u) /\
       (u dot (y + a % x) = u dot y) /\ ((y + a % x) dot u = y dot u)`,
  ("@binding:Examples/solovay.ml:142:4:ORTHOGONAL_SIMP_CLAUSES:0", {miz|parameter a be real;
parameter x y u be real^?284514;
orthogonal u x
==> u dot x = &0 /\
    x dot u = &0 /\
    u dot a % x = &0 /\
    a % x dot u = &0 /\
    u dot (a % x + y) = u dot y /\
    (a % x + y) dot u = y dot u /\
    u dot (y + a % x) = u dot y /\
    (y + a % x) dot u = y dot u
proof
  u dot x = &0
  ==> x dot u = &0 /\
      a * &0 = &0 /\
      a * (x dot u) = &0 /\
      a * &0 + u dot y = u dot y /\
      a * (x dot u) + y dot u = y dot u /\
      u dot y + a * &0 = u dot y /\
      y dot u + a * (x dot u) = y dot u [sufficient] by (GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [DOT_SYM] THEN SIMP_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID]);
qed by SIMP_TAC [orthogonal; DOT_LADD; DOT_RADD; DOT_LMUL; DOT_RMUL], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A nicer proforma version.                                                 *)
(* ------------------------------------------------------------------------- *)

let ITLIST2_0_LEMMA = Miz3_inline.prove
 (`!u as vs. ITLIST2 (\a v s. a % v + s) as vs u =
             ITLIST2 (\a v s. a % v + s) as vs (vec 0) + u`,
  ("@binding:Examples/solovay.ml:156:4:ITLIST2_0_LEMMA:0", {miz|!(u:real^?284594) as vs. (ITLIST2 (\a v s. a % v + s) as vs u =
ITLIST2 (\a v s. a % v + s) as vs (vec 0) + u)
proof
  let u be real^?284594;
  set P = (\as:(real)list. forall vs.
    ITLIST2 (\a v s. a % v + s) as vs u =
    ITLIST2 (\a v s. a % v + s) as vs (vec 0) + u);
  (P []) [empty] by SIMP_TAC, ITLIST2_DEF, VECTOR_ADD_LID;
  now [step]
    let h be real;
    let t be (real)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ITLIST2_DEF, VECTOR_ADD_ASSOC, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let SOLOVAY_PROFORMA_EQ = Miz3_inline.prove
 (`(!w:real^N. P (MAP ((dot) w) (CONS w vs)) vs) =
   (!u. ALL (orthogonal u) vs
        ==> !as. (LENGTH as = LENGTH vs)
                 ==> P (CONS
                          ((ITLIST2 (\a v s. a % v + s) as vs (vec 0)) dot
                           (ITLIST2 (\a v s. a % v + s) as vs (vec 0)) +
                           u dot u)
                          (MAP ((dot)
                                (ITLIST2 (\a v s. a % v + s) as vs (vec 0)))
                               vs))
                 vs)`,
  ("@binding:Examples/solovay.ml:163:4:SOLOVAY_PROFORMA_EQ:0", {miz|parameter P be (real)list->(real^N)list->bool;
parameter vs be (real^N)list;
(!(w:real^N).
     (P:(real)list->(real^N)list->bool)
     ((MAP:(real^N->real)->(real^N)list->(real)list)
      (((dot):real^N->real^N->real) (w:real^N))
     ((CONS:real^N->(real^N)list->(real^N)list) (w:real^N)
     (vs:(real^N)list)))
     (vs:(real^N)list)) =
(!(u:real^N).
     (ALL:(real^N->bool)->(real^N)list->bool)
     ((orthogonal:real^N->real^N->bool) (u:real^N))
     (vs:(real^N)list)
     ==> (!(as:(real)list).
              (LENGTH:(real)list->num) (as:(real)list) =
              (LENGTH:(real^N)list->num) (vs:(real^N)list)
              ==> (P:(real)list->(real^N)list->bool)
                  ((CONS:real->(real)list->(real)list)
                   ((real_add:real->real->real)
                    ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                     (\(a:real) (v:real^N) (s:real^N).
                          (vector_add:real^N->real^N->real^N)
                          ((a:real) % (v:real^N))
                          (s:real^N))
                     (as:(real)list)
                     (vs:(real^N)list)
                     ((vec:num->real^N) 0) dot
                     (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                     (\(a:real) (v:real^N) (s:real^N).
                          (vector_add:real^N->real^N->real^N)
                          ((a:real) % (v:real^N))
                          (s:real^N))
                     (as:(real)list)
                     (vs:(real^N)list)
                     ((vec:num->real^N) 0))
                   ((u:real^N) dot (u:real^N)))
                  ((MAP:(real^N->real)->(real^N)list->(real)list)
                   (((dot):real^N->real^N->real)
                   ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                    (\(a:real) (v:real^N) (s:real^N).
                         (vector_add:real^N->real^N->real^N)
                         ((a:real) % (v:real^N))
                         (s:real^N))
                    (as:(real)list)
                    (vs:(real^N)list)
                   ((vec:num->real^N) 0)))
                  (vs:(real^N)list)))
                  (vs:(real^N)list))) [1]
proof
  !(u:real^N).
      (\(u:real^N).
           !(as:(real)list).
               (ALL:(real^N->bool)->(real^N)list->bool)
               ((orthogonal:real^N->real^N->bool) (u:real^N))
               (vs:(real^N)list) /\
               (LENGTH:(real)list->num) (as:(real)list) =
               (LENGTH:(real^N)list->num) (vs:(real^N)list)
               ==> (P:(real)list->(real^N)list->bool)
                   ((MAP:(real^N->real)->(real^N)list->(real)list)
                    (((dot):real^N->real^N->real)
                    ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                     (\(a:real) (v:real^N) (s:real^N).
                          (vector_add:real^N->real^N->real^N)
                          ((a:real) % (v:real^N))
                          (s:real^N))
                     (as:(real)list)
                     (vs:(real^N)list)
                    (u:real^N)))
                   ((CONS:real^N->(real^N)list->(real^N)list)
                    ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                     (\(a:real) (v:real^N) (s:real^N).
                          (vector_add:real^N->real^N->real^N)
                          ((a:real) % (v:real^N))
                          (s:real^N))
                     (as:(real)list)
                     (vs:(real^N)list)
                    (u:real^N))
                   (vs:(real^N)list)))
                   (vs:(real^N)list))
      (u:real^N) =
      (\(u:real^N).
           (ALL:(real^N->bool)->(real^N)list->bool)
           ((orthogonal:real^N->real^N->bool) (u:real^N))
           (vs:(real^N)list)
           ==> (!(as:(real)list).
                    (LENGTH:(real)list->num) (as:(real)list) =
                    (LENGTH:(real^N)list->num) (vs:(real^N)list)
                    ==> (P:(real)list->(real^N)list->bool)
                        ((CONS:real->(real)list->(real)list)
                         ((real_add:real->real->real)
                          ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                           (\(a:real) (v:real^N) (s:real^N).
                                (vector_add:real^N->real^N->real^N)
                                ((a:real) % (v:real^N))
                                (s:real^N))
                           (as:(real)list)
                           (vs:(real^N)list)
                           ((vec:num->real^N) 0) dot
                           (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                           (\(a:real) (v:real^N) (s:real^N).
                                (vector_add:real^N->real^N->real^N)
                                ((a:real) % (v:real^N))
                                (s:real^N))
                           (as:(real)list)
                           (vs:(real^N)list)
                           ((vec:num->real^N) 0))
                         ((u:real^N) dot (u:real^N)))
                        ((MAP:(real^N->real)->(real^N)list->(real)list)
                         (((dot):real^N->real^N->real)
                         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                          (\(a:real) (v:real^N) (s:real^N).
                               (vector_add:real^N->real^N->real^N)
                               ((a:real) % (v:real^N))
                               (s:real^N))
                          (as:(real)list)
                          (vs:(real^N)list)
                         ((vec:num->real^N) 0)))
                        (vs:(real^N)list)))
                        (vs:(real^N)list)))
      (u:real^N) [2]
  proof
    let u be real^N;
    !(as:(real)list).
    (\(as:(real)list).
    (ALL:(real^N->bool)->(real^N)list->bool)
    ((orthogonal:real^N->real^N->bool) (u:real^N))
    (vs:(real^N)list) /\
    (LENGTH:(real)list->num) (as:(real)list) =
    (LENGTH:(real^N)list->num) (vs:(real^N)list)
    ==> (P:(real)list->(real^N)list->bool)
       ((MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        (u:real^N)))
       ((CONS:real^N->(real^N)list->(real^N)list)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        (u:real^N))
       (vs:(real^N)list)))
       (vs:(real^N)list))
    (as:(real)list) =
    (\(as:(real)list).
    (ALL:(real^N->bool)->(real^N)list->bool)
    ((orthogonal:real^N->real^N->bool) (u:real^N))
    (vs:(real^N)list)
    ==> (LENGTH:(real)list->num) (as:(real)list) =
       (LENGTH:(real^N)list->num) (vs:(real^N)list)
    ==> (P:(real)list->(real^N)list->bool)
       ((CONS:real->(real)list->(real)list)
        ((real_add:real->real->real)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
          ((vec:num->real^N) 0) dot
          (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
          ((vec:num->real^N) 0))
        ((u:real^N) dot (u:real^N)))
       ((MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        ((vec:num->real^N) 0)))
       (vs:(real^N)list)))
       (vs:(real^N)list))
    (as:(real)list) [3]
    proof
      let as be (real)list;
      (LENGTH:(real)list->num) (as:(real)list) =
      (LENGTH:(real^N)list->num) (vs:(real^N)list)
      ==> (ALL:(real^N->bool)->(real^N)list->bool)
          ((orthogonal:real^N->real^N->bool) (u:real^N))
          (vs:(real^N)list)
      ==> (P:(real)list->(real^N)list->bool)
          ((MAP:(real^N->real)->(real^N)list->(real)list)
           (((dot):real^N->real^N->real)
           ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
            (\(a:real) (v:real^N) (s:real^N).
                 (vector_add:real^N->real^N->real^N)
                 ((a:real) % (v:real^N))
                 (s:real^N))
            (as:(real)list)
            (vs:(real^N)list)
           (u:real^N)))
          ((CONS:real^N->(real^N)list->(real^N)list)
           ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
            (\(a:real) (v:real^N) (s:real^N).
                 (vector_add:real^N->real^N->real^N)
                 ((a:real) % (v:real^N))
                 (s:real^N))
            (as:(real)list)
            (vs:(real^N)list)
           (u:real^N))
          (vs:(real^N)list)))
          (vs:(real^N)list) =
          (P:(real)list->(real^N)list->bool)
          ((CONS:real->(real)list->(real)list)
           ((real_add:real->real->real)
            ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
             ((vec:num->real^N) 0) dot
             (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
             ((vec:num->real^N) 0))
           ((u:real^N) dot (u:real^N)))
          ((MAP:(real^N->real)->(real^N)list->(real)list)
           (((dot):real^N->real^N->real)
           ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
            (\(a:real) (v:real^N) (s:real^N).
                 (vector_add:real^N->real^N->real^N)
                 ((a:real) % (v:real^N))
                 (s:real^N))
            (as:(real)list)
            (vs:(real^N)list)
           ((vec:num->real^N) 0)))
          (vs:(real^N)list)))
          (vs:(real^N)list) [4]
      proof
        assume (LENGTH:(real)list->num) (as:(real)list) =
               (LENGTH:(real^N)list->num) (vs:(real^N)list) [5];
        assume (ALL:(real^N->bool)->(real^N)list->bool)
               ((orthogonal:real^N->real^N->bool) (u:real^N))
               (vs:(real^N)list) [6];
        (ALL:(real^N->bool)->(real^N)list->bool)
        ((orthogonal:real^N->real^N->bool) (u:real^N))
        []
        ==> (u:real^N) dot
            (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
            (\(a:real) (v:real^N) (s:real^N).
                 (vector_add:real^N->real^N->real^N)
                 ((a:real) % (v:real^N))
                 (s:real^N))
            []
            []
            ((vec:num->real^N) 0) =
            (real_of_num:num->real)0 [7]
          from REWRITE_TAC [ALL; ITLIST2; DOT_RZERO; SUC_INJ];
        (LENGTH:(real)list->num) [] = (LENGTH:(real^N)list->num) [] /\
        (ALL:(real^N->bool)->(real^N)list->bool)
        ((orthogonal:real^N->real^N->bool) (u:real^N))
        []
        ==> (u:real^N) dot
            (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
            (\(a:real) (v:real^N) (s:real^N).
                 (vector_add:real^N->real^N->real^N)
                 ((a:real) % (v:real^N))
                 (s:real^N))
            []
            []
            ((vec:num->real^N) 0) =
            (real_of_num:num->real)0 [8]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LENGTH; NOT_SUC]),7;
        !(h:real^N) (t:(real^N)list).
            ((LENGTH:(real)list->num) [] =
             (LENGTH:(real^N)list->num) (t:(real^N)list) /\
             (ALL:(real^N->bool)->(real^N)list->bool)
             ((orthogonal:real^N->real^N->bool) (u:real^N))
             (t:(real^N)list)
             ==> (u:real^N) dot
                 (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                 (\(a:real) (v:real^N) (s:real^N).
                      (vector_add:real^N->real^N->real^N)
                      ((a:real) % (v:real^N))
                      (s:real^N))
                 []
                 (t:(real^N)list)
                 ((vec:num->real^N) 0) =
                 (real_of_num:num->real)0)
            ==> (LENGTH:(real)list->num) [] =
                (LENGTH:(real^N)list->num)
                ((CONS:real^N->(real^N)list->(real^N)list) (h:real^N)
                (t:(real^N)list)) /\
                (ALL:(real^N->bool)->(real^N)list->bool)
                ((orthogonal:real^N->real^N->bool) (u:real^N))
                ((CONS:real^N->(real^N)list->(real^N)list) (h:real^N)
                (t:(real^N)list))
            ==> (u:real^N) dot
                (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                (\(a:real) (v:real^N) (s:real^N).
                     (vector_add:real^N->real^N->real^N)
                     ((a:real) % (v:real^N))
                     (s:real^N))
                []
                ((CONS:real^N->(real^N)list->(real^N)list) (h:real^N)
                (t:(real^N)list))
                ((vec:num->real^N) 0) =
                (real_of_num:num->real)0 [9]
        proof
          let h be real^N;
          let t be (real^N)list;
          assume (LENGTH:(real)list->num) [] =
                 (LENGTH:(real^N)list->num) (t:(real^N)list) /\
                 (ALL:(real^N->bool)->(real^N)list->bool)
                 ((orthogonal:real^N->real^N->bool) (u:real^N))
                 (t:(real^N)list)
                 ==> (u:real^N) dot
                     (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                     (\(a:real) (v:real^N) (s:real^N).
                          (vector_add:real^N->real^N->real^N)
                          ((a:real) % (v:real^N))
                          (s:real^N))
                     []
                     (t:(real^N)list)
                     ((vec:num->real^N) 0) =
                     (real_of_num:num->real)0 [10];
        qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LENGTH; NOT_SUC]),10;
        !(h:real) (t:(real)list).
            (!(vs:(real^N)list).
                 (LENGTH:(real)list->num) (t:(real)list) =
                 (LENGTH:(real^N)list->num) (vs:(real^N)list) /\
                 (ALL:(real^N->bool)->(real^N)list->bool)
                 ((orthogonal:real^N->real^N->bool) (u:real^N))
                 (vs:(real^N)list)
                 ==> (u:real^N) dot
                     (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                     (\(a:real) (v:real^N) (s:real^N).
                          (vector_add:real^N->real^N->real^N)
                          ((a:real) % (v:real^N))
                          (s:real^N))
                     (t:(real)list)
                     (vs:(real^N)list)
                     ((vec:num->real^N) 0) =
                     (real_of_num:num->real)0)
            ==> (LENGTH:(real)list->num)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)) =
                (LENGTH:(real^N)list->num) [] /\
                (ALL:(real^N->bool)->(real^N)list->bool)
                ((orthogonal:real^N->real^N->bool) (u:real^N))
                []
            ==> (u:real^N) dot
                (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                (\(a:real) (v:real^N) (s:real^N).
                     (vector_add:real^N->real^N->real^N)
                     ((a:real) % (v:real^N))
                     (s:real^N))
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
                []
                ((vec:num->real^N) 0) =
                (real_of_num:num->real)0 [11]
        proof
          let h be real;
          let t be (real)list;
          assume !(vs:(real^N)list).
                     (LENGTH:(real)list->num) (t:(real)list) =
                     (LENGTH:(real^N)list->num) (vs:(real^N)list) /\
                     (ALL:(real^N->bool)->(real^N)list->bool)
                     ((orthogonal:real^N->real^N->bool) (u:real^N))
                     (vs:(real^N)list)
                     ==> (u:real^N) dot
                         (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                         (\(a:real) (v:real^N) (s:real^N).
                              (vector_add:real^N->real^N->real^N)
                              ((a:real) % (v:real^N))
                              (s:real^N))
                         (t:(real)list)
                         (vs:(real^N)list)
                         ((vec:num->real^N) 0) =
                         (real_of_num:num->real)0 [12];
        qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LENGTH; NOT_SUC]),12;
        !(h:real) (t:(real)list) (h':real^N) (t':(real^N)list).
            ((LENGTH:(real)list->num)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) =
             (LENGTH:(real^N)list->num) (t':(real^N)list) /\
             (ALL:(real^N->bool)->(real^N)list->bool)
             ((orthogonal:real^N->real^N->bool) (u:real^N))
             (t':(real^N)list)
             ==> (u:real^N) dot
                 (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                 (\(a:real) (v:real^N) (s:real^N).
                      (vector_add:real^N->real^N->real^N)
                      ((a:real) % (v:real^N))
                      (s:real^N))
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list))
                 (t':(real^N)list)
                 ((vec:num->real^N) 0) =
                 (real_of_num:num->real)0)
            ==> (!(vs:(real^N)list).
                     (LENGTH:(real)list->num) (t:(real)list) =
                     (LENGTH:(real^N)list->num) (vs:(real^N)list) /\
                     (ALL:(real^N->bool)->(real^N)list->bool)
                     ((orthogonal:real^N->real^N->bool) (u:real^N))
                     (vs:(real^N)list)
                     ==> (u:real^N) dot
                         (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                         (\(a:real) (v:real^N) (s:real^N).
                              (vector_add:real^N->real^N->real^N)
                              ((a:real) % (v:real^N))
                              (s:real^N))
                         (t:(real)list)
                         (vs:(real^N)list)
                         ((vec:num->real^N) 0) =
                         (real_of_num:num->real)0)
            ==> (LENGTH:(real)list->num)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)) =
                (LENGTH:(real^N)list->num)
                ((CONS:real^N->(real^N)list->(real^N)list) (h':real^N)
                (t':(real^N)list)) /\
                (ALL:(real^N->bool)->(real^N)list->bool)
                ((orthogonal:real^N->real^N->bool) (u:real^N))
                ((CONS:real^N->(real^N)list->(real^N)list) (h':real^N)
                (t':(real^N)list))
            ==> (u:real^N) dot
                (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                (\(a:real) (v:real^N) (s:real^N).
                     (vector_add:real^N->real^N->real^N)
                     ((a:real) % (v:real^N))
                     (s:real^N))
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
                ((CONS:real^N->(real^N)list->(real^N)list) (h':real^N)
                (t':(real^N)list))
                ((vec:num->real^N) 0) =
                (real_of_num:num->real)0 [13]
        proof
          let h be real;
          let t be (real)list;
          let h' be real^N;
          let t' be (real^N)list;
          assume (LENGTH:(real)list->num)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)) =
                 (LENGTH:(real^N)list->num) (t':(real^N)list) /\
                 (ALL:(real^N->bool)->(real^N)list->bool)
                 ((orthogonal:real^N->real^N->bool) (u:real^N))
                 (t':(real^N)list)
                 ==> (u:real^N) dot
                     (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                     (\(a:real) (v:real^N) (s:real^N).
                          (vector_add:real^N->real^N->real^N)
                          ((a:real) % (v:real^N))
                          (s:real^N))
                     ((CONS:real->(real)list->(real)list) (h:real)
                     (t:(real)list))
                     (t':(real^N)list)
                     ((vec:num->real^N) 0) =
                     (real_of_num:num->real)0 [14];
          assume !(vs:(real^N)list).
                     (LENGTH:(real)list->num) (t:(real)list) =
                     (LENGTH:(real^N)list->num) (vs:(real^N)list) /\
                     (ALL:(real^N->bool)->(real^N)list->bool)
                     ((orthogonal:real^N->real^N->bool) (u:real^N))
                     (vs:(real^N)list)
                     ==> (u:real^N) dot
                         (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                         (\(a:real) (v:real^N) (s:real^N).
                              (vector_add:real^N->real^N->real^N)
                              ((a:real) % (v:real^N))
                              (s:real^N))
                         (t:(real)list)
                         (vs:(real^N)list)
                         ((vec:num->real^N) 0) =
                         (real_of_num:num->real)0 [15];
          (LENGTH:(real)list->num) (t:(real)list) =
          (LENGTH:(real^N)list->num) (t':(real^N)list) /\
          (u:real^N) dot (h':real^N) = (real_of_num:num->real)0 /\
          (ALL:(real^N->bool)->(real^N)list->bool)
          ((orthogonal:real^N->real^N->bool) (u:real^N))
          (t':(real^N)list)
          ==> (real_mul:real->real->real) (h:real)
              ((real_of_num:num->real)0) =
              (real_of_num:num->real)0 [16]
            by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_MUL_RZERO]),15,14;
          (LENGTH:(real)list->num) (t:(real)list) =
          (LENGTH:(real^N)list->num) (t':(real^N)list) /\
          (orthogonal:real^N->real^N->bool) (u:real^N) (h':real^N) /\
          (ALL:(real^N->bool)->(real^N)list->bool)
          ((orthogonal:real^N->real^N->bool) (u:real^N))
          (t':(real^N)list)
          ==> (real_mul:real->real->real) (h:real)
              ((u:real^N) dot (h':real^N)) =
              (real_of_num:num->real)0 [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [orthogonal]),15,14,16;
          (LENGTH:(real)list->num) (t:(real)list) =
          (LENGTH:(real^N)list->num) (t':(real^N)list) /\
          (orthogonal:real^N->real^N->bool) (u:real^N) (h':real^N) /\
          (ALL:(real^N->bool)->(real^N)list->bool)
          ((orthogonal:real^N->real^N->bool) (u:real^N))
          (t':(real^N)list)
          ==> (real_add:real->real->real)
              ((u:real^N) dot (h:real) % (h':real^N))
              ((real_of_num:num->real)0) =
              (real_of_num:num->real)0 [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ADD_RID; DOT_RMUL]),15,14,17;
          (LENGTH:(real)list->num) (t:(real)list) =
          (LENGTH:(real^N)list->num) (t':(real^N)list) /\
          (orthogonal:real^N->real^N->bool) (u:real^N) (h':real^N) /\
          (ALL:(real^N->bool)->(real^N)list->bool)
          ((orthogonal:real^N->real^N->bool) (u:real^N))
          (t':(real^N)list)
          ==> (u:real^N) dot
              (vector_add:real^N->real^N->real^N)
              ((h:real) % (h':real^N))
              ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
               (\(a:real) (v:real^N) (s:real^N).
                    (vector_add:real^N->real^N->real^N)
                    ((a:real) % (v:real^N))
                    (s:real^N))
               (t:(real)list)
               (t':(real^N)list)
              ((vec:num->real^N) 0)) =
              (real_of_num:num->real)0 [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [DOT_RADD]),15,14,18;
          (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) =
          (SUC:num->num) ((LENGTH:(real^N)list->num) (t':(real^N)list)) /\
          (ALL:(real^N->bool)->(real^N)list->bool)
          ((orthogonal:real^N->real^N->bool) (u:real^N))
          ((CONS:real^N->(real^N)list->(real^N)list) (h':real^N)
          (t':(real^N)list))
          ==> (u:real^N) dot
              (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
              (\(a:real) (v:real^N) (s:real^N).
                   (vector_add:real^N->real^N->real^N)
                   ((a:real) % (v:real^N))
                   (s:real^N))
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))
              ((CONS:real^N->(real^N)list->(real^N)list) (h':real^N)
              (t':(real^N)list))
              ((vec:num->real^N) 0) =
              (real_of_num:num->real)0 [20]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL; ITLIST2; DOT_RZERO; SUC_INJ]),15,14,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LENGTH; NOT_SUC]),15,14,20;
        !(as:(real)list) (vs:(real^N)list).
            (LENGTH:(real)list->num) (as:(real)list) =
            (LENGTH:(real^N)list->num) (vs:(real^N)list) /\
            (ALL:(real^N->bool)->(real^N)list->bool)
            ((orthogonal:real^N->real^N->bool) (u:real^N))
            (vs:(real^N)list)
            ==> (u:real^N) dot
                (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                (\(a:real) (v:real^N) (s:real^N).
                     (vector_add:real^N->real^N->real^N)
                     ((a:real) % (v:real^N))
                     (s:real^N))
                (as:(real)list)
                (vs:(real^N)list)
                ((vec:num->real^N) 0) =
                (real_of_num:num->real)0 [21]
          by MIZ3_HOL_BRANCHES [] 4 (REPEAT LIST_INDUCT_TAC),8,9,11,13;
        !(vs:(real^N)list).
            (LENGTH:(real)list->num) (as:(real)list) =
            (LENGTH:(real^N)list->num) (vs:(real^N)list) /\
            (ALL:(real^N->bool)->(real^N)list->bool)
            ((orthogonal:real^N->real^N->bool) (u:real^N))
            (vs:(real^N)list)
            ==> (u:real^N) dot
                (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                (\(a:real) (v:real^N) (s:real^N).
                     (vector_add:real^N->real^N->real^N)
                     ((a:real) % (v:real^N))
                     (s:real^N))
                (as:(real)list)
                (vs:(real^N)list)
                ((vec:num->real^N) 0) =
                (real_of_num:num->real)0 [22]
          by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "as:(real)list"), (parse_term "as:(real)list"))),21;
        (LENGTH:(real)list->num) (as:(real)list) =
        (LENGTH:(real^N)list->num) (vs:(real^N)list) /\
        (ALL:(real^N->bool)->(real^N)list->bool)
        ((orthogonal:real^N->real^N->bool) (u:real^N))
        (vs:(real^N)list)
        ==> (u:real^N) dot
            (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
            (\(a:real) (v:real^N) (s:real^N).
                 (vector_add:real^N->real^N->real^N)
                 ((a:real) % (v:real^N))
                 (s:real^N))
            (as:(real)list)
            (vs:(real^N)list)
            ((vec:num->real^N) 0) =
            (real_of_num:num->real)0 [23]
          by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "vs:(real^N)list"), (parse_term "vs:(real^N)list"))),22;
        (u:real^N) dot
        (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
        (\(a:real) (v:real^N) (s:real^N).
             (vector_add:real^N->real^N->real^N)
             ((a:real) % (v:real^N))
             (s:real^N))
        (as:(real)list)
        (vs:(real^N)list)
        ((vec:num->real^N) 0) =
        (real_of_num:num->real)0 [24]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),6,5,23;
        !(x:real^N).
            (MEM:real^N->(real^N)list->bool) (x:real^N)
            (vs:(real^N)list) /\
            (orthogonal:real^N->real^N->bool) (u:real^N) (x:real^N)
            ==> (u:real^N) dot (x:real^N) = (real_of_num:num->real)0 [25]
          by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [orthogonal]),6,5;
        (!(x:real^N).
             (MEM:real^N->(real^N)list->bool) (x:real^N)
             (vs:(real^N)list) /\
             (orthogonal:real^N->real^N->bool) (u:real^N) (x:real^N)
             ==> (\(x:real^N).
                      (u:real^N) dot (x:real^N) =
                      (real_of_num:num->real)0)
                 (x:real^N)) /\
        (ALL:(real^N->bool)->(real^N)list->bool)
        ((orthogonal:real^N->real^N->bool) (u:real^N))
        (vs:(real^N)list) [26]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [])),6,5,25;
        ?(P:real^N->bool).
            (!(x:real^N).
                 (MEM:real^N->(real^N)list->bool) (x:real^N)
                 (vs:(real^N)list) /\
                 (P:real^N->bool) (x:real^N)
                 ==> (\(x:real^N).
                          (u:real^N) dot (x:real^N) =
                          (real_of_num:num->real)0)
                     (x:real^N)) /\
            (ALL:(real^N->bool)->(real^N)list->bool) (P:real^N->bool)
            (vs:(real^N)list) [27]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "orthogonal (u:real^N)"))),6,5,26;
        (ALL:(real^N->bool)->(real^N)list->bool)
        (\(x:real^N).
             (u:real^N) dot (x:real^N) = (real_of_num:num->real)0)
        (vs:(real^N)list) [28]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC ALL_IMP),6,5,27;
        (ALL:(real^N->bool)->(real^N)list->bool)
        (\(x:real^N).
             (\(x:real^N).
                  (real_add:real->real->real)
                  ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                   (\(a:real) (v:real^N) (s:real^N).
                        (vector_add:real^N->real^N->real^N)
                        ((a:real) % (v:real^N))
                        (s:real^N))
                   (as:(real)list)
                   (vs:(real^N)list)
                   ((vec:num->real^N) 0) dot
                   (x:real^N))
                  ((u:real^N) dot (x:real^N)))
             (x:real^N) =
             (\(x:real^N).
                  (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                  (\(a:real) (v:real^N) (s:real^N).
                       (vector_add:real^N->real^N->real^N)
                       ((a:real) % (v:real^N))
                       (s:real^N))
                  (as:(real)list)
                  (vs:(real^N)list)
                  ((vec:num->real^N) 0) dot
                  (x:real^N))
             (x:real^N))
        (vs:(real^N)list) [29]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(a + b = a) <=> (b = &0)")])),6,5,28;
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (\(x:real^N).
             (real_add:real->real->real)
             ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
              (\(a:real) (v:real^N) (s:real^N).
                   (vector_add:real^N->real^N->real^N)
                   ((a:real) % (v:real^N))
                   (s:real^N))
              (as:(real)list)
              (vs:(real^N)list)
              ((vec:num->real^N) 0) dot
              (x:real^N))
             ((u:real^N) dot (x:real^N)))
        (vs:(real^N)list) =
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (\(x:real^N).
             (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
             ((vec:num->real^N) 0) dot
             (x:real^N))
        (vs:(real^N)list) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MAP_EQ),6,5,29;
        (u:real^N) dot
        (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
        (\(a:real) (v:real^N) (s:real^N).
             (vector_add:real^N->real^N->real^N)
             ((a:real) % (v:real^N))
             (s:real^N))
        (as:(real)list)
        (vs:(real^N)list)
        ((vec:num->real^N) 0) =
        (real_of_num:num->real)0 /\
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (\(x:real^N).
             (real_add:real->real->real)
             ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
              (\(a:real) (v:real^N) (s:real^N).
                   (vector_add:real^N->real^N->real^N)
                   ((a:real) % (v:real^N))
                   (s:real^N))
              (as:(real)list)
              (vs:(real^N)list)
              ((vec:num->real^N) 0) dot
              (x:real^N))
             ((u:real^N) dot (x:real^N)))
        (vs:(real^N)list) =
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (\(x:real^N).
             (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
             ((vec:num->real^N) 0) dot
             (x:real^N))
        (vs:(real^N)list) [31]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),6,5,24,30;
        (u:real^N) dot
        (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
        (\(a:real) (v:real^N) (s:real^N).
             (vector_add:real^N->real^N->real^N)
             ((a:real) % (v:real^N))
             (s:real^N))
        (as:(real)list)
        (vs:(real^N)list)
        ((vec:num->real^N) 0) =
        (real_of_num:num->real)0 /\
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (\(x:real^N).
             (vector_add:real^N->real^N->real^N)
             ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
              (\(a:real) (v:real^N) (s:real^N).
                   (vector_add:real^N->real^N->real^N)
                   ((a:real) % (v:real^N))
                   (s:real^N))
              (as:(real)list)
              (vs:(real^N)list)
             ((vec:num->real^N) 0))
             (u:real^N) dot
             (x:real^N))
        (vs:(real^N)list) =
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (\(x:real^N).
             (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
             ((vec:num->real^N) 0) dot
             (x:real^N))
        (vs:(real^N)list) [32]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DOT_LADD]),6,5,31;
        (u:real^N) dot
        (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
        (\(a:real) (v:real^N) (s:real^N).
             (vector_add:real^N->real^N->real^N)
             ((a:real) % (v:real^N))
             (s:real^N))
        (as:(real)list)
        (vs:(real^N)list)
        ((vec:num->real^N) 0) =
        (real_of_num:num->real)0 /\
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((vector_add:real^N->real^N->real^N)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
         ((vec:num->real^N) 0))
        (u:real^N)))
        (vs:(real^N)list) =
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        ((vec:num->real^N) 0)))
        (vs:(real^N)list) [33]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) RAND_CONV BINOP_CONV) LAND_CONV) [GSYM ETA_AX]),6,5,32;
        (real_add:real->real->real)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
         ((vec:num->real^N) 0) dot
         (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
         ((vec:num->real^N) 0))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((u:real^N) dot
          (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
          ((vec:num->real^N) 0)))
        ((u:real^N) dot (u:real^N))) =
        (real_add:real->real->real)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
         ((vec:num->real^N) 0) dot
         (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
         ((vec:num->real^N) 0))
        ((u:real^N) dot (u:real^N)) /\
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((vector_add:real^N->real^N->real^N)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
         ((vec:num->real^N) 0))
        (u:real^N)))
        (vs:(real^N)list) =
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        ((vec:num->real^N) 0)))
        (vs:(real^N)list) [34]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(a + &2 * b + c = a + c) <=> (b = &0)")]),6,5,33;
        (vector_add:real^N->real^N->real^N)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        ((vec:num->real^N) 0))
        (u:real^N) dot
        (vector_add:real^N->real^N->real^N)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        ((vec:num->real^N) 0))
        (u:real^N) =
        (real_add:real->real->real)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
         ((vec:num->real^N) 0) dot
         (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
         ((vec:num->real^N) 0))
        ((u:real^N) dot (u:real^N)) /\
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((vector_add:real^N->real^N->real^N)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
         ((vec:num->real^N) 0))
        (u:real^N)))
        (vs:(real^N)list) =
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        ((vec:num->real^N) 0)))
        (vs:(real^N)list) [35]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH
     (parse_term "(a + u) dot (a + u) = a dot a + &2 * (u dot a) + u dot u")]),6,5,34;
        (vector_add:real^N->real^N->real^N)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        ((vec:num->real^N) 0))
        (u:real^N) dot
        (vector_add:real^N->real^N->real^N)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        ((vec:num->real^N) 0))
        (u:real^N) =
        (real_add:real->real->real)
        ((vector_add:real^N->real^N->real^N)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
         ((vec:num->real^N) 0))
         ((vec:num->real^N) 0) dot
         (vector_add:real^N->real^N->real^N)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
         ((vec:num->real^N) 0))
         ((vec:num->real^N) 0))
        ((u:real^N) dot (u:real^N)) /\
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((vector_add:real^N->real^N->real^N)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
         ((vec:num->real^N) 0))
        (u:real^N)))
        (vs:(real^N)list) =
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((vector_add:real^N->real^N->real^N)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
         ((vec:num->real^N) 0))
        ((vec:num->real^N) 0)))
        (vs:(real^N)list) [36]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [VECTOR_ADD_RID]),6,5,35;
        (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
        (\(a:real) (v:real^N) (s:real^N).
             (vector_add:real^N->real^N->real^N)
             ((a:real) % (v:real^N))
             (s:real^N))
        (as:(real)list)
        (vs:(real^N)list)
        (u:real^N) dot
        (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
        (\(a:real) (v:real^N) (s:real^N).
             (vector_add:real^N->real^N->real^N)
             ((a:real) % (v:real^N))
             (s:real^N))
        (as:(real)list)
        (vs:(real^N)list)
        (u:real^N) =
        (real_add:real->real->real)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
         ((vec:num->real^N) 0) dot
         (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
         ((vec:num->real^N) 0))
        ((u:real^N) dot (u:real^N)) /\
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        (u:real^N)))
        (vs:(real^N)list) =
        (MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        ((vec:num->real^N) 0)))
        (vs:(real^N)list) [37]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ITLIST2_0_LEMMA]),6,5,36;
        (CONS:real->(real)list->(real)list)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
         (u:real^N) dot
         (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
         (u:real^N))
        ((MAP:(real^N->real)->(real^N)list->(real)list)
         (((dot):real^N->real^N->real)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
         (u:real^N)))
        (vs:(real^N)list)) =
        (CONS:real->(real)list->(real)list)
        ((real_add:real->real->real)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
          ((vec:num->real^N) 0) dot
          (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
          ((vec:num->real^N) 0))
        ((u:real^N) dot (u:real^N)))
        ((MAP:(real^N->real)->(real^N)list->(real)list)
         (((dot):real^N->real^N->real)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
         ((vec:num->real^N) 0)))
        (vs:(real^N)list)) [38]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [CONS_11]),6,5,37;
        (vs:(real^N)list) = (vs:(real^N)list) [39]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [CONS_11]),6,5;
        (P:(real)list->(real^N)list->bool)
        ((CONS:real->(real)list->(real)list)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
          (u:real^N) dot
          (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
          (u:real^N))
        ((MAP:(real^N->real)->(real^N)list->(real)list)
         (((dot):real^N->real^N->real)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
         (u:real^N)))
        (vs:(real^N)list)))
        (vs:(real^N)list) =
        (P:(real)list->(real^N)list->bool)
        ((CONS:real->(real)list->(real)list)
         ((real_add:real->real->real)
          ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
           (\(a:real) (v:real^N) (s:real^N).
                (vector_add:real^N->real^N->real^N)
                ((a:real) % (v:real^N))
                (s:real^N))
           (as:(real)list)
           (vs:(real^N)list)
           ((vec:num->real^N) 0) dot
           (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
           (\(a:real) (v:real^N) (s:real^N).
                (vector_add:real^N->real^N->real^N)
                ((a:real) % (v:real^N))
                (s:real^N))
           (as:(real)list)
           (vs:(real^N)list)
           ((vec:num->real^N) 0))
         ((u:real^N) dot (u:real^N)))
        ((MAP:(real^N->real)->(real^N)list->(real)list)
         (((dot):real^N->real^N->real)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
         ((vec:num->real^N) 0)))
        (vs:(real^N)list)))
        (vs:(real^N)list) [40]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (BINOP_TAC),6,5,38,39;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MAP]),6,5,40;
      (ALL:(real^N->bool)->(real^N)list->bool)
      ((orthogonal:real^N->real^N->bool) (u:real^N))
      (vs:(real^N)list) /\
      (LENGTH:(real)list->num) (as:(real)list) =
      (LENGTH:(real^N)list->num) (vs:(real^N)list)
      ==> (P:(real)list->(real^N)list->bool)
          ((MAP:(real^N->real)->(real^N)list->(real)list)
           (((dot):real^N->real^N->real)
           ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
            (\(a:real) (v:real^N) (s:real^N).
                 (vector_add:real^N->real^N->real^N)
                 ((a:real) % (v:real^N))
                 (s:real^N))
            (as:(real)list)
            (vs:(real^N)list)
           (u:real^N)))
          ((CONS:real^N->(real^N)list->(real^N)list)
           ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
            (\(a:real) (v:real^N) (s:real^N).
                 (vector_add:real^N->real^N->real^N)
                 ((a:real) % (v:real^N))
                 (s:real^N))
            (as:(real)list)
            (vs:(real^N)list)
           (u:real^N))
          (vs:(real^N)list)))
          (vs:(real^N)list) =
          (P:(real)list->(real^N)list->bool)
          ((CONS:real->(real)list->(real)list)
           ((real_add:real->real->real)
            ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
             ((vec:num->real^N) 0) dot
             (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
             ((vec:num->real^N) 0))
           ((u:real^N) dot (u:real^N)))
          ((MAP:(real^N->real)->(real^N)list->(real)list)
           (((dot):real^N->real^N->real)
           ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
            (\(a:real) (v:real^N) (s:real^N).
                 (vector_add:real^N->real^N->real^N)
                 ((a:real) % (v:real^N))
                 (s:real^N))
            (as:(real)list)
            (vs:(real^N)list)
           ((vec:num->real^N) 0)))
          (vs:(real^N)list)))
          (vs:(real^N)list) [41] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
      ((ALL:(real^N->bool)->(real^N)list->bool)
       ((orthogonal:real^N->real^N->bool) (u:real^N))
       (vs:(real^N)list) /\
       (LENGTH:(real)list->num) (as:(real)list) =
       (LENGTH:(real^N)list->num) (vs:(real^N)list)
       ==> (P:(real)list->(real^N)list->bool)
           ((MAP:(real^N->real)->(real^N)list->(real)list)
            (((dot):real^N->real^N->real)
            ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
            (u:real^N)))
           ((CONS:real^N->(real^N)list->(real^N)list)
            ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
            (u:real^N))
           (vs:(real^N)list)))
           (vs:(real^N)list)) =
      ((ALL:(real^N->bool)->(real^N)list->bool)
       ((orthogonal:real^N->real^N->bool) (u:real^N))
       (vs:(real^N)list) /\
       (LENGTH:(real)list->num) (as:(real)list) =
       (LENGTH:(real^N)list->num) (vs:(real^N)list)
       ==> (P:(real)list->(real^N)list->bool)
           ((CONS:real->(real)list->(real)list)
            ((real_add:real->real->real)
             ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
              (\(a:real) (v:real^N) (s:real^N).
                   (vector_add:real^N->real^N->real^N)
                   ((a:real) % (v:real^N))
                   (s:real^N))
              (as:(real)list)
              (vs:(real^N)list)
              ((vec:num->real^N) 0) dot
              (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
              (\(a:real) (v:real^N) (s:real^N).
                   (vector_add:real^N->real^N->real^N)
                   ((a:real) % (v:real^N))
                   (s:real^N))
              (as:(real)list)
              (vs:(real^N)list)
              ((vec:num->real^N) 0))
            ((u:real^N) dot (u:real^N)))
           ((MAP:(real^N->real)->(real^N)list->(real)list)
            (((dot):real^N->real^N->real)
            ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
            ((vec:num->real^N) 0)))
           (vs:(real^N)list)))
           (vs:(real^N)list)) [42]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(a ==> (b = c)) ==> (a ==> b <=> a ==> c)"))),41;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP])),42;
    !(x:(real)list).
    (\(as:(real)list).
    (ALL:(real^N->bool)->(real^N)list->bool)
    ((orthogonal:real^N->real^N->bool) (u:real^N))
    (vs:(real^N)list) /\
    (LENGTH:(real)list->num) (as:(real)list) =
    (LENGTH:(real^N)list->num) (vs:(real^N)list)
    ==> (P:(real)list->(real^N)list->bool)
       ((MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        (u:real^N)))
       ((CONS:real^N->(real^N)list->(real^N)list)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        (u:real^N))
       (vs:(real^N)list)))
       (vs:(real^N)list))
    (x:(real)list) =
    (\(as:(real)list).
    (ALL:(real^N->bool)->(real^N)list->bool)
    ((orthogonal:real^N->real^N->bool) (u:real^N))
    (vs:(real^N)list)
    ==> (LENGTH:(real)list->num) (as:(real)list) =
       (LENGTH:(real^N)list->num) (vs:(real^N)list)
    ==> (P:(real)list->(real^N)list->bool)
       ((CONS:real->(real)list->(real)list)
        ((real_add:real->real->real)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
          ((vec:num->real^N) 0) dot
          (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
          ((vec:num->real^N) 0))
        ((u:real^N) dot (u:real^N)))
       ((MAP:(real^N->real)->(real^N)list->(real)list)
        (((dot):real^N->real^N->real)
        ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
         (\(a:real) (v:real^N) (s:real^N).
              (vector_add:real^N->real^N->real^N)
              ((a:real) % (v:real^N))
              (s:real^N))
         (as:(real)list)
         (vs:(real^N)list)
        ((vec:num->real^N) 0)))
       (vs:(real^N)list)))
       (vs:(real^N)list))
    (x:(real)list) [43]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "as:(real)list"))),3;
    (\(as:(real)list).
    (ALL:(real^N->bool)->(real^N)list->bool)
    ((orthogonal:real^N->real^N->bool) (u:real^N))
    (vs:(real^N)list) /\
    (LENGTH:(real)list->num) (as:(real)list) =
    (LENGTH:(real^N)list->num) (vs:(real^N)list)
    ==> (P:(real)list->(real^N)list->bool)
    ((MAP:(real^N->real)->(real^N)list->(real)list)
    (((dot):real^N->real^N->real)
    ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
     (\(a:real) (v:real^N) (s:real^N).
          (vector_add:real^N->real^N->real^N) ((a:real) % (v:real^N))
          (s:real^N))
     (as:(real)list)
     (vs:(real^N)list)
    (u:real^N)))
    ((CONS:real^N->(real^N)list->(real^N)list)
    ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
     (\(a:real) (v:real^N) (s:real^N).
          (vector_add:real^N->real^N->real^N) ((a:real) % (v:real^N))
          (s:real^N))
     (as:(real)list)
     (vs:(real^N)list)
    (u:real^N))
    (vs:(real^N)list)))
    (vs:(real^N)list)) =
    (\(as:(real)list).
    (ALL:(real^N->bool)->(real^N)list->bool)
    ((orthogonal:real^N->real^N->bool) (u:real^N))
    (vs:(real^N)list)
    ==> (LENGTH:(real)list->num) (as:(real)list) =
    (LENGTH:(real^N)list->num) (vs:(real^N)list)
    ==> (P:(real)list->(real^N)list->bool)
    ((CONS:real->(real)list->(real)list)
    ((real_add:real->real->real)
     ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
      (\(a:real) (v:real^N) (s:real^N).
           (vector_add:real^N->real^N->real^N) ((a:real) % (v:real^N))
           (s:real^N))
      (as:(real)list)
      (vs:(real^N)list)
      ((vec:num->real^N) 0) dot
      (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
      (\(a:real) (v:real^N) (s:real^N).
           (vector_add:real^N->real^N->real^N) ((a:real) % (v:real^N))
           (s:real^N))
      (as:(real)list)
      (vs:(real^N)list)
      ((vec:num->real^N) 0))
    ((u:real^N) dot (u:real^N)))
    ((MAP:(real^N->real)->(real^N)list->(real)list)
    (((dot):real^N->real^N->real)
    ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
     (\(a:real) (v:real^N) (s:real^N).
          (vector_add:real^N->real^N->real^N) ((a:real) % (v:real^N))
          (s:real^N))
     (as:(real)list)
     (vs:(real^N)list)
    ((vec:num->real^N) 0)))
    (vs:(real^N)list)))
    (vs:(real^N)list)) [44]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),43;
    (!(as:(real)list).
    (ALL:(real^N->bool)->(real^N)list->bool)
    ((orthogonal:real^N->real^N->bool) (u:real^N))
    (vs:(real^N)list) /\
    (LENGTH:(real)list->num) (as:(real)list) =
    (LENGTH:(real^N)list->num) (vs:(real^N)list)
    ==> (P:(real)list->(real^N)list->bool)
    ((MAP:(real^N->real)->(real^N)list->(real)list)
    (((dot):real^N->real^N->real)
    ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
     (\(a:real) (v:real^N) (s:real^N).
          (vector_add:real^N->real^N->real^N) ((a:real) % (v:real^N))
          (s:real^N))
     (as:(real)list)
     (vs:(real^N)list)
    (u:real^N)))
    ((CONS:real^N->(real^N)list->(real^N)list)
    ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
     (\(a:real) (v:real^N) (s:real^N).
          (vector_add:real^N->real^N->real^N) ((a:real) % (v:real^N))
          (s:real^N))
     (as:(real)list)
     (vs:(real^N)list)
    (u:real^N))
    (vs:(real^N)list)))
    (vs:(real^N)list)) =
    (!(as:(real)list).
    (ALL:(real^N->bool)->(real^N)list->bool)
    ((orthogonal:real^N->real^N->bool) (u:real^N))
    (vs:(real^N)list)
    ==> (LENGTH:(real)list->num) (as:(real)list) =
    (LENGTH:(real^N)list->num) (vs:(real^N)list)
    ==> (P:(real)list->(real^N)list->bool)
    ((CONS:real->(real)list->(real)list)
    ((real_add:real->real->real)
     ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
      (\(a:real) (v:real^N) (s:real^N).
           (vector_add:real^N->real^N->real^N) ((a:real) % (v:real^N))
           (s:real^N))
      (as:(real)list)
      (vs:(real^N)list)
      ((vec:num->real^N) 0) dot
      (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
      (\(a:real) (v:real^N) (s:real^N).
           (vector_add:real^N->real^N->real^N) ((a:real) % (v:real^N))
           (s:real^N))
      (as:(real)list)
      (vs:(real^N)list)
      ((vec:num->real^N) 0))
    ((u:real^N) dot (u:real^N)))
    ((MAP:(real^N->real)->(real^N)list->(real)list)
    (((dot):real^N->real^N->real)
    ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
     (\(a:real) (v:real^N) (s:real^N).
          (vector_add:real^N->real^N->real^N) ((a:real) % (v:real^N))
          (s:real^N))
     (as:(real)list)
     (vs:(real^N)list)
    ((vec:num->real^N) 0)))
    (vs:(real^N)list)))
    (vs:(real^N)list)) [45] by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),44;
    (!(as:(real)list).
    (ALL:(real^N->bool)->(real^N)list->bool)
    ((orthogonal:real^N->real^N->bool) (u:real^N))
    (vs:(real^N)list) /\
    (LENGTH:(real)list->num) (as:(real)list) =
    (LENGTH:(real^N)list->num) (vs:(real^N)list)
    ==> (P:(real)list->(real^N)list->bool)
    ((MAP:(real^N->real)->(real^N)list->(real)list)
    (((dot):real^N->real^N->real)
    ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
     (\(a:real) (v:real^N) (s:real^N).
          (vector_add:real^N->real^N->real^N) ((a:real) % (v:real^N))
          (s:real^N))
     (as:(real)list)
     (vs:(real^N)list)
    (u:real^N)))
    ((CONS:real^N->(real^N)list->(real^N)list)
    ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
     (\(a:real) (v:real^N) (s:real^N).
          (vector_add:real^N->real^N->real^N) ((a:real) % (v:real^N))
          (s:real^N))
     (as:(real)list)
     (vs:(real^N)list)
    (u:real^N))
    (vs:(real^N)list)))
    (vs:(real^N)list)) =
    ((ALL:(real^N->bool)->(real^N)list->bool)
    ((orthogonal:real^N->real^N->bool) (u:real^N))
    (vs:(real^N)list)
    ==> (!(as:(real)list).
    (LENGTH:(real)list->num) (as:(real)list) =
    (LENGTH:(real^N)list->num) (vs:(real^N)list)
    ==> (P:(real)list->(real^N)list->bool)
        ((CONS:real->(real)list->(real)list)
         ((real_add:real->real->real)
          ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
           (\(a:real) (v:real^N) (s:real^N).
                (vector_add:real^N->real^N->real^N)
                ((a:real) % (v:real^N))
                (s:real^N))
           (as:(real)list)
           (vs:(real^N)list)
           ((vec:num->real^N) 0) dot
           (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
           (\(a:real) (v:real^N) (s:real^N).
                (vector_add:real^N->real^N->real^N)
                ((a:real) % (v:real^N))
                (s:real^N))
           (as:(real)list)
           (vs:(real^N)list)
           ((vec:num->real^N) 0))
         ((u:real^N) dot (u:real^N)))
        ((MAP:(real^N->real)->(real^N)list->(real)list)
         (((dot):real^N->real^N->real)
         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
          (\(a:real) (v:real^N) (s:real^N).
               (vector_add:real^N->real^N->real^N)
               ((a:real) % (v:real^N))
               (s:real^N))
          (as:(real)list)
          (vs:(real^N)list)
         ((vec:num->real^N) 0)))
        (vs:(real^N)list)))
        (vs:(real^N)list))) [46]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_IMP_FORALL_THM]),45;
  qed
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),46;
  !(x:real^N).
      (\(u:real^N).
           !(as:(real)list).
               (ALL:(real^N->bool)->(real^N)list->bool)
               ((orthogonal:real^N->real^N->bool) (u:real^N))
               (vs:(real^N)list) /\
               (LENGTH:(real)list->num) (as:(real)list) =
               (LENGTH:(real^N)list->num) (vs:(real^N)list)
               ==> (P:(real)list->(real^N)list->bool)
                   ((MAP:(real^N->real)->(real^N)list->(real)list)
                    (((dot):real^N->real^N->real)
                    ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                     (\(a:real) (v:real^N) (s:real^N).
                          (vector_add:real^N->real^N->real^N)
                          ((a:real) % (v:real^N))
                          (s:real^N))
                     (as:(real)list)
                     (vs:(real^N)list)
                    (u:real^N)))
                   ((CONS:real^N->(real^N)list->(real^N)list)
                    ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                     (\(a:real) (v:real^N) (s:real^N).
                          (vector_add:real^N->real^N->real^N)
                          ((a:real) % (v:real^N))
                          (s:real^N))
                     (as:(real)list)
                     (vs:(real^N)list)
                    (u:real^N))
                   (vs:(real^N)list)))
                   (vs:(real^N)list))
      (x:real^N) =
      (\(u:real^N).
           (ALL:(real^N->bool)->(real^N)list->bool)
           ((orthogonal:real^N->real^N->bool) (u:real^N))
           (vs:(real^N)list)
           ==> (!(as:(real)list).
                    (LENGTH:(real)list->num) (as:(real)list) =
                    (LENGTH:(real^N)list->num) (vs:(real^N)list)
                    ==> (P:(real)list->(real^N)list->bool)
                        ((CONS:real->(real)list->(real)list)
                         ((real_add:real->real->real)
                          ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                           (\(a:real) (v:real^N) (s:real^N).
                                (vector_add:real^N->real^N->real^N)
                                ((a:real) % (v:real^N))
                                (s:real^N))
                           (as:(real)list)
                           (vs:(real^N)list)
                           ((vec:num->real^N) 0) dot
                           (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                           (\(a:real) (v:real^N) (s:real^N).
                                (vector_add:real^N->real^N->real^N)
                                ((a:real) % (v:real^N))
                                (s:real^N))
                           (as:(real)list)
                           (vs:(real^N)list)
                           ((vec:num->real^N) 0))
                         ((u:real^N) dot (u:real^N)))
                        ((MAP:(real^N->real)->(real^N)list->(real)list)
                         (((dot):real^N->real^N->real)
                         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                          (\(a:real) (v:real^N) (s:real^N).
                               (vector_add:real^N->real^N->real^N)
                               ((a:real) % (v:real^N))
                               (s:real^N))
                          (as:(real)list)
                          (vs:(real^N)list)
                         ((vec:num->real^N) 0)))
                        (vs:(real^N)list)))
                        (vs:(real^N)list)))
      (x:real^N) [47]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "u:real^N"))),2;
  (\(u:real^N).
       !(as:(real)list).
           (ALL:(real^N->bool)->(real^N)list->bool)
           ((orthogonal:real^N->real^N->bool) (u:real^N))
           (vs:(real^N)list) /\
           (LENGTH:(real)list->num) (as:(real)list) =
           (LENGTH:(real^N)list->num) (vs:(real^N)list)
           ==> (P:(real)list->(real^N)list->bool)
               ((MAP:(real^N->real)->(real^N)list->(real)list)
                (((dot):real^N->real^N->real)
                ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                 (\(a:real) (v:real^N) (s:real^N).
                      (vector_add:real^N->real^N->real^N)
                      ((a:real) % (v:real^N))
                      (s:real^N))
                 (as:(real)list)
                 (vs:(real^N)list)
                (u:real^N)))
               ((CONS:real^N->(real^N)list->(real^N)list)
                ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                 (\(a:real) (v:real^N) (s:real^N).
                      (vector_add:real^N->real^N->real^N)
                      ((a:real) % (v:real^N))
                      (s:real^N))
                 (as:(real)list)
                 (vs:(real^N)list)
                (u:real^N))
               (vs:(real^N)list)))
               (vs:(real^N)list)) =
  (\(u:real^N).
       (ALL:(real^N->bool)->(real^N)list->bool)
       ((orthogonal:real^N->real^N->bool) (u:real^N))
       (vs:(real^N)list)
       ==> (!(as:(real)list).
                (LENGTH:(real)list->num) (as:(real)list) =
                (LENGTH:(real^N)list->num) (vs:(real^N)list)
                ==> (P:(real)list->(real^N)list->bool)
                    ((CONS:real->(real)list->(real)list)
                     ((real_add:real->real->real)
                      ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                       (\(a:real) (v:real^N) (s:real^N).
                            (vector_add:real^N->real^N->real^N)
                            ((a:real) % (v:real^N))
                            (s:real^N))
                       (as:(real)list)
                       (vs:(real^N)list)
                       ((vec:num->real^N) 0) dot
                       (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                       (\(a:real) (v:real^N) (s:real^N).
                            (vector_add:real^N->real^N->real^N)
                            ((a:real) % (v:real^N))
                            (s:real^N))
                       (as:(real)list)
                       (vs:(real^N)list)
                       ((vec:num->real^N) 0))
                     ((u:real^N) dot (u:real^N)))
                    ((MAP:(real^N->real)->(real^N)list->(real)list)
                     (((dot):real^N->real^N->real)
                     ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                      (\(a:real) (v:real^N) (s:real^N).
                           (vector_add:real^N->real^N->real^N)
                           ((a:real) % (v:real^N))
                           (s:real^N))
                      (as:(real)list)
                      (vs:(real^N)list)
                     ((vec:num->real^N) 0)))
                    (vs:(real^N)list)))
                    (vs:(real^N)list))) [48]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),47;
  (!(u:real^N) (as:(real)list).
       (ALL:(real^N->bool)->(real^N)list->bool)
       ((orthogonal:real^N->real^N->bool) (u:real^N))
       (vs:(real^N)list) /\
       (LENGTH:(real)list->num) (as:(real)list) =
       (LENGTH:(real^N)list->num) (vs:(real^N)list)
       ==> (P:(real)list->(real^N)list->bool)
           ((MAP:(real^N->real)->(real^N)list->(real)list)
            (((dot):real^N->real^N->real)
            ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
            (u:real^N)))
           ((CONS:real^N->(real^N)list->(real^N)list)
            ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
            (u:real^N))
           (vs:(real^N)list)))
           (vs:(real^N)list)) =
  (!(u:real^N).
       (ALL:(real^N->bool)->(real^N)list->bool)
       ((orthogonal:real^N->real^N->bool) (u:real^N))
       (vs:(real^N)list)
       ==> (!(as:(real)list).
                (LENGTH:(real)list->num) (as:(real)list) =
                (LENGTH:(real^N)list->num) (vs:(real^N)list)
                ==> (P:(real)list->(real^N)list->bool)
                    ((CONS:real->(real)list->(real)list)
                     ((real_add:real->real->real)
                      ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                       (\(a:real) (v:real^N) (s:real^N).
                            (vector_add:real^N->real^N->real^N)
                            ((a:real) % (v:real^N))
                            (s:real^N))
                       (as:(real)list)
                       (vs:(real^N)list)
                       ((vec:num->real^N) 0) dot
                       (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                       (\(a:real) (v:real^N) (s:real^N).
                            (vector_add:real^N->real^N->real^N)
                            ((a:real) % (v:real^N))
                            (s:real^N))
                       (as:(real)list)
                       (vs:(real^N)list)
                       ((vec:num->real^N) 0))
                     ((u:real^N) dot (u:real^N)))
                    ((MAP:(real^N->real)->(real^N)list->(real)list)
                     (((dot):real^N->real^N->real)
                     ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                      (\(a:real) (v:real^N) (s:real^N).
                           (vector_add:real^N->real^N->real^N)
                           ((a:real) % (v:real^N))
                           (s:real^N))
                      (as:(real)list)
                      (vs:(real^N)list)
                     ((vec:num->real^N) 0)))
                    (vs:(real^N)list)))
                    (vs:(real^N)list))) [49]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),48;
  (!(as:(real)list) (u:real^N).
       (ALL:(real^N->bool)->(real^N)list->bool)
       ((orthogonal:real^N->real^N->bool) (u:real^N))
       (vs:(real^N)list) /\
       (LENGTH:(real)list->num) (as:(real)list) =
       (LENGTH:(real^N)list->num) (vs:(real^N)list)
       ==> (P:(real)list->(real^N)list->bool)
           ((MAP:(real^N->real)->(real^N)list->(real)list)
            (((dot):real^N->real^N->real)
            ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
            (u:real^N)))
           ((CONS:real^N->(real^N)list->(real^N)list)
            ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
             (\(a:real) (v:real^N) (s:real^N).
                  (vector_add:real^N->real^N->real^N)
                  ((a:real) % (v:real^N))
                  (s:real^N))
             (as:(real)list)
             (vs:(real^N)list)
            (u:real^N))
           (vs:(real^N)list)))
           (vs:(real^N)list)) =
  (!(u:real^N).
       (ALL:(real^N->bool)->(real^N)list->bool)
       ((orthogonal:real^N->real^N->bool) (u:real^N))
       (vs:(real^N)list)
       ==> (!(as:(real)list).
                (LENGTH:(real)list->num) (as:(real)list) =
                (LENGTH:(real^N)list->num) (vs:(real^N)list)
                ==> (P:(real)list->(real^N)list->bool)
                    ((CONS:real->(real)list->(real)list)
                     ((real_add:real->real->real)
                      ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                       (\(a:real) (v:real^N) (s:real^N).
                            (vector_add:real^N->real^N->real^N)
                            ((a:real) % (v:real^N))
                            (s:real^N))
                       (as:(real)list)
                       (vs:(real^N)list)
                       ((vec:num->real^N) 0) dot
                       (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                       (\(a:real) (v:real^N) (s:real^N).
                            (vector_add:real^N->real^N->real^N)
                            ((a:real) % (v:real^N))
                            (s:real^N))
                       (as:(real)list)
                       (vs:(real^N)list)
                       ((vec:num->real^N) 0))
                     ((u:real^N) dot (u:real^N)))
                    ((MAP:(real^N->real)->(real^N)list->(real)list)
                     (((dot):real^N->real^N->real)
                     ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                      (\(a:real) (v:real^N) (s:real^N).
                           (vector_add:real^N->real^N->real^N)
                           ((a:real) % (v:real^N))
                           (s:real^N))
                      (as:(real)list)
                      (vs:(real^N)list)
                     ((vec:num->real^N) 0)))
                    (vs:(real^N)list)))
                    (vs:(real^N)list))) [50]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SWAP_FORALL_THM]),49;
  (!(vs:(real^N)list).
       (!(w:real^N).
            (P:(real)list->(real^N)list->bool)
            ((MAP:(real^N->real)->(real^N)list->(real)list)
             (((dot):real^N->real^N->real) (w:real^N))
            ((CONS:real^N->(real^N)list->(real^N)list) (w:real^N)
            (vs:(real^N)list)))
            (vs:(real^N)list)) =
       (!(as:(real)list) (u:real^N).
            (ALL:(real^N->bool)->(real^N)list->bool)
            ((orthogonal:real^N->real^N->bool) (u:real^N))
            (vs:(real^N)list) /\
            (LENGTH:(real)list->num) (as:(real)list) =
            (LENGTH:(real^N)list->num) (vs:(real^N)list)
            ==> (P:(real)list->(real^N)list->bool)
                ((MAP:(real^N->real)->(real^N)list->(real)list)
                 (((dot):real^N->real^N->real)
                 ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                  (\(a:real) (v:real^N) (s:real^N).
                       (vector_add:real^N->real^N->real^N)
                       ((a:real) % (v:real^N))
                       (s:real^N))
                  (as:(real)list)
                  (vs:(real^N)list)
                 (u:real^N)))
                ((CONS:real^N->(real^N)list->(real^N)list)
                 ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                  (\(a:real) (v:real^N) (s:real^N).
                       (vector_add:real^N->real^N->real^N)
                       ((a:real) % (v:real^N))
                       (s:real^N))
                  (as:(real)list)
                  (vs:(real^N)list)
                 (u:real^N))
                (vs:(real^N)list)))
                (vs:(real^N)list)))
  ==> (!(w:real^N).
           (P:(real)list->(real^N)list->bool)
           ((MAP:(real^N->real)->(real^N)list->(real)list)
            (((dot):real^N->real^N->real) (w:real^N))
           ((CONS:real^N->(real^N)list->(real^N)list) (w:real^N)
           (vs:(real^N)list)))
           (vs:(real^N)list)) =
      (!(u:real^N).
           (ALL:(real^N->bool)->(real^N)list->bool)
           ((orthogonal:real^N->real^N->bool) (u:real^N))
           (vs:(real^N)list)
           ==> (!(as:(real)list).
                    (LENGTH:(real)list->num) (as:(real)list) =
                    (LENGTH:(real^N)list->num) (vs:(real^N)list)
                    ==> (P:(real)list->(real^N)list->bool)
                        ((CONS:real->(real)list->(real)list)
                         ((real_add:real->real->real)
                          ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                           (\(a:real) (v:real^N) (s:real^N).
                                (vector_add:real^N->real^N->real^N)
                                ((a:real) % (v:real^N))
                                (s:real^N))
                           (as:(real)list)
                           (vs:(real^N)list)
                           ((vec:num->real^N) 0) dot
                           (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                           (\(a:real) (v:real^N) (s:real^N).
                                (vector_add:real^N->real^N->real^N)
                                ((a:real) % (v:real^N))
                                (s:real^N))
                           (as:(real)list)
                           (vs:(real^N)list)
                           ((vec:num->real^N) 0))
                         ((u:real^N) dot (u:real^N)))
                        ((MAP:(real^N->real)->(real^N)list->(real)list)
                         (((dot):real^N->real^N->real)
                         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                          (\(a:real) (v:real^N) (s:real^N).
                               (vector_add:real^N->real^N->real^N)
                               ((a:real) % (v:real^N))
                               (s:real^N))
                          (as:(real)list)
                          (vs:(real^N)list)
                         ((vec:num->real^N) 0)))
                        (vs:(real^N)list)))
                        (vs:(real^N)list))) [51]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [th])),50;
  (!(vs:(real^N)list).
       (!(w:real^N).
            (\(w:real^N) (vs:(real^N)list).
                 (P:(real)list->(real^N)list->bool)
                 ((MAP:(real^N->real)->(real^N)list->(real)list)
                  (((dot):real^N->real^N->real) (w:real^N))
                 ((CONS:real^N->(real^N)list->(real^N)list) (w:real^N)
                 (vs:(real^N)list)))
                 (vs:(real^N)list))
            (w:real^N)
            (vs:(real^N)list)) =
       (!(as:(real)list) (u:real^N).
            (ALL:(real^N->bool)->(real^N)list->bool)
            ((orthogonal:real^N->real^N->bool) (u:real^N))
            (vs:(real^N)list) /\
            (LENGTH:(real)list->num) (as:(real)list) =
            (LENGTH:(real^N)list->num) (vs:(real^N)list)
            ==> (\(w:real^N) (vs:(real^N)list).
                     (P:(real)list->(real^N)list->bool)
                     ((MAP:(real^N->real)->(real^N)list->(real)list)
                      (((dot):real^N->real^N->real) (w:real^N))
                     ((CONS:real^N->(real^N)list->(real^N)list)
                      (w:real^N)
                     (vs:(real^N)list)))
                     (vs:(real^N)list))
                ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                 (\(a:real) (v:real^N) (s:real^N).
                      (vector_add:real^N->real^N->real^N)
                      ((a:real) % (v:real^N))
                      (s:real^N))
                 (as:(real)list)
                 (vs:(real^N)list)
                (u:real^N))
                (vs:(real^N)list)))
  ==> (!(w:real^N).
           (P:(real)list->(real^N)list->bool)
           ((MAP:(real^N->real)->(real^N)list->(real)list)
            (((dot):real^N->real^N->real) (w:real^N))
           ((CONS:real^N->(real^N)list->(real^N)list) (w:real^N)
           (vs:(real^N)list)))
           (vs:(real^N)list)) =
      (!(u:real^N).
           (ALL:(real^N->bool)->(real^N)list->bool)
           ((orthogonal:real^N->real^N->bool) (u:real^N))
           (vs:(real^N)list)
           ==> (!(as:(real)list).
                    (LENGTH:(real)list->num) (as:(real)list) =
                    (LENGTH:(real^N)list->num) (vs:(real^N)list)
                    ==> (P:(real)list->(real^N)list->bool)
                        ((CONS:real->(real)list->(real)list)
                         ((real_add:real->real->real)
                          ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                           (\(a:real) (v:real^N) (s:real^N).
                                (vector_add:real^N->real^N->real^N)
                                ((a:real) % (v:real^N))
                                (s:real^N))
                           (as:(real)list)
                           (vs:(real^N)list)
                           ((vec:num->real^N) 0) dot
                           (ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                           (\(a:real) (v:real^N) (s:real^N).
                                (vector_add:real^N->real^N->real^N)
                                ((a:real) % (v:real^N))
                                (s:real^N))
                           (as:(real)list)
                           (vs:(real^N)list)
                           ((vec:num->real^N) 0))
                         ((u:real^N) dot (u:real^N)))
                        ((MAP:(real^N->real)->(real^N)list->(real)list)
                         (((dot):real^N->real^N->real)
                         ((ITLIST2:(real->real^N->real^N->real^N)->(real)list->(real^N)list->real^N->real^N)
                          (\(a:real) (v:real^N) (s:real^N).
                               (vector_add:real^N->real^N->real^N)
                               ((a:real) % (v:real^N))
                               (s:real^N))
                          (as:(real)list)
                          (vs:(real^N)list)
                         ((vec:num->real^N) 0)))
                        (vs:(real^N)list)))
                        (vs:(real^N)list))) [52]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),51;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPEC
     (parse_term "\\w:real^N vs.  P (MAP ((dot) w) (CONS w vs)) vs :bool")
     SOLOVAY_LEMMA)),52;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The implication that we normally use.                                     *)
(* ------------------------------------------------------------------------- *)

let SOLOVAY_PROFORMA = Miz3_inline.prove
 (`!P vs.
   (!c. &0 <= c
        ==> !as. (LENGTH as = LENGTH vs)
                 ==> P (CONS ((ITLIST2 (\a v s. a % v + s) as vs (vec 0)) dot
                              (ITLIST2 (\a v s. a % v + s) as vs (vec 0)) + c)
                             (MAP ((dot)
                                   (ITLIST2 (\a v s. a % v + s) as vs (vec 0)))
                                  vs))
                    vs)
   ==> !w:real^N. P (MAP ((dot) w) (CONS w vs)) vs`,
  ("@binding:Examples/solovay.ml:211:4:SOLOVAY_PROFORMA:0", {miz|!(P:(real)list->(real^N)list->bool) vs. ((forall c.
     &0 <= c
     ==> (forall as.
              LENGTH as = LENGTH vs
              ==> P
                  (CONS
                   (ITLIST2 (\a v s. a % v + s) as vs (vec 0) dot
                    ITLIST2 (\a v s. a % v + s) as vs (vec 0) +
                    c)
                  (MAP
                   ((dot) (ITLIST2 (\a v s. a % v + s) as vs (vec 0)))
                  vs))
                  vs))
==> (forall w. P (MAP ((dot) w) (CONS w vs)) vs))
proof
  let P be (real)list->(real^N)list->bool;
  let vs be (real^N)list;
  forall u as.
      ((forall c as.
            &0 <= c /\ LENGTH as = LENGTH vs
            ==> P
                (CONS
                 (ITLIST2 (\a v s. a % v + s) as vs (vec 0) dot
                  ITLIST2 (\a v s. a % v + s) as vs (vec 0) +
                  c)
                (MAP ((dot) (ITLIST2 (\a v s. a % v + s) as vs (vec 0)))
                vs))
                vs) /\
       ALL (orthogonal u) vs) /\
      LENGTH as = LENGTH vs
      ==> P
          (CONS
           (ITLIST2 (\a v s. a % v + s) as vs (vec 0) dot
            ITLIST2 (\a v s. a % v + s) as vs (vec 0) +
            u dot u)
          (MAP ((dot) (ITLIST2 (\a v s. a % v + s) as vs (vec 0))) vs))
          vs [sufficient2]
  proof
    let u be real^N;
    let as be (real)list;
    assume ((forall c as.
          &0 <= c /\ LENGTH as = LENGTH vs
          ==> P
              (CONS
               (ITLIST2 (\a v s. a % v + s) as vs (vec 0) dot
                ITLIST2 (\a v s. a % v + s) as vs (vec 0) +
                c)
              (MAP ((dot) (ITLIST2 (\a v s. a % v + s) as vs (vec 0))) vs))
              vs) /\
     ALL (orthogonal u) vs) /\
    LENGTH as = LENGTH vs [hyp];
    forall c as.
        &0 <= c /\ LENGTH as = LENGTH vs
        ==> P
            (CONS
             (ITLIST2 (\a v s. a % v + s) as vs (vec 0) dot
              ITLIST2 (\a v s. a % v + s) as vs (vec 0) +
              c)
            (MAP ((dot) (ITLIST2 (\a v s. a % v + s) as vs (vec 0))) vs))
            vs [part] by MESON_TAC, hyp;
    ALL (orthogonal u) vs [part2] by MESON_TAC, hyp;
    LENGTH as = LENGTH vs [part3] by MESON_TAC, hyp;
    &0 <= u dot u /\ LENGTH as = LENGTH vs [sufficient3] by ASM_REWRITE_TAC [DOT_POS_LE], part3;
  qed by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, sufficient3;
  (forall c.
       &0 <= c
       ==> (forall as.
                LENGTH as = LENGTH vs
                ==> P
                    (CONS
                     (ITLIST2 (\a v s. a % v + s) as vs (vec 0) dot
                      ITLIST2 (\a v s. a % v + s) as vs (vec 0) +
                      c)
                    (MAP
                     ((dot) (ITLIST2 (\a v s. a % v + s) as vs (vec 0)))
                    vs))
                    vs))
  ==> (forall u.
           ALL (orthogonal u) vs
           ==> (forall as.
                    LENGTH as = LENGTH vs
                    ==> P
                        (CONS
                         (ITLIST2 (\a v s. a % v + s) as vs (vec 0) dot
                          ITLIST2 (\a v s. a % v + s) as vs (vec 0) +
                          u dot u)
                        (MAP
                         ((dot)
                         (ITLIST2 (\a v s. a % v + s) as vs (vec 0)))
                        vs))
                        vs)) [sufficient] by REWRITE_TAC [RIGHT_IMP_FORALL_THM; IMP_IMP], sufficient2;
qed by GEN_REWRITE_TAC RAND_CONV [SOLOVAY_PROFORMA_EQ], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Automatically set up an implication for n (+1 eliminated) quantifier.     *)
(* ------------------------------------------------------------------------- *)

let SOLOVAY_RULE =
  let v_tm = `v:(real^N)list` and d_tm = `d:real list`
  and elv_tm = `EL:num->(real^N)list->real^N`
  and eld_tm = `EL:num->(real)list->real`
  and rn_ty = `:real^N`
  and rewr_rule = REWRITE_RULE
   [MAP; EL; HD; TL; LENGTH; FORALL_LENGTH_CLAUSES;
    ITLIST2; VECTOR_ADD_RID; VECTOR_ADD_LID; DOT_LZERO]
  and sewr_rule = PURE_ONCE_REWRITE_RULE[DOT_SYM] in
  fun n ->
    let args =
      map (fun i -> mk_comb(mk_comb(elv_tm,mk_small_numeral i),v_tm))
          (0--(n-1)) @
      map (fun i -> mk_comb(mk_comb(eld_tm,mk_small_numeral i),d_tm))
          (1--n) @
      [mk_comb(mk_comb(eld_tm,mk_small_numeral 0),d_tm)] in
    let pty = itlist (mk_fun_ty o type_of) args bool_ty in
    let p_tm = list_mk_abs([d_tm;v_tm],list_mk_comb(mk_var("P",pty),args))
    and vs = make_args "v" [] (replicate rn_ty n) in
    let th1 = ISPECL [p_tm; mk_list(vs,rn_ty)] SOLOVAY_PROFORMA in
    let th2 = rewr_rule(CONV_RULE(TOP_DEPTH_CONV num_CONV) th1) in
    let th3 = sewr_rule th2 in
    itlist (fun v -> MATCH_MP MONO_FORALL o GEN v) vs th3;;

(* ------------------------------------------------------------------------- *)
(* Now instantiate it to some special cases.                                 *)
(* ------------------------------------------------------------------------- *)

let MK_SOLOVAY_PROFORMA =
  let preths = map SOLOVAY_RULE (0--9) in
  fun n -> if n < 10 then el n preths else SOLOVAY_RULE n;;

(* ------------------------------------------------------------------------- *)
(* Apply it to a goal.                                                       *)
(* ------------------------------------------------------------------------- *)

let is_vector_ty ty =
  match ty with
   Tyapp("cart",[Tyapp("real",[]);_]) -> true
  | _ -> false;;

let SOLOVAY_REDUCE_TAC (asl,w) =
  let avs = sort (<) (filter (is_vector_ty o type_of) (frees w)) in
  (REWRITE_TAC[DOT_SYM] THEN
   MAP_EVERY (fun v -> SPEC_TAC(v,v)) (rev avs) THEN
   MATCH_MP_TAC(MK_SOLOVAY_PROFORMA (length avs - 1)) THEN
   REWRITE_TAC[DOT_LADD; DOT_LMUL; DOT_RADD; DOT_RMUL; DOT_LZERO;
               DOT_RZERO] THEN
   REPEAT GEN_TAC) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Overall tactic.                                                           *)
(* ------------------------------------------------------------------------- *)

let SOLOVAY_VECTOR_TAC =
  REWRITE_TAC[dist; real_gt; real_ge; NORM_LT; NORM_LE; GSYM DOT_POS_LT] THEN
  REPEAT GEN_TAC THEN SOLOVAY_TAC THEN
  REWRITE_TAC[DOT_LZERO; DOT_RZERO] THEN
  REPEAT SOLOVAY_REDUCE_TAC THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_MUL_LID; REAL_MUL_RID;
              REAL_ADD_LID; REAL_ADD_RID] THEN
  REWRITE_TAC[IMP_IMP; RIGHT_IMP_FORALL_THM; GSYM CONJ_ASSOC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG;
              REAL_MUL_LID; REAL_MUL_RID; GSYM real_sub];;

(* ------------------------------------------------------------------------- *)
(* An example where REAL_RING then works.                                    *)
(* ------------------------------------------------------------------------- *)

let PYTHAGORAS = Miz3_inline.prove
 (`!A B C:real^N.
        orthogonal (A - B) (C - B)
        ==> norm(C - A) pow 2 = norm(B - A) pow 2 + norm(C - B) pow 2`,
  ("@binding:Examples/solovay.ml:302:4:PYTHAGORAS:0", {miz|!(A:real^N) B C. (orthogonal (A - B) (C - B)
==> norm (C - A) pow 2 = norm (B - A) pow 2 + norm (C - B) pow 2)
proof
  now [sufficient]
    let c h' h'' h c'' c' x x' x'' be real;
    thus &0 <= c'' /\
    &0 <= c' /\
    &0 <= c /\
    &0 <= x'' /\
    x'' pow 2 =
    ((h' * (h' * c'' + h'' * h * c'') +
      h'' * (h' * h * c'' + h'' * (h * h * c'' + c'))) +
     c) -
    (h' * h * c'' + h'' * (h * h * c'' + c')) -
    ((h' * h * c'' + h'' * (h * h * c'' + c')) - (h * h * c'' + c')) /\
    &0 <= x' /\
    x' pow 2 = (h * h * c'' + c') - h * c'' - (h * c'' - c'') /\
    &0 <= x /\
    x pow 2 =
    ((h' * (h' * c'' + h'' * h * c'') +
      h'' * (h' * h * c'' + h'' * (h * h * c'' + c'))) +
     c) -
    (h' * c'' + h'' * h * c'') -
    ((h' * c'' + h'' * h * c'') - c'') /\
    (h' * c'' + h'' * h * c'') -
    h * c'' -
    ((h' * h * c'' + h'' * (h * h * c'' + c')) - (h * h * c'' + c')) =
    &0
    ==> x pow 2 = x' pow 2 + x'' pow 2 by CONV_TAC REAL_RING;
  end;
qed by SOLOVAY_VECTOR_TAC, sufficient;
|miz}));;

(*** Actually in this case we can fairly easily do things manually, though
     we do need to explicitly use symmetry of the dot product.

let PYTHAGORAS = prove
 (`!A B C:real^N.
        orthogonal (A - B) (C - B)
        ==> norm(C - A) pow 2 = norm(B - A) pow 2 + norm(C - B) pow 2`,
  REWRITE_TAC[NORM_POW_2; orthogonal; DOT_LSUB; DOT_RSUB; DOT_SYM] THEN
  CONV_TAC REAL_RING);;

 ***)

(* ------------------------------------------------------------------------- *)
(* Examples.                                                                 *)
(* ------------------------------------------------------------------------- *)

needs "Examples/sos.ml";;

let EXAMPLE_1 = Miz3_inline.prove
 (`!x y:real^N. x dot y <= norm x * norm y`,
  ("@binding:Examples/solovay.ml:326:4:EXAMPLE_1:0", {miz|!(x:real^N) (y:real^N).
    (real_le:real->real->bool) ((x:real^N) dot (y:real^N))
    ((real_mul:real->real->real)
     ((vector_norm:real^N->real) (x:real^N))
    ((vector_norm:real^N->real) (y:real^N))) [1]
proof
  !(c:real) (h:real) (c':real) (x':real) (x'':real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (c':real) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0) (c:real) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x'':real) /\
      (real_pow:real->num->real) (x'':real) 2 =
      (real_add:real->real->real)
      ((real_mul:real->real->real) (h:real)
      ((real_mul:real->real->real) (h:real) (c':real)))
      (c:real) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x':real) /\
      (real_pow:real->num->real) (x':real) 2 = (c':real)
      ==> (real_le:real->real->bool)
          ((real_mul:real->real->real) (h:real) (c':real))
          ((real_mul:real->real->real) (x':real) (x'':real)) [2]
  proof
    let c h c' x' x'' be real;
  qed by CONV_TAC REAL_SOS;
qed by MIZ3_HOL_BRANCHES [] 1 (SOLOVAY_VECTOR_TAC),2;
|miz}));;

let EXAMPLE_2 = Miz3_inline.prove
 (`!x y:real^N. a % (x + y) = a % x + a % y`,
  ("@binding:Examples/solovay.ml:330:4:EXAMPLE_2:0", {miz|parameter a be real;
!(x:real^N) y. (a % (x + y) = a % x + a % y)
proof
  now [sufficient]
    let h c' c be real;
    thus &0 <= c' /\ &0 <= c
    ==> a * (a * (c' + h * c') + a * (h * c' + h * h * c' + c)) =
        a * ((a * c' + a * h * c') + a * h * c' + a * (h * h * c' + c)) /\
        a * (a * c' + a * h * c') + a * (a * h * c' + a * (h * h * c' + c)) =
        a * (a * (c' + h * c') + a * (h * c' + h * h * c' + c)) by CONV_TAC REAL_SOS;
  end;
qed by SOLOVAY_VECTOR_TAC, sufficient;
|miz}));;

(*** Takes a few minutes but does work

let EXAMPLE_3 = prove
 (`!x y:real^N. norm (x + y) <= norm x + norm y`,
  SOLOVAY_VECTOR_TAC THEN CONV_TAC REAL_SOS);;

****)

let EXAMPLE_4 = Miz3_inline.prove
 (`!x y z. x dot (y + z) = (x dot y) + (x dot z)`,
  ("@binding:Examples/solovay.ml:342:4:EXAMPLE_4:0", {miz|!(x:real^?285380) y z. (x dot (y + z) = x dot y + x dot z) by SOLOVAY_VECTOR_TAC;
|miz}));;

let EXAMPLE_5 = Miz3_inline.prove
 (`!x y. (x dot x = &0) ==> (x dot y = &0)`,
  ("@binding:Examples/solovay.ml:346:4:EXAMPLE_5:0", {miz|!(x:real^?285400) y. (x dot x = &0 ==> x dot y = &0)
proof
  now [sufficient]
    let c h c' be real;
    thus &0 <= c' /\ &0 <= c /\ c' = &0 ==> h * c' = &0 by CONV_TAC REAL_SOS;
  end;
qed by SOLOVAY_VECTOR_TAC, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* This is NORM_INCREASES_ONLINE.                                            *)
(* ------------------------------------------------------------------------- *)

g `!a d:real^N.
    ~(d = vec 0) ==> norm (a + d) > norm a \/ norm (a - d) > norm a`;;

time e SOLOVAY_VECTOR_TAC;;

time e (CONV_TAC REAL_SOS);;

(* ------------------------------------------------------------------------- *)
(* DIST_INCREASES_ONLINE                                                     *)
(* ------------------------------------------------------------------------- *)

g `!b a d:real^N.
    ~(d = vec 0) ==> dist(a,b + d) > dist(a,b) \/ dist(a,b - d) > dist(a,b)`;;

time e SOLOVAY_VECTOR_TAC;;

time e (CONV_TAC REAL_SOS);;

(* ------------------------------------------------------------------------- *)
(* This one doesn't seem to work easily, but I think it does eventually.     *)
(* ------------------------------------------------------------------------- *)

(****
let EXAMPLE_6 = prove
 (`!a x. norm(a % x) = abs(a) * norm x`;;
  SOLOVAY_VECTOR_TAC THEN CONV_TAC REAL_SOS);;
 ****)

let EXAMPLE_7 = Miz3_inline.prove
 (`!x. abs(norm x) = norm x`,
   ("@binding:Examples/solovay.ml:382:4:EXAMPLE_7:0", {miz|!(x:real^?285560). (abs (norm x) = norm x)
proof
  now [sufficient]
    let c x' be real;
    thus &0 <= c /\ &0 <= x' /\ x' pow 2 = c ==> abs x' = x' by CONV_TAC REAL_SOS;
  end;
qed by SOLOVAY_VECTOR_TAC, sufficient;
|miz}));;

(*** But this is (at least) really slow

let EXAMPLE_8 = prove
 (`!x y. abs(norm(x) - norm(y)) <= abs(norm(x - y))`,
  SOLOVAY_VECTOR_TAC THEN CONV_TAC REAL_SOS);;
****)

(* ------------------------------------------------------------------------- *)
(* One from separating hyperplanes with a richer structure.                  *)
(* ------------------------------------------------------------------------- *)

needs "Rqe/make.ml";;

let EXAMPLE_9 = Miz3_inline.prove
 (`!x:real^N y. x dot y > &0 ==> ?u. &0 < u /\ norm(u % y - x) < norm x`,
  ("@binding:Examples/solovay.ml:399:4:EXAMPLE_9:0", {miz|!(x:real^N) (y:real^N).
    (real_gt:real->real->bool) ((x:real^N) dot (y:real^N))
    ((real_of_num:num->real)0)
    ==> (?(u:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (u:real) /\
             (real_lt:real->real->bool)
             ((vector_norm:real^N->real)
             ((vector_sub:real^N->real^N->real^N)
              ((u:real) % (y:real^N))
             (x:real^N)))
             ((vector_norm:real^N->real) (x:real^N))) [1]
proof
  !(c:real) (h:real) (c':real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (c':real) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0) (c:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (h:real) (c':real))
      ==> (?(u:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (u:real) /\
               (real_lt:real->real->bool)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) (u:real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real) (u:real)
                 ((real_add:real->real->real)
                  ((real_mul:real->real->real) (h:real)
                  ((real_mul:real->real->real) (h:real) (c':real)))
                 (c:real)))
                ((real_mul:real->real->real) (h:real) (c':real))))
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) (u:real)
                ((real_mul:real->real->real) (h:real) (c':real)))
               (c':real)))
               (c':real)) [2]
  proof
    let c h c' be real;
    !(c':real) (h:real) (c:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (c':real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (c:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (h:real) (c':real))
    ==> (?(u:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
       (real_lt:real->real->bool)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) (u:real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) (u:real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (h:real)
          ((real_mul:real->real->real) (h:real) (c':real)))
         (c:real)))
        ((real_mul:real->real->real) (h:real) (c':real))))
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) (u:real)
        ((real_mul:real->real->real) (h:real) (c':real)))
       (c':real)))
       (c':real)) [3] by CONV_TAC REAL_QELIM_CONV;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (W (fun (asl, w) -> MAP_EVERY (fun v -> SPEC_TAC (v, v)) (frees w))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (SOLOVAY_VECTOR_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Even richer set of quantifier alternations.                               *)
(* ------------------------------------------------------------------------- *)

let EXAMPLE_10 = prove
 (`!x:real^N y.
        x dot y > &0
        ==> ?u. &0 < u /\
                !v. &0 < v /\ v <= u ==> norm(v % y - x) < norm x`,
  SOLOVAY_VECTOR_TAC THEN
  W(fun (asl,w) -> MAP_EVERY (fun v -> SPEC_TAC(v,v)) (frees w)) THEN
  CONV_TAC REAL_QELIM_CONV);;

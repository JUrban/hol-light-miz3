(* ========================================================================= *)
(* Geometric "without loss of generality" tactics to pick convenient coords. *)
(* ========================================================================= *)

needs "Multivariate/determinants.ml";;
needs "Multivariate/convex.ml";;

(* ------------------------------------------------------------------------- *)
(* Flyspeck definition of plane, and its invariance theorems.                *)
(* ------------------------------------------------------------------------- *)

let plane = new_definition
  `plane x = (?u v w. ~(collinear {u,v,w}) /\ x = affine hull {u,v,w})`;;

let PLANE_TRANSLATION_EQ = Miz3_inline.prove
 (`!a:real^N s. plane(IMAGE (\x. a + x) s) <=> plane s`,
  ("@binding:Multivariate/wlog.ml:15:4:PLANE_TRANSLATION_EQ:0", {miz|!(a:real^N) s. (plane (IMAGE (\x. a + x) s) <=> plane s) by (REWRITE_TAC [plane] THEN GEOM_TRANSLATE_TAC []);
|miz}));;

let PLANE_TRANSLATION = Miz3_inline.prove
 (`!a:real^N s. plane s ==> plane(IMAGE (\x. a + x) s)`,
  ("@binding:Multivariate/wlog.ml:19:4:PLANE_TRANSLATION:0", {miz|!(a:real^N) s. (plane s ==> plane (IMAGE (\x. a + x) s)) by REWRITE_TAC [PLANE_TRANSLATION_EQ];
|miz}));;

add_translation_invariants [PLANE_TRANSLATION_EQ];;

let PLANE_LINEAR_IMAGE_EQ = Miz3_inline.prove
 (`!f:real^M->real^N p.
        linear f /\ (!x y. f x = f y ==> x = y)
        ==> (plane(IMAGE f p) <=> plane p)`,
  ("@binding:Multivariate/wlog.ml:25:4:PLANE_LINEAR_IMAGE_EQ:0", {miz|!(f:real^M->real^N) p. (linear f /\ (forall x y. f x = f y ==> x = y)
==> (plane (IMAGE f p) <=> plane p))
proof
  let f be real^M->real^N;
  let p be real^M->bool;
  assume linear f /\ (forall x y. f x = f y ==> x = y) [hyp];
  exists y.
      ((exists u v w.
            ~collinear {u, v, w} /\ IMAGE f p = affine hull {u, v, w}) <=>
       y) /\
      (y <=>
       (exists u v w. ~collinear {u, v, w} /\ p = affine hull {u, v, w})) [sufficient2]
  proof
    take exists u.
        u IN IMAGE f (:real^M) /\
        (exists v.
             v IN IMAGE f (:real^M) /\
             (exists w.
                  w IN IMAGE f (:real^M) /\
                  ~collinear {u, v, w} /\
                  IMAGE f p = affine hull {u, v, w}));
    thus (exists u v w.
         ~collinear {u, v, w} /\ IMAGE f p = affine hull {u, v, w}) <=>
    (exists u.
         u IN IMAGE f (:real^M) /\
         (exists v.
              v IN IMAGE f (:real^M) /\
              (exists w.
                   w IN IMAGE f (:real^M) /\
                   ~collinear {u, v, w} /\
                   IMAGE f p = affine hull {u, v, w})))
    proof
      now [sufficient8]
        let u v w be real^N;
        thus ~collinear {u, v, w} /\ IMAGE f p = affine hull {u, v, w} <=>
        (exists x. u = f x) /\
        (exists x. v = f x) /\
        (exists x. w = f x) /\
        ~collinear {u, v, w} /\
        IMAGE f p = affine hull {u, v, w}
        proof
          now [forward]
            assume ~collinear {u, v, w} /\ IMAGE f p = affine hull {u, v, w} [hyp2];
            thus (exists x. u = f x) /\
            (exists x. v = f x) /\
            (exists x. w = f x) /\
            ~collinear {u, v, w} /\
            IMAGE f p = affine hull {u, v, w}
            proof
              {u, v, w} SUBSET IMAGE f p [first2] by ASM_REWRITE_TAC [HULL_SUBSET], hyp2;
              {u, v, w} SUBSET IMAGE f p
              ==> (exists x. u = f x) /\ (exists x. v = f x) /\ (exists x. w = f x) [second2] by SET_TAC [], hyp, hyp2;
              (exists x. u = f x) /\ (exists x. v = f x) /\ (exists x. w = f x) [sufficient9] by SUBGOAL_THEN (parse_term "{u,v,w} SUBSET IMAGE (f:real^M->real^N) p") MP_TAC, hyp, hyp2, first2, second2;
            qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient9;
          end;
          now [backward]
            assume (exists x. u = f x) /\
            (exists x. v = f x) /\
            (exists x. w = f x) /\
            ~collinear {u, v, w} /\
            IMAGE f p = affine hull {u, v, w} [hyp3];
            thus ~collinear {u, v, w} /\ IMAGE f p = affine hull {u, v, w} by ASM_REWRITE_TAC [], hyp3;
          end;
        qed by EQ_TAC, forward, backward;
      end;
      (exists u v w.
           ~collinear {u, v, w} /\ IMAGE f p = affine hull {u, v, w}) <=>
      (exists u v w.
           (exists x. u = f x) /\
           (exists x. v = f x) /\
           (exists x. w = f x) /\
           ~collinear {u, v, w} /\
           IMAGE f p = affine hull {u, v, w}) [sufficient7] by REPEAT (then_ AP_TERM_TAC ABS_TAC), hyp, sufficient8;
    qed by REWRITE_TAC [RIGHT_AND_EXISTS_THM; IN_IMAGE; IN_UNIV], sufficient7;
    thus (exists u.
         u IN IMAGE f (:real^M) /\
         (exists v.
              v IN IMAGE f (:real^M) /\
              (exists w.
                   w IN IMAGE f (:real^M) /\
                   ~collinear {u, v, w} /\
                   IMAGE f p = affine hull {u, v, w}))) <=>
    (exists u v w. ~collinear {u, v, w} /\ p = affine hull {u, v, w})
    proof
      now [sufficient6]
        let x x' x'' be real^M;
        thus ~collinear (IMAGE f {x, x', x''}) /\
        IMAGE f p = IMAGE f (affine hull {x, x', x''}) <=>
        ~collinear {x, x', x''} /\ p = affine hull {x, x', x''}
        proof
          ~collinear (IMAGE f {x, x', x''}) <=> ~collinear {x, x', x''} [first] by ASM_MESON_TAC [COLLINEAR_LINEAR_IMAGE_EQ], hyp;
          IMAGE f p = IMAGE f (affine hull {x, x', x''}) <=>
          p = affine hull {x, x', x''} [second] by ASM SET_TAC [], hyp;
        qed by BINOP_TAC, hyp, first, second;
      end;
      (exists x x' x''.
           ~collinear (IMAGE f {x, x', x''}) /\
           IMAGE f p = IMAGE f (affine hull {x, x', x''})) <=>
      (exists u v w. ~collinear {u, v, w} /\ p = affine hull {u, v, w}) [sufficient5] by REPEAT (then_ AP_TERM_TAC ABS_TAC), hyp, sufficient6;
      (exists x x' x''.
           ~collinear (IMAGE f {x, x', x''}) /\
           IMAGE f p = affine hull IMAGE f {x, x', x''}) <=>
      (exists u v w. ~collinear {u, v, w} /\ p = affine hull {u, v, w}) [sufficient4] by ASM_SIMP_TAC [AFFINE_HULL_LINEAR_IMAGE], hyp, sufficient5;
      (exists x x' x''.
           ~collinear {f x, f x', f x''} /\
           IMAGE f p = affine hull {f x, f x', f x''}) <=>
      (exists u v w. ~collinear {u, v, w} /\ p = affine hull {u, v, w}) [sufficient3] by REWRITE_TAC [SET_RULE (parse_term "{f a,f b,f c} = IMAGE f {a,b,c}")], sufficient4;
    qed by REWRITE_TAC [EXISTS_IN_IMAGE; IN_UNIV], sufficient3;
  end;
  (exists u v w.
       ~collinear {u, v, w} /\ IMAGE f p = affine hull {u, v, w}) <=>
  (exists u v w. ~collinear {u, v, w} /\ p = affine hull {u, v, w}) [sufficient] by MATCH_MP_TAC EQ_TRANS, sufficient2;
qed by REWRITE_TAC [plane], sufficient;
|miz}));;

let PLANE_LINEAR_IMAGE = Miz3_inline.prove
 (`!f:real^M->real^N p.
        linear f /\ plane p /\ (!x y. f x = f y ==> x = y)
        ==> plane(IMAGE f p)`,
  ("@binding:Multivariate/wlog.ml:47:4:PLANE_LINEAR_IMAGE:0", {miz|!(f:real^M->real^N) p. (linear f /\ plane p /\ (forall x y. f x = f y ==> x = y)
==> plane (IMAGE f p)) by MESON_TAC [PLANE_LINEAR_IMAGE_EQ];
|miz}));;

add_linear_invariants [PLANE_LINEAR_IMAGE_EQ];;

(* ------------------------------------------------------------------------- *)
(* Rotating and translating so a given plane in R^3 becomes {x | x$3 = &0}.  *)
(* ------------------------------------------------------------------------- *)

let ROTATION_PLANE_HORIZONTAL = Miz3_inline.prove
 (`!s. plane s
       ==>  ?a f. orthogonal_transformation f /\ det(matrix f) = &1 /\
                  IMAGE f (IMAGE (\x. a + x) s) = {z:real^3 | z$3 = &0}`,
  ("@binding:Multivariate/wlog.ml:59:4:ROTATION_PLANE_HORIZONTAL:0", {miz|!(s:real^3->bool). (plane s
==> (exists a f.
         orthogonal_transformation f /\
         det (matrix f) = &1 /\
         IMAGE f (IMAGE (\x. a + x) s) = {z | z$3 = &0}))
proof
  let s be real^3->bool;
  assume plane s [hyp];
  now [sufficient3]
    let a b c be real^3;
    thus ~collinear {a, b, c} /\ s = affine hull {a, b, c}
    ==> (exists a f.
             orthogonal_transformation f /\
             det (matrix f) = &1 /\
             IMAGE f (IMAGE (\x. a + x) s) = {z | z$3 = &0})
    proof
      now [sufficient4]
        assume ~(a = b) [hyp2];
        assume ~(a = c) [hyp3];
        assume ~(b = c) [hyp4];
        thus ~collinear {a, b, c} /\ s = affine hull {a, b, c}
        ==> (exists a f.
                 orthogonal_transformation f /\
                 det (matrix f) = &1 /\
                 IMAGE f (IMAGE (\x. a + x) s) = {z | z$3 = &0})
        proof
          now [sufficient5]
            assume ~collinear {a, b, c} [hyp5];
            thus exists a' f.
                orthogonal_transformation f /\
                det (matrix f) = &1 /\
                IMAGE f (IMAGE (\x. a' + x) (affine hull {a, b, c})) =
                {z | z$3 = &0}
            proof
              exists a' f.
                  orthogonal_transformation f /\
                  det (matrix f) = &1 /\
                  IMAGE f
                  (IMAGE (\x. a' + x)
                  {a + v' | v' | v' IN span {x - a | x = b \/ x = c}}) =
                  {z | z$3 = &0} [sufficient6]
              proof
                take --a;
                dim (span {b - a, c - a}) < 3 [first]
                proof
                  exists n. dim (span {b - a, c - a}) <= n /\ n < 3 [sufficient12]
                  proof
                    take CARD {b - a, c - a};
                    CARD {b - a, c - a} < 3 [sufficient13] by (SIMP_TAC [CARD_CLAUSES; FINITE_RULES] THEN ARITH_TAC), hyp, hyp2, hyp3, hyp4, hyp5;
                  qed by SIMP_TAC [DIM_SPAN; DIM_LE_CARD; FINITE_RULES], hyp, hyp2, hyp3, hyp4, hyp5, sufficient13;
                qed by MATCH_MP_TAC LET_TRANS, sufficient12;
                (exists f.
                     orthogonal_transformation f /\
                     det (matrix f) = &1 /\
                     IMAGE f (span {b - a, c - a}) SUBSET {z | z$3 = &0})
                ==> (exists f.
                         orthogonal_transformation f /\
                         det (matrix f) = &1 /\
                         IMAGE f (span {b - a, c - a}) = {z | z$3 = &0}) [second]
                proof
                  forall f.
                      orthogonal_transformation f /\
                      det (matrix f) = &1 /\
                      IMAGE f (span {b - a, c - a}) SUBSET {z | z$3 = &0}
                      ==> orthogonal_transformation f /\
                          det (matrix f) = &1 /\
                          IMAGE f (span {b - a, c - a}) = {z | z$3 = &0} [sufficient14]
                  proof
                    let f be real^3->real^3;
                    assume orthogonal_transformation f /\
                    det (matrix f) = &1 /\
                    IMAGE f (span {b - a, c - a}) SUBSET {z | z$3 = &0} [hyp6];
                    orthogonal_transformation f [part] by MESON_TAC, hyp6;
                    det (matrix f) = &1 [part2] by MESON_TAC, hyp6;
                    IMAGE f (span {b - a, c - a}) SUBSET {z | z$3 = &0} [part3] by MESON_TAC, hyp6;
                    linear f [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP ORTHOGONAL_TRANSFORMATION_LINEAR)) THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3;
                    IMAGE f {b - a, c - a} SUBSET {z | z$3 = &0} /\
                    (dim :(real^3->bool)->num) {z | z$3 = &0} <=
                    (dim :(real^3->bool)->num) (IMAGE f {b - a, c - a}) [sufficient18]
                    proof
                      thus IMAGE f {b - a, c - a} SUBSET {z | z$3 = &0} by ASM_MESON_TAC [IMAGE_SUBSET; SPAN_INC; SUBSET_TRANS], hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, fact;
                      thus (dim :(real^3->bool)->num) {z | z$3 = &0} <=
                      (dim :(real^3->bool)->num) (IMAGE f {b - a, c - a})
                      proof
                        exists n.
                            (dim :(real^3->bool)->num) {z | z$3 = &0} <= n /\
                            n <= (dim :(real^3->bool)->num) (IMAGE f {b - a, c - a}) [sufficient19]
                        proof
                          take 2;
                          thus (dim :(real^3->bool)->num) {z | z$3 = &0} <= 2
                          proof
                            ((vector :(real)list->real^3) [&0; &0; &1]$3 = &0 <=>
                             (vector :(real)list->real^3) [&0; &0; &1] IN (:real^3))
                            ==> false [sufficient37] by (REWRITE_TAC [IN_UNIV; VECTOR_3] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, fact;
                            ~(forall x. x$3 = &0 <=> x IN (:real^3)) [sufficient36] by DISCH_THEN ((o) MP_TAC (SPEC `vector[&0;&0;&1]:real^3`)), hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, fact, sufficient37;
                            ~({z | z$3 = &0} = span (:real^3)) [sufficient35] by REWRITE_TAC [EXTENSION; SPAN_UNIV; IN_ELIM_THM], sufficient36;
                            ~({z | z$3 = &0} = span (:real^3)) /\
                            (~((dim :(real^3->bool)->num) {z | z$3 = &0} <= 2)
                             ==> 3 <= (dim :(real^3->bool)->num) {z | z$3 = &0}) [sufficient34] by REWRITE_TAC [ARITH_RULE `~(x <= 2) <=> 3 <= x`], sufficient35;
                            (3 <= (dim :(real^3->bool)->num) {z | z$3 = &0}
                             ==> {z | z$3 = &0} = span (:real^3))
                            ==> (dim :(real^3->bool)->num) {z | z$3 = &0} <= 2 [sufficient33] by MATCH_MP_TAC (TAUT `~r /\ (~p ==> q) ==> (q ==> r) ==> p`), sufficient34;
                            ({z | z$3 = &0} SUBSET (:real^3) /\
                             (dim :(real^3->bool)->num) (:real^3) <=
                             (dim :(real^3->bool)->num) {z | z$3 = &0}
                             ==> span {z | z$3 = &0} = span (:real^3))
                            ==> (dim :(real^3->bool)->num) {z | z$3 = &0} <= 2 [sufficient32] by exec_tactic "let lemma =\n  prove\n    ((parse_term \"span {z:real^3 | z$3 = &0} = {z:real^3 | z$3 = &0}\"),\n      (then_\n         (then_ (REWRITE_TAC [SPAN_EQ_SELF; subspace; IN_ELIM_THM])\n            (SIMP_TAC\n               [VECTOR_ADD_COMPONENT;\n               VECTOR_MUL_COMPONENT;\n               VEC_COMPONENT;\n               DIMINDEX_3;\n               ARITH])) REAL_ARITH_TAC)) in\nREWRITE_TAC [SUBSET_UNIV; DIM_UNIV; DIMINDEX_3; lemma]", hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, fact, sufficient33;
                          qed by MP_TAC
                            (ISPECL [`{z:real^3 | z$3 = &0}`; `(:real^3)`]
                               DIM_EQ_SPAN), hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, fact, sufficient32;
                          thus 2 <= dim (IMAGE f {b - a, c - a})
                          proof
                            exists n. 2 <= n /\ n <= dim (IMAGE f {b - a, c - a}) [sufficient20]
                            proof
                              take dim {b - a, c - a};
                              thus 2 <= dim {b - a, c - a}
                              proof
                                (exists k. b - a - k % (c - a) = vec 0) \/
                                (exists k. c - a - k % (b - a) = vec 0)
                                ==> collinear {vec 0, b - a, c - a} [sufficient31] by (ONCE_REWRITE_TAC [VECTOR_SUB_EQ] THEN MESON_TAC [COLLINEAR_LEMMA; INSERT_AC]), hyp, hyp2, hyp3, hyp4, part, part2, part3, fact;
                                b - a IN span {c - a} \/ c - a IN span {b - a}
                                ==> collinear {vec 0, b - a, c - a} [sufficient30] by REWRITE_TAC [SPAN_BREAKDOWN_EQ; SPAN_EMPTY; IN_SING], sufficient31;
                                b - a IN span ({b - a, c - a} DELETE (b - a)) \/
                                c - a IN span ({b - a, c - a} DELETE (c - a))
                                ==> collinear {vec 0, b - a, c - a} [sufficient29] by ASM_SIMP_TAC
                                  [SET_RULE `~(a = b) ==> {a,b} DELETE b = {a}`;
                                  SET_RULE `~(a = b) ==> {a,b} DELETE a = {b}`;
                                  VECTOR_ARITH `b - a:real^3 = c - a <=> b = c`], hyp, hyp2, hyp3, hyp4, part, part2, part3, fact, sufficient30;
                                (exists a'.
                                     a' = b - a /\ a' IN span ({b - a, c - a} DELETE a') \/
                                     a' = c - a /\ a' IN span ({b - a, c - a} DELETE a'))
                                ==> collinear {vec 0, b - a, c - a} [sufficient28] by REWRITE_TAC [EXISTS_OR_THM; UNWIND_THM2], sufficient29;
                                (exists a'.
                                     a' IN {b - a, c - a} /\ a' IN span ({b - a, c - a} DELETE a'))
                                ==> collinear {vec 0, b - a, c - a} [sufficient27] by REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; RIGHT_OR_DISTRIB], sufficient28;
                                ~collinear {vec 0, b - a, c - a} ==> independent {b - a, c - a} [sufficient26] by REWRITE_TAC [independent; CONTRAPOS_THM; dependent], sufficient27;
                                ~collinear {b, a, c} ==> independent {b - a, c - a} [sufficient25] by ONCE_REWRITE_TAC [COLLINEAR_3], sufficient26;
                                independent {b - a, c - a} [sufficient24] by FIRST_X_ASSUM
                                  ((o) MP_TAC
                                     (GEN_REWRITE_RULE ((o) RAND_CONV RAND_CONV)
                                        [SET_RULE `{a,b,c} = {b,a,c}`])), hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, fact, sufficient25;
                                (independent {b - a, c - a} ==> 2 <= dim {b - a, c - a})
                                ==> 2 <= dim {b - a, c - a} [sufficient23] by DISCH_THEN MATCH_MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, fact, sufficient24;
                                (independent {b - a, c - a}
                                 ==> (if b - a = c - a then SUC 0 else SUC (SUC 0)) <=
                                     dim {b - a, c - a})
                                ==> 2 <= dim {b - a, c - a} [sufficient22] by ASM_REWRITE_TAC
                                  [VECTOR_ARITH `b - a:real^3 = c - a <=> b = c`; ARITH], hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, fact, sufficient23;
                                (independent {b - a, c - a}
                                 ==> FINITE {b - a, c - a} /\ CARD {b - a, c - a} <= dim {b - a, c - a})
                                ==> 2 <= dim {b - a, c - a} [sufficient21] by SIMP_TAC [CARD_CLAUSES; FINITE_RULES; IN_SING; NOT_IN_EMPTY], hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, fact, sufficient22;
                              qed by MP_TAC (ISPEC `{b - a:real^3,c - a}` INDEPENDENT_BOUND_GENERAL), hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, fact, sufficient21;
                              thus dim {b - a, c - a} <= dim (IMAGE f {b - a, c - a}) by ASM_MESON_TAC
                                [LE_REFL; DIM_INJECTIVE_LINEAR_IMAGE; ORTHOGONAL_TRANSFORMATION_INJECTIVE], hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, fact;
                            end;
                          qed by MATCH_MP_TAC LE_TRANS, sufficient20;
                        end;
                      qed by MATCH_MP_TAC LE_TRANS, sufficient19;
                    end;
                    span (IMAGE f {b - a, c - a}) = span {z | z$3 = &0} [sufficient17] by MATCH_MP_TAC DIM_EQ_SPAN, sufficient18;
                    span (IMAGE f {b - a, c - a}) = {z | z$3 = &0} [sufficient16] by exec_tactic "let lemma =\n  prove\n    ((parse_term \"span {z:real^3 | z$3 = &0} = {z:real^3 | z$3 = &0}\"),\n      (then_\n         (then_ (REWRITE_TAC [SPAN_EQ_SELF; subspace; IN_ELIM_THM])\n            (SIMP_TAC\n               [VECTOR_ADD_COMPONENT;\n               VECTOR_MUL_COMPONENT;\n               VEC_COMPONENT;\n               DIMINDEX_3;\n               ARITH])) REAL_ARITH_TAC)) in\nGEN_REWRITE_TAC RAND_CONV [GSYM lemma]", hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, fact, sufficient17;
                    IMAGE f (span {b - a, c - a}) = {z | z$3 = &0} [sufficient15] by ASM_SIMP_TAC [GSYM SPAN_LINEAR_IMAGE], hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, fact, sufficient16;
                  qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, sufficient15;
                qed by MATCH_MP_TAC MONO_EXISTS, sufficient14;
                (dim (span {b - a, c - a}) < 3
                 ==> (exists f.
                          orthogonal_transformation f /\
                          det (matrix f) = &1 /\
                          IMAGE f (span {b - a, c - a}) SUBSET {z | z$3 = &0}))
                ==> (exists f.
                         orthogonal_transformation f /\
                         det (matrix f) = &1 /\
                         IMAGE f (span {b - a, c - a}) = {z | z$3 = &0}) [sufficient11] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, first, second;
                (dim (span {b - a, c - a}) < dimindex (:3)
                 ==> (exists f.
                          orthogonal_transformation f /\
                          det (matrix f) = &1 /\
                          IMAGE f (span {b - a, c - a}) SUBSET
                          {z | z$dimindex (:3) = &0}))
                ==> (exists f.
                         orthogonal_transformation f /\
                         det (matrix f) = &1 /\
                         IMAGE f (span {b - a, c - a}) = {z | z$3 = &0}) [sufficient10] by REWRITE_TAC [DIMINDEX_3], sufficient11;
                exists f.
                    orthogonal_transformation f /\
                    det (matrix f) = &1 /\
                    IMAGE f (span {b - a, c - a}) = {z | z$3 = &0} [sufficient9] by MP_TAC
                  (ISPEC `span{b - a:real^3,c - a}` ROTATION_LOWDIM_HORIZONTAL), hyp, hyp2, hyp3, hyp4, hyp5, sufficient10;
                exists f.
                    orthogonal_transformation f /\
                    det (matrix f) = &1 /\
                    IMAGE f (span {x - a | x = b \/ x = c}) = {z | z$3 = &0} [sufficient8] by REWRITE_TAC
                  [SET_RULE `{x - a:real^x | x = b \/ x = c} = {b - a,c - a}`], sufficient9;
                exists f.
                    orthogonal_transformation f /\
                    det (matrix f) = &1 /\
                    IMAGE f (IMAGE (\v. --a + a + v) (span {x - a | x = b \/ x = c})) =
                    {z | z$3 = &0} [sufficient7] by REWRITE_TAC [VECTOR_ARITH `--a + a + x:real^3 = x`; IMAGE_ID], sufficient8;
              qed by REWRITE_TAC
                [SET_RULE
                   `IMAGE (\x:real^3. --a + x) {a + x | x | x IN s} =
                                      IMAGE (\x. --a + a + x) s`], sufficient7;
            qed by ASM_SIMP_TAC [AFFINE_HULL_INSERT_SPAN; IN_INSERT; NOT_IN_EMPTY], hyp, hyp2, hyp3, hyp4, hyp5, sufficient6;
          end;
        qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC), hyp, hyp2, hyp3, hyp4, sufficient5;
      end;
    qed by MAP_EVERY
      (fun t ->
         thenl_ (ASM_CASES_TAC t)
           [ASM_REWRITE_TAC [COLLINEAR_2; INSERT_AC]; ALL_TAC])
      [`a:real^3 = b`;
      `a:real^3 = c`;
      `b:real^3 = c`], hyp, sufficient4;
  end;
  forall u v w.
      ~collinear {u, v, w} /\ s = affine hull {u, v, w}
      ==> (exists a f.
               orthogonal_transformation f /\
               det (matrix f) = &1 /\
               IMAGE f (IMAGE (\x. a + x) s) = {z | z$3 = &0}) [sufficient2] by MAP_EVERY X_GEN_TAC
    [`a:real^3`; `b:real^3`; `c:real^3`], hyp, sufficient3;
  (exists u v w. ~collinear {u, v, w} /\ s = affine hull {u, v, w})
  ==> (exists a f.
           orthogonal_transformation f /\
           det (matrix f) = &1 /\
           IMAGE f (IMAGE (\x. a + x) s) = {z | z$3 = &0}) [sufficient] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient2;
qed by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [plane])), hyp, sufficient;
|miz}));;

let ROTATION_HORIZONTAL_PLANE = Miz3_inline.prove
 (`!p. plane p
       ==>  ?a f. orthogonal_transformation f /\ det(matrix f) = &1 /\
                  IMAGE (\x. a + x) (IMAGE f {z:real^3 | z$3 = &0}) = p`,
  ("@binding:Multivariate/wlog.ml:127:4:ROTATION_HORIZONTAL_PLANE:0", {miz|!(p:real^3->bool). (plane p
==> (exists a f.
         orthogonal_transformation f /\
         det (matrix f) = &1 /\
         IMAGE (\x. a + x) (IMAGE f {z | z$3 = &0}) = p))
proof
  let p be real^3->bool;
  assume plane p [hyp];
  exists a f.
      orthogonal_transformation f /\
      det (matrix f) = &1 /\
      IMAGE f (IMAGE (\x. a + x) p) = {z | z$3 = &0} [fact] by MATCH_MP ROTATION_PLANE_HORIZONTAL, hyp;
  now [sufficient2]
    let a be real^3;
    let f be real^3->real^3;
    assume orthogonal_transformation f [hyp2];
    assume det (matrix f) = &1 [hyp3];
    assume IMAGE f (IMAGE (\x. a + x) p) = {z | z$3 = &0} [hyp4];
    thus exists a f.
        orthogonal_transformation f /\
        det (matrix f) = &1 /\
        IMAGE (\x. a + x) (IMAGE f {z | z$3 = &0}) = p
    proof
      now [sufficient3]
        let g be real^3->real^3;
        assume orthogonal_transformation g [hyp5];
        assume forall x. g (f x) = x [hyp6];
        assume forall y. f (g y) = y [hyp7];
        thus exists a f.
            orthogonal_transformation f /\
            det (matrix f) = &1 /\
            IMAGE (\x. a + x) (IMAGE f {z | z$3 = &0}) = p
        proof
          exists f. f * det (matrix g) = &1 /\ f = &1 [sufficient7]
          proof
            take det (matrix f);
            det (matrix f ** matrix g) = &1 /\ det (matrix f) = &1 [sufficient8] by (ASM_SIMP_TAC [GSYM MATRIX_COMPOSE; ORTHOGONAL_TRANSFORMATION_LINEAR] THEN ASM_REWRITE_TAC [o_DEF; MATRIX_ID; DET_I]), hyp2, hyp3, hyp5, hyp6, hyp7;
          qed by REWRITE_TAC [GSYM DET_MUL], sufficient8;
          det (matrix g) = &1 [sufficient6] by MATCH_MP_TAC (REAL_RING `!f. f * g = &1 /\ f = &1 ==> g = &1`), sufficient7;
          orthogonal_transformation g /\
          det (matrix g) = &1 /\
          IMAGE (\x. --a + x) (IMAGE g (IMAGE f (IMAGE (\x. a + x) p))) = p [sufficient5] by ASM_REWRITE_TAC
            [GSYM IMAGE_o;
            o_DEF;
            IMAGE_ID;
            VECTOR_ARITH `--a + a + x:real^3 = x`], hyp2, hyp3, hyp5, hyp6, hyp7, sufficient6;
          orthogonal_transformation g /\
          det (matrix g) = &1 /\
          IMAGE (\x. --a + x) (IMAGE g {z | z$3 = &0}) = p [sufficient4] by FIRST_X_ASSUM ((o) SUBST1_TAC SYM), hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient5;
        qed by MAP_EVERY EXISTS_TAC [`--a:real^3`; `g:real^3->real^3`], hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient4;
      end;
    qed by FIRST_ASSUM
      ((o) (X_CHOOSE_THEN `g:real^3->real^3` STRIP_ASSUME_TAC)
         (MATCH_MP ORTHOGONAL_TRANSFORMATION_INVERSE)), hyp2, hyp3, hyp4, sufficient3;
  end;
  (exists a f.
       orthogonal_transformation f /\
       det (matrix f) = &1 /\
       IMAGE f (IMAGE (\x. a + x) p) = {z | z$3 = &0})
  ==> (exists a f.
           orthogonal_transformation f /\
           det (matrix f) = &1 /\
           IMAGE (\x. a + x) (IMAGE f {z | z$3 = &0}) = p) [sufficient] by DISCH_THEN
    (X_CHOOSE_THEN `a:real^3`
       (X_CHOOSE_THEN `f:real^3->real^3` STRIP_ASSUME_TAC)), sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Apply plane rotation to a goal.                                           *)
(* ------------------------------------------------------------------------- *)

let GEOM_HORIZONTAL_PLANE_RULE =
  let ifn = MATCH_MP
   (TAUT `(p ==> (x <=> x')) /\ (~p ==> (x <=> T)) ==> (x' ==> x)`)
  and pth = Miz3_inline.prove
   (`!a f. orthogonal_transformation (f:real^N->real^N)
           ==> ((!P. (!x. P x) <=> (!x. P (a + f x))) /\
                (!P. (?x. P x) <=> (?x. P (a + f x))) /\
                (!Q. (!s. Q s) <=> (!s. Q (IMAGE (\x. a + x) (IMAGE f s)))) /\
                (!Q. (?s. Q s) <=> (?s. Q (IMAGE (\x. a + x) (IMAGE f s))))) /\
               (!P. {x | P x} =
                    IMAGE (\x. a + x) (IMAGE f {x | P(a + f x)}))`,
    ("@binding:Multivariate/wlog.ml:154:12:__miz3_local_7471:0", {miz|!(a:real^N) f. (orthogonal_transformation f
==> ((forall P. (forall x. P x) <=> (forall x. P (a + f x))) /\
     (forall P. (exists x. P x) <=> (exists x. P (a + f x))) /\
     (forall Q.
          (forall s. Q s) <=>
          (forall s. Q (IMAGE (\x. a + x) (IMAGE f s)))) /\
     (forall Q.
          (exists s. Q s) <=>
          (exists s. Q (IMAGE (\x. a + x) (IMAGE f s))))) /\
    (forall P.
         {x | P x} = IMAGE (\x. a + x) (IMAGE f {x | P (a + f x)})))
proof
  let a be real^N;
  let f be real^N->real^N;
  assume orthogonal_transformation f [hyp];
  forall y. exists x. a + f x = y [sufficient3] by ASM_MESON_TAC
    [ORTHOGONAL_TRANSFORMATION_SURJECTIVE;
    VECTOR_ARITH `a + (x - a:real^N) = x`], hyp;
  ((forall y. exists x. a + f x = y)
   ==> ((forall P. (forall x. P x) <=> (forall x. P (a + f x))) /\
        (forall P. (exists x. P x) <=> (exists x. P (a + f x))) /\
        (forall Q.
             (forall s. Q s) <=>
             (forall s. Q (IMAGE (\x. a + x) (IMAGE f s)))) /\
        (forall Q.
             (exists s. Q s) <=>
             (exists s. Q (IMAGE (\x. a + x) (IMAGE f s))))) /\
       (forall P.
            {x | P x} = IMAGE (\x. a + x) (IMAGE f {x | P (a + f x)})))
  ==> ((forall P. (forall x. P x) <=> (forall x. P (a + f x))) /\
       (forall P. (exists x. P x) <=> (exists x. P (a + f x))) /\
       (forall Q.
            (forall s. Q s) <=>
            (forall s. Q (IMAGE (\x. a + x) (IMAGE f s)))) /\
       (forall Q.
            (exists s. Q s) <=>
            (exists s. Q (IMAGE (\x. a + x) (IMAGE f s))))) /\
      (forall P.
           {x | P x} = IMAGE (\x. a + x) (IMAGE f {x | P (a + f x)})) [sufficient2] by DISCH_THEN MATCH_MP_TAC, hyp, sufficient3;
  ((forall y. exists x. ((\x. a + x) o f) x = y)
   ==> ((forall P.
             (forall x. P x) <=> (forall x. P (((\x. a + x) o f) x))) /\
        (forall P.
             (exists x. P x) <=> (exists x. P (((\x. a + x) o f) x))) /\
        (forall Q.
             (forall s. Q s) <=>
             (forall s. Q (IMAGE ((\x. a + x) o f) s))) /\
        (forall Q.
             (exists s. Q s) <=>
             (exists s. Q (IMAGE ((\x. a + x) o f) s)))) /\
       (forall P.
            {x | P x} =
            IMAGE ((\x. a + x) o f) {x | P (((\x. a + x) o f) x)}))
  ==> ((forall P. (forall x. P x) <=> (forall x. P (a + f x))) /\
       (forall P. (exists x. P x) <=> (exists x. P (a + f x))) /\
       (forall Q.
            (forall s. Q s) <=>
            (forall s. Q (IMAGE (\x. a + x) (IMAGE f s)))) /\
       (forall Q.
            (exists s. Q s) <=>
            (exists s. Q (IMAGE (\x. a + x) (IMAGE f s))))) /\
      (forall P.
           {x | P x} = IMAGE (\x. a + x) (IMAGE f {x | P (a + f x)})) [sufficient] by REWRITE_TAC [o_THM; IMAGE_o], sufficient2;
qed by MP_TAC
  (ISPEC `(\x. a + x) o (f:real^N->real^N)`
     QUANTIFY_SURJECTION_THM), hyp, sufficient;
|miz}))
  and cth = Miz3_inline.prove
   (`!a f. {} = IMAGE (\x:real^3. a + x) (IMAGE f {})`,
    ("@binding:Multivariate/wlog.ml:168:12:__miz3_local_8225:0", {miz|!a (f:?904476->real^3). ({} = IMAGE (\x. a + x) (IMAGE f {})) by REWRITE_TAC [IMAGE_CLAUSES];
|miz}))
  and oth = Miz3_inline.prove
   (`!f:real^3->real^3.
        orthogonal_transformation f /\ det(matrix f) = &1
        ==> linear f /\
            (!x y. f x = f y ==> x = y) /\
            (!y. ?x. f x = y) /\
            (!x. norm(f x) = norm x) /\
            (2 <= dimindex(:3) ==> det(matrix f) = &1)`,
    ("@binding:Multivariate/wlog.ml:171:12:__miz3_local_8331:0", {miz|!(f:real^3->real^3). (orthogonal_transformation f /\ det (matrix f) = &1
==> linear f /\
    (forall x y. f x = f y ==> x = y) /\
    (forall y. exists x. f x = y) /\
    (forall x. norm (f x) = norm x) /\
    (2 <= dimindex (:3) ==> det (matrix f) = &1))
proof
  let f be real^3->real^3;
  assume orthogonal_transformation f /\ det (matrix f) = &1 [hyp];
  linear f [branch] by ASM_SIMP_TAC [ORTHOGONAL_TRANSFORMATION_LINEAR], hyp;
  forall x y. f x = f y ==> x = y [branch2] by ASM_MESON_TAC [ORTHOGONAL_TRANSFORMATION_INJECTIVE], hyp;
  forall y. exists x. f x = y [branch3] by ASM_MESON_TAC [ORTHOGONAL_TRANSFORMATION_SURJECTIVE], hyp;
  forall x. norm (f x) = norm x [branch4] by ASM_MESON_TAC [ORTHOGONAL_TRANSFORMATION], hyp;
  linear f /\
  (forall x y. f x = f y ==> x = y) /\
  (forall y. exists x. f x = y) /\
  (forall x. norm (f x) = norm x) [sufficient] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3, branch4;
qed by ASM_REWRITE_TAC [], hyp, sufficient;
|miz}))
  and fth = MESON[]
   `(!a f. q a f ==> (p <=> p' a f))
    ==> ((?a f. q a f) ==> (p <=> !a f. q a f ==> p' a f))` in
  fun tm ->
    let x,bod = dest_forall tm in
    let th1 = EXISTS_GENVAR_RULE
      (UNDISCH(ISPEC x ROTATION_HORIZONTAL_PLANE)) in
    let [a;f],tm1 = strip_exists(concl th1) in
    let [th_orth;th_det;th_im] = CONJUNCTS(ASSUME tm1) in
    let th2 = PROVE_HYP th_orth (UNDISCH(ISPECL [a;f] pth)) in
    let th3 = (EXPAND_QUANTS_CONV(ASSUME(concl th2)) THENC
               SUBS_CONV[GSYM th_im; ISPECL [a;f] cth]) bod in
    let th4 = PROVE_HYP th2 th3 in
    let th5 = TRANSLATION_INVARIANTS a in
    let th6 = GEN_REWRITE_RULE (RAND_CONV o REDEPTH_CONV)
                [ASSUME(concl th5)] th4 in
    let th7 = PROVE_HYP th5 th6 in
    let th8s = CONJUNCTS(MATCH_MP oth (CONJ th_orth th_det)) in
    let th9 = LINEAR_INVARIANTS f th8s in
    let th10 = GEN_REWRITE_RULE (RAND_CONV o REDEPTH_CONV) [th9] th7 in
    let th11 = if intersect (frees(concl th10)) [a;f] = []
               then PROVE_HYP th1 (itlist SIMPLE_CHOOSE [a;f] th10)
               else MP (MATCH_MP fth (GENL [a;f] (DISCH_ALL th10))) th1 in
    let th12 = REWRITE_CONV[ASSUME(mk_neg(hd(hyp th11)))] bod in
    let th13 = ifn(CONJ (DISCH_ALL th11) (DISCH_ALL th12)) in
    let th14 = MATCH_MP MONO_FORALL (GEN x th13) in
    GEN_REWRITE_RULE (TRY_CONV o LAND_CONV) [FORALL_SIMP] th14;;

let GEOM_HORIZONTAL_PLANE_TAC p =
  W(fun (asl,w) ->
        let avs,bod = strip_forall w
        and avs' = subtract (frees w) (freesl(map (concl o snd) asl)) in
        let avs,bod = strip_forall w in
        MAP_EVERY X_GEN_TAC avs THEN
        MAP_EVERY (fun t -> SPEC_TAC(t,t)) (rev(subtract (avs@avs') [p])) THEN
        SPEC_TAC(p,p) THEN
        W(MATCH_MP_TAC o GEOM_HORIZONTAL_PLANE_RULE o snd));;

(* ------------------------------------------------------------------------- *)
(* Injection from real^2 -> real^3 plane with zero last coordinate.          *)
(* ------------------------------------------------------------------------- *)

let pad2d3d = new_definition
 `(pad2d3d:real^2->real^3) x = lambda i. if i < 3 then x$i else &0`;;

let FORALL_PAD2D3D_THM = Miz3_inline.prove
 (`!P. (!y:real^3. y$3 = &0 ==> P y) <=> (!x. P(pad2d3d x))`,
  ("@binding:Multivariate/wlog.ml:229:4:FORALL_PAD2D3D_THM:0", {miz|forall P. (forall y. y$3 = &0 ==> P y) <=> (forall x. P (pad2d3d x))
proof
  let P be real^3->bool;
  now [forward]
    assume forall y. y$3 = &0 ==> P y [hyp];
    let x be real^2;
    thus P (pad2d3d x)
    proof
      pad2d3d x$3 = &0 [sufficient] by (REWRITE_TAC [pad2d3d] THEN SIMP_TAC [LAMBDA_BETA; DIMINDEX_3; ARITH; LT_REFL]);
    qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, sufficient;
  end;
  now [backward]
    assume forall x. P (pad2d3d x) [hyp2];
    let y be real^3;
    assume y$3 = &0 [hyp3];
    thus P y
    proof
      P (pad2d3d (lambda i. y$i)) [fact] by SPEC `(lambda i. (y:real^3)$i):real^2`, hyp2;
      forall i. 1 <= i /\ i <= 3 ==> (if i <= 2 then y$i else &0) = y$i [sufficient5] by (REWRITE_TAC [ARITH_RULE `i <= 3 <=> i <= 2 \/ i = 3`] THEN ASM_MESON_TAC []), hyp3;
      pad2d3d (lambda i. y$i) = y [sufficient4] by SIMP_TAC
        [CART_EQ;
        pad2d3d;
        DIMINDEX_3;
        ARITH;
        LAMBDA_BETA;
        DIMINDEX_2;
        ARITH_RULE `i < 3 <=> i <= 2`], hyp3, sufficient5;
      P (pad2d3d (lambda i. y$i)) <=> P y [sufficient3] by AP_TERM_TAC, sufficient4;
      P (pad2d3d (lambda i. y$i)) ==> P y [sufficient2] by MATCH_MP_TAC EQ_IMP, sufficient3;
    qed by MATCH_MP_TAC, sufficient2, fact;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let QUANTIFY_PAD2D3D_THM = Miz3_inline.prove
 (`(!P. (!y:real^3. y$3 = &0 ==> P y) <=> (!x. P(pad2d3d x))) /\
   (!P. (?y:real^3. y$3 = &0 /\ P y) <=> (?x. P(pad2d3d x)))`,
  ("@binding:Multivariate/wlog.ml:241:4:QUANTIFY_PAD2D3D_THM:0", {miz|(forall P. (forall y. y$3 = &0 ==> P y) <=> (forall x. P (pad2d3d x))) /\
(forall P. (exists y. y$3 = &0 /\ P y) <=> (exists x. P (pad2d3d x)))
proof
  (forall P. (forall y. y$3 = &0 ==> P y) <=> (forall x. P (pad2d3d x))) /\
  (forall P.
       ~(forall x. ~(x$3 = &0 /\ P x)) <=> ~(forall x. ~P (pad2d3d x))) [sufficient] by (REWRITE_TAC [GSYM FORALL_PAD2D3D_THM] THEN MESON_TAC []);
qed by REWRITE_TAC [MESON [] `(?y. P y) <=> ~(!x. ~P x)`], sufficient;
|miz}));;

let LINEAR_PAD2D3D = Miz3_inline.prove
 (`linear pad2d3d`,
  ("@binding:Multivariate/wlog.ml:247:4:LINEAR_PAD2D3D:0", {miz|linear pad2d3d
proof
  now [first]
    let x y be real^2;
    let i be num;
    assume 1 <= i [hyp];
    assume i <= 3 [hyp2];
    thus (if i < 3 then x$i + y$i else &0) =
    (if i < 3 then x$i else &0) + (if i < 3 then y$i else &0)
    proof
      now [sufficient3]
        assume ~(i < 3) [hyp3];
        thus &0 = &0 + &0 by REAL_ARITH_TAC, hyp, hyp2, hyp3;
      end;
    qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [])), hyp, hyp2, sufficient3;
  end;
  now [second]
    let c be real;
    let x be real^2;
    let i be num;
    assume 1 <= i [hyp4];
    assume i <= 3 [hyp5];
    thus (if i < 3 then c * x$i else &0) = c * (if i < 3 then x$i else &0)
    proof
      now [sufficient4]
        assume ~(i < 3) [hyp6];
        thus &0 = c * &0 by REAL_ARITH_TAC, hyp4, hyp5, hyp6;
      end;
    qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [])), hyp4, hyp5, sufficient4;
  end;
  (forall (x :real^2) (y :real^2) i.
       1 <= i /\ i <= 3
       ==> (if i < 3 then (x :real^2)$i + (y :real^2)$i else &0) =
           (if i < 3 then (x :real^2)$i else &0) +
           (if i < 3 then (y :real^2)$i else &0)) /\
  (forall c (x :real^2) i.
       1 <= i /\ i <= 3
       ==> (if i < 3 then c * (x :real^2)$i else &0) =
           c * (if i < 3 then (x :real^2)$i else &0)) [sufficient2] by REPEAT STRIP_TAC, first, second;
  (forall (x :real^2) y.
       (lambda i. if i < 3 then ((x :real^2) + y)$i else &0) =
       ((lambda i. if i < 3 then (x :real^2)$i else &0) :real^3) +
       (lambda i. if i < 3 then y$i else &0)) /\
  (forall c (x :real^2).
       (lambda i. if i < 3 then (c % (x :real^2))$i else &0) =
       c % ((lambda i. if i < 3 then (x :real^2)$i else &0) :real^3)) [sufficient] by SIMP_TAC
    [CART_EQ;
    VECTOR_ADD_COMPONENT;
    VECTOR_MUL_COMPONENT;
    LAMBDA_BETA;
    DIMINDEX_2;
    DIMINDEX_3;
    ARITH;
    ARITH_RULE `i < 3 ==> i <= 2`], sufficient2;
qed by REWRITE_TAC [linear; pad2d3d], sufficient;
|miz}));;

let INJECTIVE_PAD2D3D = Miz3_inline.prove
 (`!x y. pad2d3d x = pad2d3d y ==> x = y`,
  ("@binding:Multivariate/wlog.ml:256:4:INJECTIVE_PAD2D3D:0", {miz|forall x y. pad2d3d x = pad2d3d y ==> x = y
proof
  forall (x :real^2) (y :real^2).
      (forall i.
           1 <= i /\ i <= 3
           ==> (if i < 3 then (x :real^2)$i else &0) =
               (if i < 3 then (y :real^2)$i else &0))
      ==> (forall i. 1 <= i /\ i <= 2 ==> (x :real^2)$i = (y :real^2)$i) [sufficient] by (REWRITE_TAC [ARITH_RULE `i < 3 <=> i <= 2`] THEN MESON_TAC [ARITH_RULE `i <= 2 ==> i <= 3`]);
qed by SIMP_TAC [CART_EQ; pad2d3d; LAMBDA_BETA; DIMINDEX_3; DIMINDEX_2], sufficient;
|miz}));;

let NORM_PAD2D3D = Miz3_inline.prove
 (`!x. norm(pad2d3d x) = norm x`,
  ("@binding:Multivariate/wlog.ml:262:4:NORM_PAD2D3D:0", {miz|forall x. norm (pad2d3d x) = norm x by (SIMP_TAC
  [NORM_EQ;
  DOT_2;
  DOT_3;
  pad2d3d;
  LAMBDA_BETA;
  DIMINDEX_2;
  DIMINDEX_3;
  ARITH] THEN REAL_ARITH_TAC);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Apply 3D->2D conversion to a goal. Take care to preserve variable names.  *)
(* ------------------------------------------------------------------------- *)

let PAD2D3D_QUANTIFY_CONV =
  let gv = genvar `:real^2` in
  let pth = CONV_RULE (BINOP_CONV(BINDER_CONV(RAND_CONV(GEN_ALPHA_CONV gv))))
                      QUANTIFY_PAD2D3D_THM in
  let conv1 = GEN_REWRITE_CONV I [pth]
  and dest_quant tm = try dest_forall tm with Failure _ -> dest_exists tm in
  fun tm ->
    let th = conv1 tm in
    let name = fst(dest_var(fst(dest_quant tm))) in
    let ty = snd(dest_var(fst(dest_quant(rand(concl th))))) in
    CONV_RULE(RAND_CONV(GEN_ALPHA_CONV(mk_var(name,ty)))) th;;

let PAD2D3D_TAC =
  let pad2d3d_tm = `pad2d3d`
  and pths = [LINEAR_PAD2D3D; INJECTIVE_PAD2D3D; NORM_PAD2D3D]
  and cth = Miz3_inline.prove
   (`{} = IMAGE pad2d3d {} /\
     vec 0 = pad2d3d(vec 0)`,
    ("@binding:Multivariate/wlog.ml:287:12:__miz3_local_13558:0", {miz|{} = IMAGE pad2d3d {} /\ vec 0 = pad2d3d (vec 0) by (REWRITE_TAC [IMAGE_CLAUSES] THEN MESON_TAC [LINEAR_PAD2D3D; LINEAR_0]);
|miz})) in
  let lasttac =
    GEN_REWRITE_TAC REDEPTH_CONV [LINEAR_INVARIANTS pad2d3d_tm pths] in
  fun gl -> (GEN_REWRITE_TAC ONCE_DEPTH_CONV [cth] THEN
             CONV_TAC(DEPTH_CONV PAD2D3D_QUANTIFY_CONV) THEN
             lasttac) gl;;

(* ------------------------------------------------------------------------- *)
(* Rotating so a given line from the origin becomes the x-axis.              *)
(* ------------------------------------------------------------------------- *)

let ROTATION_HORIZONTAL_LINE = Miz3_inline.prove
 (`!a:real^N.
        ?b f. orthogonal_transformation f /\ det(matrix f) = &1 /\ f b = a /\
              (!k. 1 < k /\ k <= dimindex(:N) ==> b$k = &0)`,
  ("@binding:Multivariate/wlog.ml:301:4:ROTATION_HORIZONTAL_LINE:0", {miz|!(a:real^N). (exists b f.
    orthogonal_transformation f /\
    det (matrix f) = &1 /\
    f b = a /\
    (forall k. 1 < k /\ k <= dimindex (:N) ==> b$k = &0))
proof
  let a be real^N;
  cases;
  suppose dimindex (:N) = 1 [case_hyp];
    orthogonal_transformation (\(x :real^N). (x :real^N)) /\
    det (matrix (\(x :real^N). (x :real^N))) = &1 /\
    (\(x :real^N). (x :real^N)) a = a /\
    (forall k. 1 < k /\ k <= dimindex (:N) ==> a$k = &0) [sufficient] by ASM_SIMP_TAC [DET_I; MATRIX_ID; ORTHOGONAL_TRANSFORMATION_ID; LTE_ANTISYM], case_hyp;
  qed by MAP_EVERY EXISTS_TAC [`a:real^N`; `\x:real^N. x`], case_hyp, sufficient;
  suppose ~(dimindex (:N) = 1) [case_hyp2];
    take norm a % (basis :num->real^N) 1;
    ~(dimindex (:N) = 1) /\ 1 <= dimindex (:N) [sufficient7] by ASM_REWRITE_TAC [DIMINDEX_GE_1], case_hyp2;
    2 <= dimindex (:N) [sufficient6] by MATCH_MP_TAC (ARITH_RULE `~(n = 1) /\ 1 <= n ==> 2 <= n`), sufficient7;
    2 <= dimindex (:N) /\ abs (norm a) * &1 = norm a [sufficient5] by REWRITE_TAC [REAL_ABS_NORM; REAL_MUL_RID], sufficient6;
    2 <= dimindex (:N) /\
    (norm :real^N->real) ((norm :real^N->real) a % basis 1) =
    (norm :real^N->real) a [sufficient4] by SIMP_TAC [NORM_MUL; NORM_BASIS; LE_REFL; DIMINDEX_GE_1], case_hyp2, sufficient5;
    exists f.
        orthogonal_transformation f /\
        det (matrix f) = &1 /\
        f (norm a % basis 1) = a [sufficient3] by MATCH_MP_TAC ROTATION_EXISTS, sufficient4;
    exists f.
        orthogonal_transformation f /\
        det (matrix f) = &1 /\
        f (norm a % basis 1) = a /\
        (forall k.
             1 < k /\ k <= dimindex (:N)
             ==> norm a * (if k = 1 then &1 else &0) = &0) [sufficient2] by SIMP_TAC [ARITH_RULE `1 < k ==> ~(k = 1)`; REAL_MUL_RZERO], case_hyp2, sufficient3;
  qed by SIMP_TAC [VECTOR_MUL_COMPONENT; LT_IMP_LE; BASIS_COMPONENT], case_hyp2, sufficient2;
end;
|miz}));;

let GEOM_HORIZONTAL_LINE_RULE =
  let pth = Miz3_inline.prove
   (`!f. orthogonal_transformation (f:real^N->real^N)
         ==> (vec 0 = f(vec 0) /\ {} = IMAGE f {}) /\
             ((!P. (!x. P x) <=> (!x. P (f x))) /\
              (!P. (?x. P x) <=> (?x. P (f x))) /\
              (!Q. (!s. Q s) <=> (!s. Q (IMAGE f s))) /\
              (!Q. (?s. Q s) <=> (?s. Q (IMAGE f s)))) /\
             (!P. {x | P x} = IMAGE f {x | P(f x)})`,
    ("@binding:Multivariate/wlog.ml:318:12:__miz3_local_15050:0", {miz|!(f:real^N->real^N). (orthogonal_transformation f
==> (vec 0 = f (vec 0) /\ {} = IMAGE f {}) /\
    ((forall P. (forall x. P x) <=> (forall x. P (f x))) /\
     (forall P. (exists x. P x) <=> (exists x. P (f x))) /\
     (forall Q. (forall s. Q s) <=> (forall s. Q (IMAGE f s))) /\
     (forall Q. (exists s. Q s) <=> (exists s. Q (IMAGE f s)))) /\
    (forall P. {x | P x} = IMAGE f {x | P (f x)}))
proof
  let f be real^N->real^N;
  assume orthogonal_transformation f [hyp];
  vec 0 = f (vec 0) /\
  ((forall P. (forall x. P x) <=> (forall x. P (f x))) /\
   (forall P. (exists x. P x) <=> (exists x. P (f x))) /\
   (forall Q. (forall s. Q s) <=> (forall s. Q (IMAGE f s))) /\
   (forall Q. (exists s. Q s) <=> (exists s. Q (IMAGE f s)))) /\
  (forall P. {x | P x} = IMAGE f {x | P (f x)}) [sufficient]
  proof
    thus vec 0 = f (vec 0)
    proof
      linear f [fact] by MATCH_MP ORTHOGONAL_TRANSFORMATION_LINEAR, hyp;
      linear f ==> vec 0 = f (vec 0) [sufficient3] by MESON_TAC [LINEAR_0];
    qed by MATCH_MP_TAC, sufficient3, fact;
    thus ((forall P. (forall x. P x) <=> (forall x. P (f x))) /\
     (forall P. (exists x. P x) <=> (exists x. P (f x))) /\
     (forall Q. (forall s. Q s) <=> (forall s. Q (IMAGE f s))) /\
     (forall Q. (exists s. Q s) <=> (exists s. Q (IMAGE f s)))) /\
    (forall P. {x | P x} = IMAGE f {x | P (f x)})
    proof
      forall y. exists x. f x = y [sufficient2] by ASM_MESON_TAC [ORTHOGONAL_TRANSFORMATION_SURJECTIVE], hyp;
    qed by MATCH_MP_TAC QUANTIFY_SURJECTION_THM, sufficient2;
  end;
qed by REWRITE_TAC [IMAGE_CLAUSES], sufficient;
|miz}))
  and oth = Miz3_inline.prove
   (`!f:real^N->real^N.
        orthogonal_transformation f /\ det(matrix f) = &1
        ==> linear f /\
            (!x y. f x = f y ==> x = y) /\
            (!y. ?x. f x = y) /\
            (!x. norm(f x) = norm x) /\
            (2 <= dimindex(:N) ==> det(matrix f) = &1)`,
    ("@binding:Multivariate/wlog.ml:332:12:__miz3_local_15749:0", {miz|!(f:real^N->real^N). (orthogonal_transformation f /\ det (matrix f) = &1
==> linear f /\
    (forall x y. f x = f y ==> x = y) /\
    (forall y. exists x. f x = y) /\
    (forall x. norm (f x) = norm x) /\
    (2 <= dimindex (:N) ==> det (matrix f) = &1))
proof
  let f be real^N->real^N;
  assume orthogonal_transformation f /\ det (matrix f) = &1 [hyp];
  linear f [branch] by ASM_SIMP_TAC [ORTHOGONAL_TRANSFORMATION_LINEAR], hyp;
  forall x y. f x = f y ==> x = y [branch2] by ASM_MESON_TAC [ORTHOGONAL_TRANSFORMATION_INJECTIVE], hyp;
  forall y. exists x. f x = y [branch3] by ASM_MESON_TAC [ORTHOGONAL_TRANSFORMATION_SURJECTIVE], hyp;
  forall x. norm (f x) = norm x [branch4] by ASM_MESON_TAC [ORTHOGONAL_TRANSFORMATION], hyp;
  linear f /\
  (forall x y. f x = f y ==> x = y) /\
  (forall y. exists x. f x = y) /\
  (forall x. norm (f x) = norm x) [sufficient] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3, branch4;
qed by ASM_REWRITE_TAC [], hyp, sufficient;
|miz}))
    and sth = Miz3_inline.prove
   (`((!k. 1 < k /\ k <= dimindex(:2) ==> b$k = &0) <=> b$2 = &0) /\
     ((!k. 1 < k /\ k <= dimindex(:3) ==> b$k = &0) <=> b$2 = &0 /\ b$3 = &0)`,
    ("@binding:Multivariate/wlog.ml:345:14:__miz3_local_16345:0", {miz|parameter b be real^?905291;
((forall k. 1 < k /\ k <= dimindex (:2) ==> b$k = &0) <=> b$2 = &0) /\
((forall k. 1 < k /\ k <= dimindex (:3) ==> b$k = &0) <=>
 b$2 = &0 /\ b$3 = &0)
proof
  ((forall k. 1 < k /\ (k = 2 \/ ~(1 < k)) ==> b$k = &0) <=> b$2 = &0) /\
  ((forall k. 1 < k /\ (k = 3 \/ k = 2 \/ ~(1 < k)) ==> b$k = &0) <=>
   b$2 = &0 /\ b$3 = &0) [sufficient] by MESON_TAC [ARITH_RULE `1 < 2 /\ 1 < 3`];
qed by REWRITE_TAC
  [DIMINDEX_2;
  DIMINDEX_3;
  ARITH_RULE `k <= 3 <=> k = 3 \/ k <= 2`;
  ARITH_RULE `k <= 2 <=> k = 2 \/ ~(1 < k)`], sufficient;
|miz})) in
  let sfn = GEN_REWRITE_RULE ONCE_DEPTH_CONV [sth] in
  fun tm ->
    let x,bod = dest_forall tm in
    let th1 = EXISTS_GENVAR_RULE
     (sfn(ISPEC x ROTATION_HORIZONTAL_LINE)) in
    let [a;f],tm1 = strip_exists(concl th1) in
    let th_orth,th2 = CONJ_PAIR(ASSUME tm1) in
    let th_det,th2a = CONJ_PAIR th2 in
    let th_works,th_zero = CONJ_PAIR th2a in
    let thc,thq = CONJ_PAIR(PROVE_HYP th2 (UNDISCH(ISPEC f pth))) in
    let th3 = CONV_RULE(RAND_CONV(SUBS_CONV(GSYM th_works::CONJUNCTS thc)))
               (EXPAND_QUANTS_CONV(ASSUME(concl thq)) bod) in
    let th4 = PROVE_HYP thq th3 in
    let thps = CONJUNCTS(MATCH_MP oth (CONJ th_orth th_det)) in
    let th5 = LINEAR_INVARIANTS f thps in
    let th6 = PROVE_HYP th_orth
     (GEN_REWRITE_RULE (RAND_CONV o REDEPTH_CONV) [th5] th4) in
    let ntm = mk_forall(a,mk_imp(concl th_zero,rand(concl th6))) in
    let th7 = MP(SPEC a (ASSUME ntm)) th_zero in
    let th8 = DISCH ntm (EQ_MP (SYM th6) th7) in
    if intersect (frees(concl th8)) [a;f] = [] then
      let th9 = PROVE_HYP th1 (itlist SIMPLE_CHOOSE [a;f] th8) in
      let th10 = DISCH ntm (GEN x (UNDISCH th9)) in
      CONV_RULE(LAND_CONV (GEN_ALPHA_CONV x)) th10
    else
      let mtm = list_mk_forall([a;f],mk_imp(hd(hyp th8),rand(concl th6))) in
      let th9 = EQ_MP (SYM th6) (UNDISCH(SPECL [a;f] (ASSUME mtm))) in
      let th10 = itlist SIMPLE_CHOOSE [a;f] (DISCH mtm th9) in
      let th11 = GEN x (PROVE_HYP th1 th10) in
      MATCH_MP MONO_FORALL th11;;

let GEOM_HORIZONTAL_LINE_TAC l (asl,w as gl) =
  let avs,bod = strip_forall w
  and avs' = subtract (frees w) (freesl(map (concl o snd) asl)) in
  (MAP_EVERY X_GEN_TAC avs THEN
   MAP_EVERY (fun t -> SPEC_TAC(t,t)) (rev(subtract (avs@avs') [l])) THEN
   SPEC_TAC(l,l) THEN
   W(MATCH_MP_TAC o GEOM_HORIZONTAL_LINE_RULE o snd)) gl;;

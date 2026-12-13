(* ========================================================================= *)
(* The Sylvester-Gallai theorem.                                             *)
(* ========================================================================= *)

needs "Multivariate/convex.ml";;

(* ------------------------------------------------------------------------- *)
(* The main lemma that we reduce things to.                                  *)
(* ------------------------------------------------------------------------- *)

let SYLVESTER_GALLAI_LEMMA = Miz3_inline.prove
 (`!p q b c:real^2.
        between b (q,c) /\ ~(p IN affine hull {q,c}) /\
        orthogonal (p - q) (c - q) /\ ~(c = b) /\ ~(c = q)
        ==> ~(b IN affine hull {p,c}) /\
            ?x. x IN affine hull {p,c} /\ dist(b,x) < dist(p,q)`,
  ("@binding:Examples/sylvester_gallai.ml:11:4:SYLVESTER_GALLAI_LEMMA:0", {miz|!p q b c:real^2.
        between b (q,c) /\ ~(p IN affine hull {q,c}) /\
        orthogonal (p - q) (c - q) /\ ~(c = b) /\ ~(c = q)
        ==> ~(b IN affine hull {p,c}) /\
            ?x. x IN affine hull {p,c} /\ dist(b,x) < dist(p,q) by exec_tactic "GEOM_ORIGIN_TAC `q:real^2` THEN\n  GEOM_BASIS_MULTIPLE_TAC 1 `c:real^2` THEN\n  X_GEN_TAC `c:real` THEN\n  ASM_CASES_TAC `c = &0` THEN ASM_REWRITE_TAC[VECTOR_MUL_LZERO] THEN\n  ASM_REWRITE_TAC[REAL_LE_LT] THEN DISCH_TAC THEN\n  MAP_EVERY X_GEN_TAC [`pp:real^2`; `bb:real^2`] THEN\n  REWRITE_TAC[BETWEEN_IN_SEGMENT; SEGMENT_CONVEX_HULL] THEN\n  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN\n  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]\n        CONVEX_HULL_SUBSET_AFFINE_HULL)) THEN\n  SIMP_TAC[AFFINE_HULL_EQ_SPAN; HULL_INC; IN_INSERT; SPAN_INSERT_0] THEN\n  REWRITE_TAC[SPAN_SING; IN_ELIM_THM; IN_UNIV; VECTOR_MUL_ASSOC] THEN\n  DISCH_THEN(X_CHOOSE_THEN `bc:real` SUBST_ALL_TAC) THEN\n  ABBREV_TAC `b:real = bc * c` THEN\n  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN\n  REWRITE_TAC[VECTOR_SUB_RZERO; orthogonal; DOT_2] THEN\n  SIMP_TAC[VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN\n  REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_RID; REAL_ADD_RID] THEN\n  ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ; VECTOR_MUL_EQ_0] THEN\n  ASM_SIMP_TAC[VECTOR_MUL_RCANCEL; BASIS_NONZERO; DIMINDEX_2; ARITH] THEN\n  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV\n   [GSYM SEGMENT_CONVEX_HULL]) THEN\n  REWRITE_TAC[GSYM BETWEEN_IN_SEGMENT; between; DIST_0] THEN\n  REWRITE_TAC[dist; GSYM VECTOR_SUB_RDISTRIB; NORM_MUL] THEN\n  SIMP_TAC[NORM_BASIS; REAL_MUL_RID; DIMINDEX_2; ARITH] THEN\n  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH\n   `abs c = abs b + abs(b - c)\n    ==> &0 < c ==> &0 <= b /\\ (b < c \\/ b = c)`)) THEN\n  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN\n  SUBGOAL_THEN `?p. ~(p = &0) /\\ pp:real^2 = p % basis 2`\n   (CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))\n  THENL\n   [EXISTS_TAC `(pp:real^2)$2` THEN\n    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN\n    DISCH_THEN(MP_TAC o SPEC `&0`) THEN REWRITE_TAC[REAL_MUL_LZERO] THEN\n    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN\n    SIMP_TAC[VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN\n    ASM_REAL_ARITH_TAC;\n    ALL_TAC] THEN\n  REWRITE_TAC[AFFINE_HULL_2_ALT; EXISTS_IN_GSPEC; IN_UNIV; NORM_LT] THEN\n  CONJ_TAC THENL\n   [REWRITE_TAC[IN_ELIM_THM; CART_EQ; DIMINDEX_2; FORALL_2] THEN\n    REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT;\n                VECTOR_MUL_COMPONENT] THEN\n    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN\n    REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_ADD_LID] THEN\n    REWRITE_TAC[REAL_RING `&0 = p + u * (&0 - p) <=> p = &0 \\/ u = &1`] THEN\n    ONCE_REWRITE_TAC[CONJ_SYM] THEN ASM_REWRITE_TAC[UNWIND_THM2] THEN\n    ASM_REAL_ARITH_TAC;\n    ALL_TAC] THEN\n  REWRITE_TAC[VECTOR_ARITH\n   `b - (p + u % (c - p)):real^2 = (b - u % c) - (&1 - u) % p`] THEN\n  REWRITE_TAC[VECTOR_MUL_ASSOC; GSYM VECTOR_SUB_RDISTRIB] THEN\n  REWRITE_TAC[NORM_POS_LT; GSYM DOT_POS_LT] THEN\n  REWRITE_TAC[VECTOR_ARITH\n   `(a - b) dot (a - b) = a dot a + b dot b - &2 * a dot b`] THEN\n  REWRITE_TAC[DOT_LMUL; DOT_RMUL] THEN\n  SIMP_TAC[DOT_BASIS_BASIS; DIMINDEX_2; ARITH; REAL_MUL_RZERO] THEN\n  REWRITE_TAC[REAL_MUL_RID; REAL_SUB_RZERO] THEN\n  SUBGOAL_THEN `&0 < c pow 2 /\\ &0 < p pow 2` STRIP_ASSUME_TAC THENL\n   [REWRITE_TAC[REAL_ARITH `&0 < x <=> &0 <= x /\\ ~(x = &0)`] THEN\n    ASM_REWRITE_TAC[REAL_POW_2; REAL_LE_SQUARE; REAL_ENTIRE];\n    ALL_TAC] THEN\n  ASM_CASES_TAC `b = &0` THENL\n   [EXISTS_TAC `p pow 2 / (p pow 2 + c pow 2):real` THEN\n    ASM_REWRITE_TAC[REAL_ARITH\n     `(&0 - u * c) * (&0 - u * c) + ((&1 - u) * p) * ((&1 - u) * p) < p * p <=>\n      u * u * c pow 2 < u * (&2 - u) * p pow 2`] THEN\n    ASM_SIMP_TAC[REAL_LT_LMUL_EQ; REAL_LT_DIV; REAL_LT_ADD] THEN\n    SIMP_TAC[REAL_ARITH `u * c < (&2 - u) * p <=> u * (p + c) < &2 * p`] THEN\n    ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_LT_ADD] THEN\n    ASM_REAL_ARITH_TAC;\n    EXISTS_TAC `b:real / c` THEN\n    ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_SUB_REFL] THEN\n    REWRITE_TAC[REAL_ARITH\n     `&0 * &0 + (u * p) * (u * p) < p * p <=> &0 < (&1 - u * u) * p * p`] THEN\n    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[GSYM REAL_POW_2] THEN\n    REWRITE_TAC[REAL_SUB_LT] THEN MATCH_MP_TAC REAL_POW_1_LT THEN\n    SIMP_TAC[ARITH_EQ; REAL_SUB_LE; REAL_ARITH `&1 - x < &1 <=> &0 < x`] THEN\n    ASM_SIMP_TAC[ARITH_EQ; REAL_LT_RDIV_EQ; REAL_LE_LDIV_EQ] THEN\n    ASM_REAL_ARITH_TAC]";
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The following lemmas drive a case analysis to pick the right points.      *)
(* ------------------------------------------------------------------------- *)

let cases_quick = Miz3_inline.prove
 (`!q a b c:real^N.
        collinear {q,a,b,c} /\ between b (a,c)
        ==> between b (q,a) \/ between b (q,c)`,
  ("@binding:Examples/sylvester_gallai.ml:103:4:cases_quick:0", {miz|!(q:real^N) a b c. (collinear {q, a, b, c} /\ between b (a,c)
==> between b (q,a) \/ between b (q,c))
proof
  let q a b c be real^N;
  forall u v.
      {q, a, b, c} SUBSET affine hull {u, v}
      ==> between b (a,c)
      ==> between b (q,a) \/ between b (q,c) [sufficient2]
  proof
    let u v be real^N;
    forall v.
        &0 <= v
        ==> (forall a b (q :real^N) c.
                 {(q :real^N), a, b, c} SUBSET
                 affine hull {vec 0, v % basis 1}
                 ==> between b (a,c)
                 ==> between b ((q :real^N),a) \/ between b ((q :real^N),c)) [sufficient4]
    proof
      let v be real;
      assume &0 <= v [hyp];
      let a b q c be real^N;
      (exists u. q = u % v % basis 1) /\
      (exists u. a = u % v % basis 1) /\
      (exists u. b = u % v % basis 1) /\
      (exists u. c = u % v % basis 1)
      ==> between b (a,c)
      ==> between b (q,a) \/ between b (q,c) [sufficient7]
      proof
        assume (exists u. q = u % v % basis 1) /\
        (exists u. a = u % v % basis 1) /\
        (exists u. b = u % v % basis 1) /\
        (exists u. c = u % v % basis 1) [given];
        consider u such that q = u % v % basis 1 [given_fact] by MESON_TAC, given;
        consider u' such that a = u' % v % basis 1 [given_fact2] by MESON_TAC, given;
        consider u'' such that b = u'' % v % basis 1 [given_fact3] by MESON_TAC, given;
        consider u''' such that c = u''' % v % basis 1 [given_fact4] by MESON_TAC, given;
        abs (u' - u''') = abs (u' - u'') + abs (u'' - u''') \/ abs v = &0
        ==> (abs (u - u') = abs (u - u'') + abs (u'' - u') \/ abs v = &0) \/
            abs (u - u''') = abs (u - u'') + abs (u'' - u''') \/
            abs v = &0 [sufficient11]
        proof
          cases;
          suppose abs v = &0 [case_hyp];
          qed by ASM_REWRITE_TAC [], hyp, given_fact, given_fact2, given_fact3, given_fact4, case_hyp;
          suppose ~(abs v = &0) [case_hyp2];
          qed by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), hyp, given_fact, given_fact2, given_fact3, given_fact4, case_hyp2;
        end;
        abs (u' - u''') * abs v = (abs (u' - u'') + abs (u'' - u''')) * abs v
        ==> abs (u - u') * abs v = (abs (u - u'') + abs (u'' - u')) * abs v \/
            abs (u - u''') * abs v = (abs (u - u'') + abs (u'' - u''')) * abs v [sufficient10] by REWRITE_TAC [REAL_EQ_MUL_RCANCEL], sufficient11;
        abs (u' - u''') * abs v * &1 =
        abs (u' - u'') * abs v * &1 + abs (u'' - u''') * abs v * &1
        ==> abs (u - u') * abs v * &1 =
            abs (u - u'') * abs v * &1 + abs (u'' - u') * abs v * &1 \/
            abs (u - u''') * abs v * &1 =
            abs (u - u'') * abs v * &1 + abs (u'' - u''') * abs v * &1 [sufficient9] by REWRITE_TAC [REAL_MUL_RID; GSYM REAL_ADD_RDISTRIB], sufficient10;
        (norm :real^N->real) ((u' - u''') % v % basis 1) =
        (norm :real^N->real) ((u' - u'') % v % basis 1) +
        (norm :real^N->real) ((u'' - u''') % v % basis 1)
        ==> (norm :real^N->real) ((u - u') % v % basis 1) =
            (norm :real^N->real) ((u - u'') % v % basis 1) +
            (norm :real^N->real) ((u'' - u') % v % basis 1) \/
            (norm :real^N->real) ((u - u''') % v % basis 1) =
            (norm :real^N->real) ((u - u'') % v % basis 1) +
            (norm :real^N->real) ((u'' - u''') % v % basis 1) [sufficient8] by SIMP_TAC [NORM_MUL; NORM_BASIS; DIMINDEX_GE_1; LE_REFL], hyp, given_fact, given_fact2, given_fact3, given_fact4, sufficient9;
      qed by ASM_REWRITE_TAC [between; dist; GSYM VECTOR_SUB_RDISTRIB], hyp, given_fact, given_fact2, given_fact3, given_fact4, sufficient8;
      q IN {u % v % basis 1 | u IN (:real)} /\
      a IN {u % v % basis 1 | u IN (:real)} /\
      b IN {u % v % basis 1 | u IN (:real)} /\
      c IN {u % v % basis 1 | u IN (:real)}
      ==> between b (a,c)
      ==> between b (q,a) \/ between b (q,c) [sufficient6] by REWRITE_TAC [IN_ELIM_THM; IN_UNIV], sufficient7;
      {q, a, b, c} SUBSET span {vec 0, v % basis 1}
      ==> between b (a,c)
      ==> between b (q,a) \/ between b (q,c) [sufficient5] by REWRITE_TAC [SPAN_INSERT_0; SPAN_SING; INSERT_SUBSET; EMPTY_SUBSET], sufficient6;
    qed by SIMP_TAC [AFFINE_HULL_EQ_SPAN; HULL_INC; IN_INSERT], hyp, sufficient5;
    forall v a b (q :real^N) c.
        {(q :real^N), a, b, c} SUBSET affine hull {vec 0, v}
        ==> between b (a,c)
        ==> between b ((q :real^N),a) \/ between b ((q :real^N),c) [sufficient3] by GEOM_BASIS_MULTIPLE_TAC 1 `v:real^N`, sufficient4;
  qed by GEOM_ORIGIN_TAC `u:real^N`, sufficient3;
  collinear {q, a, b, c}
  ==> between b (a,c)
  ==> between b (q,a) \/ between b (q,c) [sufficient] by REWRITE_TAC [COLLINEAR_AFFINE_HULL; LEFT_IMP_EXISTS_THM], sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let cases_lemma = Miz3_inline.prove
 (`!q a b c:real^N.
        collinear {q,a,b,c}
        ==> between a (q,b) \/ between a (q,c) \/
            between b (q,c) \/ between b (q,a) \/
            between c (q,a) \/ between c (q,b)`,
  ("@binding:Examples/sylvester_gallai.ml:123:4:cases_lemma:0", {miz|!(q:real^N) a b c. (collinear {q, a, b, c}
==> between a (q,b) \/
    between a (q,c) \/
    between b (q,c) \/
    between b (q,a) \/
    between c (q,a) \/
    between c (q,b))
proof
  let q a b c be real^N;
  assume collinear {q, a, b, c} [hyp];
  collinear {a, b, c} [first]
  proof
    {a, b, c} SUBSET {q, a, b, c} [sufficient] by SET_TAC [];
  qed by FIRST_X_ASSUM
    ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] COLLINEAR_SUBSET))), hyp, sufficient;
  collinear {a, b, c}
  ==> between a (q,b) \/
      between a (q,c) \/
      between b (q,c) \/
      between b (q,a) \/
      between c (q,a) \/
      between c (q,b) [second]
  proof
    between a (b,c) ==> between a (q,b) \/ between a (q,c) [branch]
    proof
      collinear {q, a, b, c} ==> collinear {q, b, a, c} [sufficient4] by REWRITE_TAC [INSERT_AC];
      collinear {q, b, a, c} [sufficient3] by MATCH_MP_TAC, sufficient4, hyp;
    qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] cases_quick), sufficient3;
    between b (c,a) ==> between b (q,c) \/ between b (q,a) [branch2]
    proof
      collinear {q, a, b, c} ==> collinear {q, c, b, a} [sufficient6] by REWRITE_TAC [INSERT_AC];
      collinear {q, c, b, a} [sufficient5] by MATCH_MP_TAC, sufficient6, hyp;
    qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] cases_quick), sufficient5;
    between c (a,b) ==> between c (q,a) \/ between c (q,b) [branch3]
    proof
      collinear {q, a, b, c} ==> collinear {q, a, c, b} [sufficient8] by REWRITE_TAC [INSERT_AC];
      collinear {q, a, c, b} [sufficient7] by MATCH_MP_TAC, sufficient8, hyp;
    qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] cases_quick), sufficient7;
    between a (b,c) \/ between b (c,a) \/ between c (a,b)
    ==> between a (q,b) \/
        between a (q,c) \/
        between b (q,c) \/
        between b (q,a) \/
        between c (q,a) \/
        between c (q,b) [sufficient2] by REPEAT
      (then_
         (then_
            (ONCE_REWRITE_TAC
               [TAUT (parse_term "a \\/ b \\/ c \\/ d <=> (a \\/ b) \\/ c \\/ d")])
            (MATCH_MP_TAC MONO_OR)) CONJ_TAC), hyp, branch, branch2, branch3;
  qed by REWRITE_TAC [COLLINEAR_BETWEEN_CASES], sufficient2;
qed by SUBGOAL_THEN (parse_term "collinear {a:real^N,b,c}") MP_TAC, hyp, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Kelly's proof of the Sylvester-Gallai theorem.                            *)
(* ------------------------------------------------------------------------- *)

let SYLVESTER_GALLAI = Miz3_inline.prove
 (`!s:real^2->bool.
        FINITE s /\
        (!a b. a IN s /\ b IN s /\ ~(a = b)
               ==> ?c. c IN s /\ ~(c = a) /\ ~(c = b) /\ collinear {a,b,c})
        ==> collinear s`,
  ("@binding:Examples/sylvester_gallai.ml:143:4:SYLVESTER_GALLAI:0", {miz|!(s:real^2->bool). (FINITE s /\
(forall a b.
     a IN s /\ b IN s /\ ~(a = b)
     ==> (exists c.
              c IN s /\ ~(c = a) /\ ~(c = b) /\ collinear {a, b, c}))
==> collinear s)
proof
  let s be real^2->bool;
  cases;
  suppose s = {} [case_hyp];
  qed by ASM_REWRITE_TAC [COLLINEAR_EMPTY], case_hyp;
  suppose ~(s = {}) [case_hyp2];
    cases;
    suppose exists a. s = {a} [case_hyp3];
    qed by ASM_MESON_TAC [COLLINEAR_SING], case_hyp2, case_hyp3;
    suppose ~(exists a. s = {a}) [case_hyp4];
      assume FINITE s /\
      (forall a b.
           a IN s /\ b IN s /\ ~(a = b)
           ==> (exists c.
                    c IN s /\ ~(c = a) /\ ~(c = b) /\ collinear {a, b, c})) [hyp];
      FINITE s [part] by MESON_TAC, hyp;
      forall a b.
          a IN s /\ b IN s /\ ~(a = b)
          ==> (exists c.
                   c IN s /\ ~(c = a) /\ ~(c = b) /\ collinear {a, b, c}) [part2] by MESON_TAC, hyp;
      set L = {affine hull {a, b} | a IN s /\ b IN s /\ ~(a = b)} [definition];
      {affine hull {a, b} | a IN s /\ b IN s /\ ~(a = b)} = L [fold] by SYM, definition;
      FINITE L [fact]
      proof
        FINITE {affine hull {a, b} | a IN s /\ b IN {y | y IN s /\ ~(a = y)}} [sufficient58] by ASM_SIMP_TAC [FINITE_PRODUCT_DEPENDENT; FINITE_RESTRICT], part;
        FINITE {affine hull {a, b} | a IN s /\ b IN s /\ ~(a = b)} [sufficient57] by ONCE_REWRITE_TAC
          [SET_RULE
             (parse_term
                "{f x y | x IN s /\\ y IN s /\\ P x y} =\n      {f x y | x IN s /\\ y IN {y | y IN s /\\ P x y}}")], sufficient58;
      qed by EXPAND_TAC "L", case_hyp2, case_hyp4, part, part2, fold, sufficient57;
      cases;
      suppose L = {} [case_hyp5];
        L = {} ==> collinear s [sufficient] by (EXPAND_TAC "L" THEN ASM SET_TAC []), case_hyp2, case_hyp4, part, part2, fold, fact;
      qed by MATCH_MP_TAC, sufficient, case_hyp5;
      suppose ~(L = {}) [case_hyp6];
        (FINITE
         {dist (closest_point l p,p) | l IN L /\
                                       p IN
                                       {p | p IN s /\
                                            &0 < dist (closest_point l p,p)}} /\
         ~({dist (closest_point l p,p) | l IN L /\
                                         p IN
                                         {p | p IN s /\
                                              &0 < dist (closest_point l p,p)}} =
           {})
         ==> inf
             {dist (closest_point l p,p) | l IN L /\
                                           p IN
                                           {p | p IN s /\
                                                &0 < dist (closest_point l p,p)}} IN
             {dist (closest_point l p,p) | l IN L /\
                                           p IN
                                           {p | p IN s /\
                                                &0 < dist (closest_point l p,p)}} /\
             (forall x.
                  x IN
                  {dist (closest_point l p,p) | l IN L /\
                                                p IN
                                                {p | p IN s /\
                                                     &0 <
                                                     dist (closest_point l p,p)}}
                  ==> inf
                      {dist (closest_point l p,p) | l IN L /\
                                                    p IN
                                                    {p | p IN s /\
                                                         &0 <
                                                         dist
                                                         (closest_point l p,p)}} <=
                      x))
        ==> collinear s [sufficient2]
        proof
          (~({dist (closest_point l p,p) | l IN L /\
                                           p IN
                                           {p | p IN s /\
                                                &0 < dist (closest_point l p,p)}} =
             {})
           ==> inf
               {dist (closest_point l p,p) | l IN L /\
                                             p IN
                                             {p | p IN s /\
                                                  &0 < dist (closest_point l p,p)}} IN
               {dist (closest_point l p,p) | l IN L /\
                                             p IN
                                             {p | p IN s /\
                                                  &0 < dist (closest_point l p,p)}} /\
               (forall x.
                    x IN
                    {dist (closest_point l p,p) | l IN L /\
                                                  p IN
                                                  {p | p IN s /\
                                                       &0 <
                                                       dist (closest_point l p,p)}}
                    ==> inf
                        {dist (closest_point l p,p) | l IN L /\
                                                      p IN
                                                      {p | p IN s /\
                                                           &0 <
                                                           dist
                                                           (closest_point l p,p)}} <=
                        x))
          ==> collinear s [sufficient3]
          proof
            (~(forall l.
                   l IN L ==> {p | p IN s /\ &0 < dist (closest_point l p,p)} = {})
             ==> inf
                 {dist (closest_point l p,p) | l IN L /\
                                               p IN
                                               {p | p IN s /\
                                                    &0 < dist (closest_point l p,p)}} IN
                 {dist (closest_point l p,p) | l IN L /\
                                               p IN
                                               {p | p IN s /\
                                                    &0 < dist (closest_point l p,p)}} /\
                 (forall x.
                      x IN
                      {dist (closest_point l p,p) | l IN L /\
                                                    p IN
                                                    {p | p IN s /\
                                                         &0 <
                                                         dist (closest_point l p,p)}}
                      ==> inf
                          {dist (closest_point l p,p) | l IN L /\
                                                        p IN
                                                        {p | p IN s /\
                                                             &0 <
                                                             dist
                                                             (closest_point l p,p)}} <=
                          x))
            ==> collinear s [sufficient4]
            proof
              ((forall l.
                    l IN L ==> {p | p IN s /\ &0 < dist (closest_point l p,p)} = {})
               ==> collinear s) /\
              (inf
               {dist (closest_point l p,p) | l IN L /\
                                             p IN
                                             {p | p IN s /\
                                                  &0 < dist (closest_point l p,p)}} IN
               {dist (closest_point l p,p) | l IN L /\
                                             p IN
                                             {p | p IN s /\
                                                  &0 < dist (closest_point l p,p)}} /\
               (forall x.
                    x IN
                    {dist (closest_point l p,p) | l IN L /\
                                                  p IN
                                                  {p | p IN s /\
                                                       &0 <
                                                       dist (closest_point l p,p)}}
                    ==> inf
                        {dist (closest_point l p,p) | l IN L /\
                                                      p IN
                                                      {p | p IN s /\
                                                           &0 <
                                                           dist (closest_point l p,p)}} <=
                        x)
               ==> collinear s) [sufficient5]
              proof
                thus (forall l.
                     l IN L ==> {p | p IN s /\ &0 < dist (closest_point l p,p)} = {})
                ==> collinear s
                proof
                  (forall l.
                       l IN L
                       ==> (forall p. p IN s ==> ~(&0 < dist (closest_point l p,p))))
                  ==> collinear s [sufficient41]
                  proof
                    (forall l. l IN L ==> (forall p. p IN s ==> closest_point l p = p))
                    ==> collinear s [sufficient42]
                    proof
                      now [sufficient43]
                        let l be real^2->bool;
                        assume l IN L [hyp25];
                        thus (forall l. l IN L ==> (forall p. p IN s ==> closest_point l p = p))
                        ==> collinear s
                        proof
                          (l IN L ==> (forall p. p IN s ==> closest_point l p = p))
                          ==> collinear s [sufficient44]
                          proof
                            (forall p. p IN s ==> closest_point l p = p) ==> collinear s [sufficient45]
                            proof
                              closed l /\ ~(l = {}) [fact6]
                              proof
                                l IN L ==> closed l /\ ~(l = {}) [sufficient53]
                                proof
                                  l IN {affine hull {a, b} | a IN s /\ b IN s /\ ~(a = b)}
                                  ==> closed l /\ ~(l = {}) [sufficient54]
                                  proof
                                    (exists a b. (a IN s /\ b IN s /\ ~(a = b)) /\ l = affine hull {a, b})
                                    ==> closed l /\ ~(l = {}) [sufficient55]
                                    proof
                                      now [sufficient56]
                                        let b a be real^2;
                                        assume a IN s [hyp31];
                                        assume b IN s [hyp32];
                                        assume ~(a = b) [hyp33];
                                        assume l = affine hull {a, b} [hyp34];
                                        thus closed l /\ ~(l = {}) by (ASM_SIMP_TAC [CLOSED_AFFINE; AFFINE_AFFINE_HULL] THEN REWRITE_TAC [AFFINE_HULL_EQ_EMPTY; NOT_INSERT_EMPTY]), case_hyp2, case_hyp4, part, part2, fold, fact, hyp31, hyp32, hyp33, hyp34;
                                      end;
                                    qed by STRIP_TAC, case_hyp2, case_hyp4, part, part2, fold, fact, sufficient56;
                                  qed by REWRITE_TAC [IN_ELIM_THM], sufficient55;
                                qed by EXPAND_TAC "L", case_hyp2, case_hyp4, part, part2, fold, fact, sufficient54;
                              qed by MATCH_MP_TAC, sufficient53, hyp25;
                              (forall p. p IN s ==> p IN l) ==> collinear s [sufficient46]
                              proof
                                assume forall p. p IN s ==> p IN l [hyp26];
                                exists t. collinear t /\ s SUBSET t [sufficient47]
                                proof
                                  take l;
                                  collinear l [sufficient48]
                                  proof
                                    l IN L ==> collinear l [sufficient49]
                                    proof
                                      l IN {affine hull {a, b} | a IN s /\ b IN s /\ ~(a = b)}
                                      ==> collinear l [sufficient50]
                                      proof
                                        (exists a b. (a IN s /\ b IN s /\ ~(a = b)) /\ l = affine hull {a, b})
                                        ==> collinear l [sufficient51]
                                        proof
                                          now [sufficient52]
                                            let b a be real^2;
                                            assume a IN s [hyp27];
                                            assume b IN s [hyp28];
                                            assume ~(a = b) [hyp29];
                                            assume l = affine hull {a, b} [hyp30];
                                            thus collinear l by ASM_MESON_TAC [COLLINEAR_AFFINE_HULL; SUBSET_REFL], case_hyp2, case_hyp4, part, part2, fold, fact, fact6, hyp26, hyp27, hyp28, hyp29, hyp30;
                                          end;
                                        qed by STRIP_TAC, case_hyp2, case_hyp4, part, part2, fold, fact, fact6, hyp26, sufficient52;
                                      qed by REWRITE_TAC [IN_ELIM_THM], sufficient51;
                                    qed by EXPAND_TAC "L", case_hyp2, case_hyp4, part, part2, fold, fact, fact6, hyp26, sufficient50;
                                  qed by MATCH_MP_TAC, sufficient49, hyp25;
                                qed by ASM_REWRITE_TAC [SUBSET], case_hyp2, case_hyp4, part, part2, fold, fact, hyp25, fact6, hyp26, sufficient48;
                              qed by MATCH_MP_TAC COLLINEAR_SUBSET, sufficient47;
                            qed by ASM_SIMP_TAC [CLOSEST_POINT_REFL], case_hyp2, case_hyp4, part, part2, fold, fact, hyp25, fact6, sufficient46;
                          qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, part, part2, fold, fact, hyp25, sufficient45;
                        qed by DISCH_THEN ((o) MP_TAC (SPEC (parse_term "l:real^2->bool"))), case_hyp2, case_hyp4, part, part2, fold, fact, hyp25, sufficient44;
                      end;
                    qed by FIRST_X_ASSUM
                      ((o) (X_CHOOSE_TAC (parse_term "l:real^2->bool"))
                         (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, sufficient43;
                  qed by REWRITE_TAC [GSYM DIST_NZ], sufficient42;
                qed by SIMP_TAC
                  [SET_RULE (parse_term "{x | x IN s /\\ P x} = {} <=> !x. x IN s ==> ~P x")], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, sufficient41;
                thus inf
                {dist (closest_point l p,p) | l IN L /\
                                              p IN
                                              {p | p IN s /\
                                                   &0 < dist (closest_point l p,p)}} IN
                {dist (closest_point l p,p) | l IN L /\
                                              p IN
                                              {p | p IN s /\
                                                   &0 < dist (closest_point l p,p)}} /\
                (forall x.
                     x IN
                     {dist (closest_point l p,p) | l IN L /\
                                                   p IN
                                                   {p | p IN s /\
                                                        &0 < dist (closest_point l p,p)}}
                     ==> inf
                         {dist (closest_point l p,p) | l IN L /\
                                                       p IN
                                                       {p | p IN s /\
                                                            &0 <
                                                            dist (closest_point l p,p)}} <=
                         x)
                ==> collinear s
                proof
                  forall l p.
                      l IN L
                      ==> p IN s
                      ==> &0 < dist (closest_point l p,p)
                      ==> inf
                          {dist (closest_point l p,p) | l IN L /\
                                                        p IN s /\
                                                        &0 < dist (closest_point l p,p)} =
                          dist (closest_point l p,p)
                      ==> (forall x l' p'.
                               l' IN L
                               ==> p' IN s
                               ==> &0 < dist (closest_point l' p',p')
                               ==> x = dist (closest_point l' p',p')
                               ==> dist (closest_point l p,p) <=
                                   dist (closest_point l' p',p'))
                      ==> collinear s [sufficient6]
                  proof
                    let l be real^2->bool;
                    let p be real^2;
                    assume l IN L [hyp2];
                    affine l /\ ~(l = {}) [first]
                    proof
                      forall a b.
                          (a IN s /\ b IN s /\ ~(a = b)) /\ l = affine hull {a, b}
                          ==> affine l /\ ~(l = {}) [sufficient9] by (SIMP_TAC [CLOSED_AFFINE; AFFINE_AFFINE_HULL] THEN REWRITE_TAC [AFFINE_HULL_EQ_EMPTY; NOT_INSERT_EMPTY]), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6;
                      l IN {affine hull {a, b} | a IN s /\ b IN s /\ ~(a = b)}
                      ==> affine l /\ ~(l = {}) [sufficient8] by REWRITE_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM], sufficient9;
                      l IN L ==> affine l /\ ~(l = {}) [sufficient7] by EXPAND_TAC "L", case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, sufficient8;
                    qed by MATCH_MP_TAC, sufficient7, hyp2;
                    now [second]
                      assume affine l [hyp3];
                      assume ~(l = {}) [hyp4];
                      thus p IN s
                      ==> &0 < dist (closest_point l p,p)
                      ==> inf
                          {dist (closest_point l p,p) | l IN L /\
                                                        p IN s /\
                                                        &0 < dist (closest_point l p,p)} =
                          dist (closest_point l p,p)
                      ==> (forall x l' p'.
                               l' IN L
                               ==> p' IN s
                               ==> &0 < dist (closest_point l' p',p')
                               ==> x = dist (closest_point l' p',p')
                               ==> dist (closest_point l p,p) <=
                                   dist (closest_point l' p',p'))
                      ==> collinear s
                      proof
                        now [sufficient10]
                          assume closed l [hyp5];
                          thus p IN s
                          ==> &0 < dist (closest_point l p,p)
                          ==> inf
                              {dist (closest_point l p,p) | l IN L /\
                                                            p IN s /\
                                                            &0 < dist (closest_point l p,p)} =
                              dist (closest_point l p,p)
                          ==> (forall x l' p'.
                                   l' IN L
                                   ==> p' IN s
                                   ==> &0 < dist (closest_point l' p',p')
                                   ==> x = dist (closest_point l' p',p')
                                   ==> dist (closest_point l p,p) <=
                                       dist (closest_point l' p',p'))
                          ==> collinear s
                          proof
                            set q = closest_point l p [definition2];
                            closest_point l p = q [fold2] by SYM, definition2;
                            p IN s
                            ==> &0 < dist (q,p)
                            ==> inf
                                {dist (closest_point l p,p) | l IN L /\
                                                              p IN s /\
                                                              &0 < dist (closest_point l p,p)} =
                                dist (q,p)
                            ==> (forall x l' p'.
                                     l' IN L
                                     ==> p' IN s
                                     ==> &0 < dist (closest_point l' p',p')
                                     ==> x = dist (closest_point l' p',p')
                                     ==> dist (q,p) <= dist (closest_point l' p',p'))
                            ==> collinear s [result]
                            proof
                              assume p IN s [hyp6];
                              assume &0 < dist (q,p) [hyp7];
                              (forall x l' p'.
                                   l' IN L
                                   ==> p' IN s
                                   ==> &0 < dist (closest_point l' p',p')
                                   ==> x = dist (closest_point l' p',p')
                                   ==> dist (q,p) <= dist (closest_point l' p',p'))
                              ==> collinear s [sufficient11]
                              proof
                                (forall x l' p'.
                                     l' IN L /\
                                     p' IN s /\
                                     &0 < dist (closest_point l' p',p') /\
                                     x = dist (closest_point l' p',p')
                                     ==> dist (q,p) <= dist (closest_point l' p',p'))
                                ==> collinear s [sufficient12]
                                proof
                                  assume forall x l' p'.
                                      l' IN L /\
                                      p' IN s /\
                                      &0 < dist (closest_point l' p',p') /\
                                      x = dist (closest_point l' p',p')
                                      ==> dist (q,p) <= dist (closest_point l' p',p') [hyp8];
                                  q IN l [fact2] by ASM_MESON_TAC [CLOSEST_POINT_IN_SET], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8;
                                  exists b c.
                                      b IN s /\ c IN s /\ b IN l /\ c IN l /\ ~(b = c) /\ between b (q,c) [first2]
                                  proof
                                    l IN L
                                    ==> (exists b c.
                                             b IN s /\
                                             c IN s /\
                                             b IN l /\
                                             c IN l /\
                                             ~(b = c) /\
                                             between b (q,c)) [sufficient13]
                                    proof
                                      l IN {affine hull {a, b} | a IN s /\ b IN s /\ ~(a = b)}
                                      ==> (exists b c.
                                               b IN s /\
                                               c IN s /\
                                               b IN l /\
                                               c IN l /\
                                               ~(b = c) /\
                                               between b (q,c)) [sufficient14]
                                      proof
                                        forall a b.
                                            (a IN s /\ b IN s /\ ~(a = b)) /\ l = affine hull {a, b}
                                            ==> (exists b c.
                                                     b IN s /\
                                                     c IN s /\
                                                     b IN l /\
                                                     c IN l /\
                                                     ~(b = c) /\
                                                     between b (q,c)) [sufficient15]
                                        proof
                                          let a b be real^2;
                                          now [sufficient16]
                                            assume a IN s [hyp9];
                                            assume b IN s [hyp10];
                                            assume ~(b = a) [hyp11];
                                            assume affine hull {a, b} = l [hyp12];
                                            thus exists b c.
                                                b IN s /\ c IN s /\ b IN l /\ c IN l /\ ~(b = c) /\ between b (q,c)
                                            proof
                                              exists c. c IN s /\ ~(c = a) /\ ~(c = b) /\ collinear {a, b, c} [first3] by ASM_MESON_TAC [], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp9, hyp10, hyp11, hyp12;
                                              now [second2]
                                                let c be real^2;
                                                thus c IN s /\ ~(c = a) /\ ~(c = b) /\ collinear {a, b, c}
                                                ==> (exists b c.
                                                         b IN s /\
                                                         c IN s /\
                                                         b IN l /\
                                                         c IN l /\
                                                         ~(b = c) /\
                                                         between b (q,c))
                                                proof
                                                  c IN s /\ ~(c = a) /\ ~(c = b) /\ c IN l
                                                  ==> (exists b c.
                                                           b IN s /\
                                                           c IN s /\
                                                           b IN l /\
                                                           c IN l /\
                                                           ~(b = c) /\
                                                           between b (q,c)) [sufficient17]
                                                  proof
                                                    assume c IN s /\ ~(c = a) /\ ~(c = b) /\ c IN l [hyp13];
                                                    c IN s [part3] by MESON_TAC, hyp13;
                                                    ~(c = a) [part4] by MESON_TAC, hyp13;
                                                    ~(c = b) [part5] by MESON_TAC, hyp13;
                                                    c IN l [part6] by MESON_TAC, hyp13;
                                                    a IN l /\ b IN l [first4] by (EXPAND_TAC "l" THEN SIMP_TAC [HULL_INC; IN_INSERT]), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp9, hyp10, hyp11, hyp12, part3, part4, part5, part6;
                                                    now [second3]
                                                      assume a IN l [hyp14];
                                                      assume b IN l [hyp15];
                                                      thus exists b c.
                                                          b IN s /\ c IN s /\ b IN l /\ c IN l /\ ~(b = c) /\ between b (q,c)
                                                      proof
                                                        (collinear {q, a, b, c}
                                                         ==> between a (q,b) \/
                                                             between a (q,c) \/
                                                             between b (q,c) \/
                                                             between b (q,a) \/
                                                             between c (q,a) \/
                                                             between c (q,b))
                                                        ==> (exists b c.
                                                                 b IN s /\
                                                                 c IN s /\
                                                                 b IN l /\
                                                                 c IN l /\
                                                                 ~(b = c) /\
                                                                 between b (q,c)) [sufficient18]
                                                        proof
                                                          collinear {q, a, b, c} [first5]
                                                          proof
                                                            exists u v.
                                                                q IN affine hull {u, v} /\
                                                                a IN affine hull {u, v} /\
                                                                b IN affine hull {u, v} /\
                                                                c IN affine hull {u, v} [sufficient19] by (MAP_EVERY EXISTS_TAC [parse_term "a:real^2"; parse_term "b:real^2"] THEN ASM_REWRITE_TAC []), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp9, hyp10, hyp11, hyp12, part3, part4, part5, part6, hyp14, hyp15;
                                                          qed by REWRITE_TAC [COLLINEAR_AFFINE_HULL; INSERT_SUBSET; EMPTY_SUBSET], sufficient19;
                                                          between a (q,b) \/
                                                          between a (q,c) \/
                                                          between b (q,c) \/
                                                          between b (q,a) \/
                                                          between c (q,a) \/
                                                          between c (q,b)
                                                          ==> (exists b c.
                                                                   b IN s /\
                                                                   c IN s /\
                                                                   b IN l /\
                                                                   c IN l /\
                                                                   ~(b = c) /\
                                                                   between b (q,c)) [second4] by ASM_MESON_TAC [], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp9, hyp10, hyp11, hyp12, part3, part4, part5, part6, hyp14, hyp15;
                                                        qed by ANTS_TAC, case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp9, hyp10, hyp11, hyp12, part3, part4, part5, part6, hyp14, hyp15, first5, second4;
                                                      qed by MP_TAC
                                                        (ISPECL
                                                           [parse_term "q:real^2";
                                                           parse_term "a:real^2";
                                                           parse_term "b:real^2";
                                                           parse_term "c:real^2"] cases_lemma), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp9, hyp10, hyp11, hyp12, part3, part4, part5, part6, hyp14, hyp15, sufficient18;
                                                    end;
                                                  qed by SUBGOAL_THEN (parse_term "(a:real^2) IN l /\\ (b:real^2) IN l")
                                                    STRIP_ASSUME_TAC, case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp9, hyp10, hyp11, hyp12, part3, part4, part5, part6, first4, second3;
                                                qed by ASM_SIMP_TAC [COLLINEAR_3_AFFINE_HULL], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp9, hyp10, hyp11, hyp12, sufficient17;
                                              end;
                                            qed by SUBGOAL_THEN
                                              (parse_term
                                                 "?c:real^2. c IN s /\\ ~(c = a) /\\ ~(c = b) /\\ collinear {a, b, c}")
                                              (CHOOSE_THEN MP_TAC), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp9, hyp10, hyp11, hyp12, first3, second2;
                                          end;
                                        qed by DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, sufficient16;
                                      qed by REWRITE_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM], sufficient15;
                                    qed by EXPAND_TAC "L", case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, sufficient14;
                                  qed by MATCH_MP_TAC, sufficient13, hyp2;
                                  now [second5]
                                    let c b be real^2;
                                    assume b IN s [hyp16];
                                    assume c IN s [hyp17];
                                    assume b IN l [hyp18];
                                    assume c IN l [hyp19];
                                    assume ~(b = c) [hyp20];
                                    assume between b (q,c) [hyp21];
                                    thus collinear s
                                    proof
                                      ~(c = q) [fact3] by ASM_MESON_TAC [BETWEEN_REFL_EQ], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21;
                                      ~(p IN l) [fact4] by ASM_MESON_TAC [CLOSEST_POINT_SELF; DIST_EQ_0; REAL_LT_REFL], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3;
                                      (between b (q,c) /\
                                       ~(p IN affine hull {q, c}) /\
                                       orthogonal (p - q) (c - q) /\
                                       ~(c = b) /\
                                       ~(c = q)
                                       ==> ~(b IN affine hull {p, c}) /\
                                           (exists x. x IN affine hull {p, c} /\ dist (b,x) < dist (p,q)))
                                      ==> collinear s [sufficient20]
                                      proof
                                        (~(p IN affine hull {q, c}) /\ orthogonal (p - q) (c - q)
                                         ==> ~(b IN affine hull {p, c}) /\
                                             (exists x. x IN affine hull {p, c} /\ dist (b,x) < dist (p,q)))
                                        ==> collinear s [sufficient21]
                                        proof
                                          ~(p IN affine hull {q, c}) /\ orthogonal (p - q) (c - q) [first6]
                                          proof
                                            thus ~(p IN affine hull {q, c})
                                            proof
                                              {q, c} SUBSET l /\ affine l [sufficient29] by ASM_REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3;
                                              affine hull {q, c} SUBSET l [sufficient28] by MATCH_MP_TAC HULL_MINIMAL, sufficient29;
                                              forall p. p IN affine hull {q, c} ==> p IN l [sufficient27] by REWRITE_TAC [GSYM SUBSET], sufficient28;
                                              p IN affine hull {q, c} ==> p IN l [sufficient26] by SPEC_TAC ((parse_term "p:real^2"), (parse_term "p:real^2")), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, sufficient27;
                                              ~(p IN l) ==> ~(p IN affine hull {q, c}) [sufficient25] by REWRITE_TAC [CONTRAPOS_THM], sufficient26;
                                            qed by MATCH_MP_TAC, sufficient25, fact4;
                                            thus orthogonal (p - q) (c - q)
                                            proof
                                              affine l /\ ~(l = {}) /\ c IN l [sufficient24] by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, fact4;
                                              orthogonal (c - closest_point l p) (p - closest_point l p) [sufficient23] by MATCH_MP_TAC CLOSEST_POINT_AFFINE_ORTHOGONAL, sufficient24;
                                              orthogonal (p - closest_point l p) (c - closest_point l p) [sufficient22] by ONCE_REWRITE_TAC [ORTHOGONAL_SYM], sufficient23;
                                            qed by EXPAND_TAC "q", case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, fact4, sufficient22;
                                          end;
                                          ~(b IN affine hull {p, c}) /\
                                          (exists x. x IN affine hull {p, c} /\ dist (b,x) < dist (p,q))
                                          ==> collinear s [second6]
                                          proof
                                            now [sufficient30]
                                              let r be real^2;
                                              assume ~(b IN affine hull {p, c}) [hyp22];
                                              assume r IN affine hull {p, c} [hyp23];
                                              assume dist (b,r) < dist (p,q) [hyp24];
                                              thus collinear s
                                              proof
                                                affine hull {p, c} IN L /\
                                                b IN s /\
                                                &0 < dist (closest_point (affine hull {p, c}) b,b) /\
                                                dist (closest_point (affine hull {p, c}) b,b) =
                                                dist (closest_point (affine hull {p, c}) b,b)
                                                ==> dist (q,p) <= dist (closest_point (affine hull {p, c}) b,b) [fact5] by SPECL
                                                  [parse_term "dist(closest_point (affine hull {p,c}) b:real^2,b)";
                                                  parse_term "affine hull {p:real^2,c}";
                                                  parse_term "b:real^2"], hyp8;
                                                (affine hull {p, c} IN L /\
                                                 b IN s /\
                                                 &0 < dist (closest_point (affine hull {p, c}) b,b) /\
                                                 dist (closest_point (affine hull {p, c}) b,b) =
                                                 dist (closest_point (affine hull {p, c}) b,b)
                                                 ==> dist (q,p) <= dist (closest_point (affine hull {p, c}) b,b))
                                                ==> collinear s [sufficient31]
                                                proof
                                                  (affine hull {p, c} IN L /\
                                                   &0 < dist (closest_point (affine hull {p, c}) b,b)
                                                   ==> dist (q,p) <= dist (closest_point (affine hull {p, c}) b,b))
                                                  ==> collinear s [sufficient32]
                                                  proof
                                                    affine hull {p, c} IN L /\
                                                    &0 < dist (closest_point (affine hull {p, c}) b,b) [first7]
                                                    proof
                                                      affine hull {p, c} IN
                                                      {affine hull {a, b} | a IN s /\ b IN s /\ ~(a = b)} [sufficient36] by (REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC []), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, fact4, hyp22, hyp23, hyp24;
                                                      affine hull {p, c} IN L [sufficient35] by EXPAND_TAC "L", case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, fact4, hyp22, hyp23, hyp24, sufficient36;
                                                      affine hull {p, c} IN L /\ ~(closest_point (affine hull {p, c}) b = b) [sufficient34] by ASM_SIMP_TAC
                                                        [CLOSEST_POINT_REFL;
                                                        CLOSED_AFFINE_HULL;
                                                        AFFINE_HULL_EQ_EMPTY;
                                                        NOT_INSERT_EMPTY], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, fact4, hyp22, hyp23, hyp24, sufficient35;
                                                      affine hull {p, c} IN L /\
                                                      &0 <= dist (closest_point (affine hull {p, c}) b,b) /\
                                                      ~(dist (closest_point (affine hull {p, c}) b,b) = &0) [sufficient33] by REWRITE_TAC [DIST_POS_LE; DIST_EQ_0], sufficient34;
                                                    qed by REWRITE_TAC [REAL_ARITH (parse_term "&0 < x <=> &0 <= x /\\ ~(x = &0)")], sufficient33;
                                                    dist (q,p) <= dist (closest_point (affine hull {p, c}) b,b)
                                                    ==> collinear s [second7]
                                                    proof
                                                      closed (affine hull {p, c}) /\ r IN affine hull {p, c} [sufficient40] by ASM_REWRITE_TAC [CLOSED_AFFINE_HULL], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, fact4, hyp22, hyp23;
                                                      dist (b,closest_point (affine hull {p, c}) b) <= dist (b,r) [sufficient39] by MATCH_MP_TAC CLOSEST_POINT_LE, sufficient40;
                                                      ~(dist (p,q) <= dist (b,closest_point (affine hull {p, c}) b)) [sufficient38] by FIRST_X_ASSUM
                                                        ((o) MATCH_MP_TAC
                                                           (MATCH_MP
                                                              (REAL_ARITH (parse_term "rb < qp ==> cb <= rb ==> ~(qp <= cb)")))), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, fact4, hyp22, hyp23, hyp24, sufficient39;
                                                      ~(dist (q,p) <= dist (closest_point (affine hull {p, c}) b,b)) [sufficient37] by ONCE_REWRITE_TAC [DIST_SYM], sufficient38;
                                                    qed by MATCH_MP_TAC (TAUT (parse_term "~p ==> p ==> q")), sufficient37;
                                                  qed by ANTS_TAC, case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, fact4, hyp22, hyp23, hyp24, first7, second7;
                                                qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, fact4, hyp22, hyp23, hyp24, sufficient32;
                                              qed by MATCH_MP_TAC, sufficient31, fact5;
                                            end;
                                          qed by DISCH_THEN
                                            (CONJUNCTS_THEN2 ASSUME_TAC
                                               (X_CHOOSE_THEN (parse_term "r:real^2") STRIP_ASSUME_TAC)), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, fact4, sufficient30;
                                        qed by ANTS_TAC, case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, fact4, first6, second6;
                                      qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, fact4, sufficient21;
                                    qed by MP_TAC
                                      (ISPECL
                                         [parse_term "p:real^2";
                                         parse_term "q:real^2";
                                         parse_term "b:real^2";
                                         parse_term "c:real^2"] SYLVESTER_GALLAI_LEMMA), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact3, fact4, sufficient20;
                                  end;
                                qed by SUBGOAL_THEN
                                  (parse_term
                                     "?b c:real^2. b IN s /\\ c IN s /\\ b IN l /\\ c IN l /\\\n                 ~(b = c) /\\ between b (q,c)")
                                  STRIP_ASSUME_TAC, case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, hyp8, fact2, first2, second5;
                              qed by REWRITE_TAC [IMP_IMP; GSYM CONJ_ASSOC], sufficient12;
                            qed by DISCH_THEN (K ALL_TAC), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, hyp5, fold2, hyp6, hyp7, sufficient11;
                          qed by SUBS, definition2, result;
                        end;
                      qed by FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP CLOSED_AFFINE)), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, hyp3, hyp4, sufficient10;
                    end;
                  qed by SUBGOAL_THEN (parse_term "affine(l:real^2->bool) /\\ ~(l = {})")
                    STRIP_ASSUME_TAC, case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, hyp2, first, second;
                qed by SIMP_TAC [IMP_CONJ; IN_ELIM_THM; LEFT_IMP_EXISTS_THM], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, sufficient6;
              end;
            qed by MATCH_MP_TAC
              (TAUT (parse_term "(p ==> r) /\\ (q ==> r) ==> (~p ==> q) ==> r")), sufficient5;
          qed by ASM_REWRITE_TAC
            [SET_RULE
               (parse_term
                  "{f x y | x IN s /\\ y IN t x} = {} <=>\n    s = {} \\/ (!x. x IN s ==> t x = {})")], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, sufficient4;
        qed by ASM_SIMP_TAC [FINITE_PRODUCT_DEPENDENT; FINITE_RESTRICT], case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, sufficient3;
      qed by MP_TAC
        (ISPEC
           (parse_term
              "{ dist(closest_point l p,p) |\n      l IN L /\\ p IN {p:real^2 | p IN s /\\ &0 < dist(closest_point l p,p)}}")
           INF_FINITE), case_hyp2, case_hyp4, part, part2, fold, fact, case_hyp6, sufficient2;
    end;
  end;
end;
|miz}));;

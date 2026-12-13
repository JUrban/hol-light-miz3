(* ========================================================================= *)
(* Borsuk-Ulam theorem for an ordinary 2-sphere in real^3.                   *)
(* From Andrew Browder's article, AMM vol. 113 (2006), pp. 935-6             *)
(* ========================================================================= *)

needs "Multivariate/moretop.ml";;

(* ------------------------------------------------------------------------- *)
(* The Borsuk-Ulam theorem for the unit sphere.                              *)
(* ------------------------------------------------------------------------- *)

let THEOREM_1 = Miz3_inline.prove
 (`!f:real^3->real^2.
        f continuous_on {x | norm(x) = &1}
        ==> ?x. norm(x) = &1 /\ f(--x) = f(x)`,
  ("@binding:Examples/borsuk.ml:12:4:THEOREM_1:0", {miz|!f:real^3->real^2.
        f continuous_on {x | norm(x) = &1}
        ==> ?x. norm(x) = &1 /\ f(--x) = f(x) by exec_tactic "REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [TAUT `p <=> ~ ~ p`] THEN\n  PURE_REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\\ b) <=> a ==> ~b`] THEN\n  DISCH_TAC THEN\n  ABBREV_TAC `(g:real^3->real^2) = \\x. f(x) - f(--x)` THEN\n  ABBREV_TAC `k = \\z. (g:real^3->real^2)\n                      (vector[Re z; Im z; sqrt(&1 - norm z pow 2)])` THEN\n  MP_TAC(ISPECL [`k:complex->complex`; `Cx(&0)`; `&1`]\n        CONTINUOUS_LOGARITHM_ON_CBALL) THEN\n  MATCH_MP_TAC(TAUT `a /\\ (a /\\ b ==> c) ==> (a ==> b) ==> c`) THEN\n  CONJ_TAC THENL\n   [CONJ_TAC THENL\n     [EXPAND_TAC \"k\" THEN\n      MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_ON_COMPOSE) THEN\n      CONJ_TAC THENL\n       [REWRITE_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN;\n                    CONTINUOUS_COMPONENTWISE] THEN\n        SIMP_TAC[DIMINDEX_3; FORALL_3; VECTOR_3; ETA_AX] THEN\n        REWRITE_TAC[REAL_CONTINUOUS_COMPLEX_COMPONENTS_WITHIN] THEN\n        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN\n        MATCH_MP_TAC(REWRITE_RULE[o_DEF] REAL_CONTINUOUS_WITHIN_COMPOSE) THEN\n        SIMP_TAC[REAL_CONTINUOUS_SUB; REAL_CONTINUOUS_POW;\n                 REAL_CONTINUOUS_CONST; REAL_CONTINUOUS_NORM_WITHIN] THEN\n        MATCH_MP_TAC REAL_CONTINUOUS_WITHINREAL_SUBSET THEN\n        EXISTS_TAC `{t | &0 <= t}` THEN\n        REWRITE_TAC[REAL_CONTINUOUS_WITHIN_SQRT] THEN\n        SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_CBALL; IN_ELIM_THM; dist;\n                 COMPLEX_SUB_LZERO; NORM_NEG; REAL_SUB_LE] THEN\n        REWRITE_TAC[ABS_SQUARE_LE_1; REAL_ABS_NORM];\n        ALL_TAC] THEN\n      EXPAND_TAC \"g\" THEN MATCH_MP_TAC CONTINUOUS_ON_SUB THEN\n      CONJ_TAC THENL\n       [ALL_TAC;\n        MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_ON_COMPOSE) THEN\n        CONJ_TAC THENL\n         [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[linear] THEN\n          CONJ_TAC THEN VECTOR_ARITH_TAC;\n          REWRITE_TAC[GSYM IMAGE_o]]] THEN\n      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN\n      EXISTS_TAC `{x:real^3 | norm x = &1}` THEN ASM_REWRITE_TAC[] THEN\n      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; IN_ELIM_THM] THEN\n      SIMP_TAC[NORM_EQ_1; DOT_3; VECTOR_3; VECTOR_NEG_COMPONENT; dist;\n               DIMINDEX_3; ARITH; IN_CBALL; COMPLEX_SUB_LZERO; NORM_NEG] THEN\n      REWRITE_TAC[REAL_NEG_MUL2] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC;\n      X_GEN_TAC `z:complex` THEN\n      REWRITE_TAC[dist; IN_CBALL; COMPLEX_SUB_LZERO; NORM_NEG] THEN\n      DISCH_TAC THEN MAP_EVERY EXPAND_TAC [\"k\"; \"g\"] THEN\n      REWRITE_TAC[COMPLEX_RING `x - y = Cx(&0) <=> y = x`] THEN\n      FIRST_X_ASSUM MATCH_MP_TAC THEN\n      REWRITE_TAC[NORM_EQ_1; DOT_3; VECTOR_3]] THEN\n    REWRITE_TAC[GSYM REAL_POW_2; COMPLEX_SQNORM] THEN\n    REWRITE_TAC[REAL_ARITH `r + i + s = &1 <=> s = &1 - (r + i)`] THEN\n    MATCH_MP_TAC SQRT_POW_2 THEN REWRITE_TAC[GSYM COMPLEX_SQNORM] THEN\n    ASM_SIMP_TAC[REAL_SUB_LE; ABS_SQUARE_LE_1; REAL_ABS_NORM];\n    ALL_TAC] THEN\n  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN\n  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN\n  ABBREV_TAC `m = \\z:complex. (h(z) - h(--z)) / (Cx pi * ii)` THEN\n  SUBGOAL_THEN\n    `!z:complex. norm(z) = &1 ==> cexp(Cx pi * ii * m z) = cexp(Cx pi * ii)`\n  MP_TAC THENL\n   [EXPAND_TAC \"m\" THEN\n    REWRITE_TAC[COMPLEX_SUB_LDISTRIB; complex_div; COMPLEX_SUB_RDISTRIB] THEN\n    SIMP_TAC[CX_INJ; PI_NZ; CEXP_SUB; COMPLEX_FIELD\n     `~(p = Cx(&0)) ==> p * ii * h * inv(p * ii) = h`] THEN\n    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN\n    SUBGOAL_THEN `cexp(h z) = k z /\\ cexp(h(--z:complex)) = k(--z)`\n     (CONJUNCTS_THEN SUBST1_TAC)\n    THENL\n     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN\n      ASM_SIMP_TAC[dist; IN_CBALL; COMPLEX_SUB_LZERO; NORM_NEG; REAL_LE_REFL];\n      ALL_TAC] THEN\n    REWRITE_TAC[EULER; RE_MUL_CX; IM_MUL_CX; RE_II; IM_II; COMPLEX_ADD_RID;\n                REAL_MUL_RZERO; REAL_MUL_RID; SIN_PI; COS_PI; REAL_EXP_0;\n                COMPLEX_MUL_RZERO; COMPLEX_MUL_LID] THEN\n    MATCH_MP_TAC(COMPLEX_FIELD\n     `~(y = Cx(&0)) /\\ x = -- y ==> x / y = Cx(-- &1)`) THEN\n    CONJ_TAC THENL\n     [FIRST_X_ASSUM MATCH_MP_TAC THEN\n      ASM_SIMP_TAC[dist; IN_CBALL; COMPLEX_SUB_LZERO; NORM_NEG; REAL_LE_REFL];\n      MAP_EVERY EXPAND_TAC [\"k\"; \"g\"] THEN\n      REWRITE_TAC[COMPLEX_NEG_SUB] THEN BINOP_TAC THEN AP_TERM_TAC THEN\n      SIMP_TAC[CART_EQ; FORALL_3; VECTOR_3; VECTOR_NEG_COMPONENT;\n               DIMINDEX_3; ARITH; RE_NEG; IM_NEG; NORM_NEG; REAL_NEG_NEG] THEN\n      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN\n      REWRITE_TAC[SQRT_0; REAL_NEG_0]];\n    ALL_TAC] THEN\n  REWRITE_TAC[CEXP_EQ; CX_MUL] THEN\n  SIMP_TAC[CX_INJ; PI_NZ; COMPLEX_FIELD\n   `~(p = Cx(&0))\n    ==> (p * ii * m = p * ii + (t * n * p) * ii <=> m = t * n + Cx(&1))`] THEN\n  REWRITE_TAC[GSYM CX_ADD; GSYM CX_MUL] THEN DISCH_THEN(LABEL_TAC \"*\") THEN\n  SUBGOAL_THEN\n   `?n. !z. z IN {z | norm(z) = &1} ==> (m:complex->complex)(z) = n`\n  MP_TAC THENL\n   [MATCH_MP_TAC CONTINUOUS_DISCRETE_RANGE_CONSTANT THEN CONJ_TAC THENL\n     [ONCE_REWRITE_TAC[NORM_ARITH `norm z = dist(vec 0,z)`] THEN\n      SIMP_TAC[GSYM sphere; CONNECTED_SPHERE; DIMINDEX_2; LE_REFL];\n      ALL_TAC] THEN\n    CONJ_TAC THENL\n     [EXPAND_TAC \"m\" THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN\n      SIMP_TAC[CONTINUOUS_ON_CONST; COMPLEX_ENTIRE; II_NZ; CX_INJ; PI_NZ] THEN\n      MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THENL\n       [ALL_TAC;\n        MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_ON_COMPOSE) THEN\n        CONJ_TAC THENL\n         [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[linear] THEN\n          CONJ_TAC THEN VECTOR_ARITH_TAC;\n          REWRITE_TAC[GSYM IMAGE_o]]] THEN\n      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP\n       (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN\n      SIMP_TAC[SUBSET; FORALL_IN_IMAGE; NORM_NEG; IN_CBALL;\n               COMPLEX_SUB_LZERO; dist; IN_ELIM_THM; REAL_LE_REFL];\n      ALL_TAC] THEN\n    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN\n    DISCH_TAC THEN EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN\n    X_GEN_TAC `w:complex` THEN STRIP_TAC THEN\n    REMOVE_THEN \"*\" (fun th -> MP_TAC(SPEC `w:complex` th) THEN\n                               MP_TAC(SPEC `z:complex` th)) THEN\n    ASM_REWRITE_TAC[] THEN\n    REPEAT(DISCH_THEN(CHOOSE_THEN\n     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN\n    REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN\n    MATCH_MP_TAC(REAL_ARITH\n     `~(abs(x - y) < &1) ==> &1 <= abs((&2 * x + &1) - (&2 * y + &1))`) THEN\n    ASM_SIMP_TAC[GSYM REAL_EQ_INTEGERS] THEN ASM_MESON_TAC[];\n    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `v:complex`)] THEN\n  SUBGOAL_THEN\n    `?n. integer n /\\ !z:complex. norm z = &1 ==> m z = Cx(&2 * n + &1)`\n  MP_TAC THENL\n   [REMOVE_THEN \"*\" (MP_TAC o SPEC `Cx(&1)`) THEN\n    ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN ASM_MESON_TAC[];\n    ALL_TAC] THEN\n  DISCH_THEN(X_CHOOSE_THEN `n:real` MP_TAC) THEN EXPAND_TAC \"m\" THEN\n  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN\n  DISCH_THEN(fun th -> MP_TAC(SPEC `--Cx(&1)` th) THEN\n                        MP_TAC(SPEC `Cx(&1)` th)) THEN\n  REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_NEG_NEG] THEN\n  REWRITE_TAC[complex_div; COMPLEX_SUB_RDISTRIB] THEN\n  MATCH_MP_TAC(COMPLEX_RING\n   `~(z = Cx(&0)) ==> a - b = z ==> ~(b - a = z)`) THEN\n  REWRITE_TAC[CX_INJ; REAL_ARITH `&2 * n + &1 = &0 <=> n = --(&1 / &2)`] THEN\n  UNDISCH_TAC `integer n` THEN GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN\n  SIMP_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[integer] THEN\n  REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_DIV; REAL_ABS_NUM] THEN\n  REWRITE_TAC[REAL_ARITH `a / &2 = n <=> a = &2 * n`] THEN\n  REWRITE_TAC[NOT_EXISTS_THM; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN\n  GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN\n  REWRITE_TAC[EVEN_MULT; ARITH]";
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The Borsuk-Ulam theorem for a general sphere.                             *)
(* ------------------------------------------------------------------------- *)

let BORSUK_ULAM = Miz3_inline.prove
 (`!f:real^3->real^2 a r.
        &0 <= r /\ f continuous_on {z | norm(z - a) = r}
        ==> ?x. norm(x) = r /\ f(a + x) = f(a - x)`,
  ("@binding:Examples/borsuk.ml:169:4:BORSUK_ULAM:0", {miz|!(f:real^3->real^2) a r. (&0 <= r /\ f continuous_on {z | norm (z - a) = r}
==> (exists x. norm x = r /\ f (a + x) = f (a - x)))
proof
  let f be real^3->real^2;
  let a be real^3;
  let r be real;
  assume &0 <= r /\ f continuous_on {z | norm (z - a) = r} [hyp];
  &0 <= r [part] by MESON_TAC, hyp;
  f continuous_on {z | norm (z - a) = r} [part2] by MESON_TAC, hyp;
  (\x. f (a + r % x)) continuous_on {x | norm x = &1} [first]
  proof
    forall x. norm x = &1 ==> norm ((a + r % x) - a) = r [sufficient6] by (ASM_SIMP_TAC [VECTOR_ADD_SUB; NORM_MUL] THEN ASM_REAL_ARITH_TAC), part, part2;
    IMAGE (\x. a + r % x) {x | norm x = &1} SUBSET {z | norm (z - a) = r} [sufficient5] by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM], sufficient6;
    f continuous_on IMAGE (\x. a + r % x) {x | norm x = &1} [sufficient4] by FIRST_ASSUM
      ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] CONTINUOUS_ON_SUBSET))), part, part2, sufficient5;
    (\x. a + r % x) continuous_on {x | norm x = &1} /\
    f continuous_on IMAGE (\x. a + r % x) {x | norm x = &1} [sufficient3] by SIMP_TAC
      [CONTINUOUS_ON_ADD;
      CONTINUOUS_ON_CONST;
      CONTINUOUS_ON_CMUL;
      CONTINUOUS_ON_ID], part, part2, sufficient4;
  qed by MATCH_MP_TAC (REWRITE_RULE [o_DEF] CONTINUOUS_ON_COMPOSE), sufficient3;
  (exists x. norm x = &1 /\ f (a + r % --x) = f (a + r % x))
  ==> (exists x. norm x = r /\ f (a + x) = f (a - x)) [second]
  proof
    now [sufficient7]
      let x be real^3;
      assume norm x = &1 [hyp2];
      assume f (a + r % --x) = f (a + r % x) [hyp3];
      thus exists x. norm x = r /\ f (a + x) = f (a - x)
      proof
        take r % x;
        norm (r % x) = r [sufficient8] by (ASM_SIMP_TAC [VECTOR_ADD_SUB; NORM_MUL] THEN ASM_REAL_ARITH_TAC), part, part2, hyp2, hyp3;
      qed by ASM_REWRITE_TAC [VECTOR_ARITH `a - r % x:real^3 = a + r % --x`], part, part2, hyp2, hyp3, sufficient8;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `x:real^3` STRIP_ASSUME_TAC), part, part2, sufficient7;
  ((\x. f (a + r % x)) continuous_on {x | norm x = &1}
   ==> (exists x. norm x = &1 /\ f (a + r % --x) = f (a + r % x)))
  ==> (exists x. norm x = r /\ f (a + x) = f (a - x)) [sufficient2] by ANTS_TAC, part, part2, first, second;
  ((\x. f (a + r % x)) continuous_on {x | norm x = &1}
   ==> (exists x.
            norm x = &1 /\
            (\x. f (a + r % x)) (--x) = (\x. f (a + r % x)) x))
  ==> (exists x. norm x = r /\ f (a + x) = f (a - x)) [sufficient] by REWRITE_TAC [], sufficient2;
qed by MP_TAC (SPEC `\x. (f:real^3->real^2) (a + r % x)` THEOREM_1), part, part2, sufficient;
|miz}));;

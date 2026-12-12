(* ========================================================================= *)
(* Formalization of Alain Connes's paper "A new proof of Morley's theorem".  *)
(* ========================================================================= *)

needs "Library/iter.ml";;
needs "Multivariate/geom.ml";;

(* ------------------------------------------------------------------------- *)
(* Reflection about the line[0,e^{i t}]                                      *)
(* ------------------------------------------------------------------------- *)

let reflect2d = new_definition
 `reflect2d t = rotate2d t o cnj o rotate2d(--t)`;;

let REFLECT2D_COMPOSE = Miz3_inline.prove
 (`!s t. reflect2d s o reflect2d t = rotate2d (&2 * (s - t))`,
  ("@binding:100/morley.ml:15:4:REFLECT2D_COMPOSE:0", {miz|forall s t. reflect2d s o reflect2d t = rotate2d (&2 * (s - t))
proof
  forall s t x.
      rotate2d s
      (cnj (rotate2d (--s) (rotate2d t (cnj (rotate2d (--t) x))))) =
      rotate2d (&2 * (s - t)) x [sufficient]
  proof
    let s t be real;
    let x be real^2;
    cexp (((ii * Cx s + -- --(ii * Cx s)) + --(ii * Cx t)) + --(ii * Cx t)) =
    cexp (ii * Cx (&2) * Cx (s - t)) [sufficient7] by (AP_TERM_TAC THEN SIMPLE_COMPLEX_ARITH_TAC);
    cexp (((ii * Cx s + --ii * Cx (--s)) + --ii * Cx t) + ii * Cx (--t)) =
    cexp (ii * Cx (&2 * (s - t))) [sufficient6] by REWRITE_TAC [CX_NEG; COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG; CX_MUL], sufficient7;
    ((cexp (ii * Cx s) * cexp (--ii * Cx (--s))) * cexp (--ii * Cx t)) *
    cexp (ii * Cx (--t)) =
    cexp (ii * Cx (&2 * (s - t))) [sufficient5] by REWRITE_TAC [GSYM CEXP_ADD], sufficient6;
    (*)
    (((cexp (ii * Cx s) * cexp (--ii * Cx (--s))) * cexp (--ii * Cx t)) *
     cexp (ii * Cx (--t))) =
    (*) (cexp (ii * Cx (&2 * (s - t)))) [sufficient4] by AP_TERM_TAC, sufficient5;
    (((cexp (ii * Cx s) * cexp (--ii * Cx (--s))) * cexp (--ii * Cx t)) *
     cexp (ii * Cx (--t))) *
    x =
    cexp (ii * Cx (&2 * (s - t))) * x [sufficient3] by AP_THM_TAC, sufficient4;
    cexp (ii * Cx s) *
    cexp (cnj ii * cnj (Cx (--s))) *
    cexp (cnj ii * cnj (Cx t)) *
    cexp (ii * Cx (--t)) *
    x =
    cexp (ii * Cx (&2 * (s - t))) * x [sufficient2] by REWRITE_TAC [CNJ_II; CNJ_CX; CNJ_NEG; COMPLEX_MUL_ASSOC], sufficient3;
  qed by REWRITE_TAC [ROTATE2D_COMPLEX; CNJ_CEXP; CNJ_MUL; CNJ_CNJ], sufficient2;
qed by REWRITE_TAC [FUN_EQ_THM; o_THM; reflect2d], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Rotation about point "a" by angle "t".                                    *)
(* ------------------------------------------------------------------------- *)

let rotate_about = new_definition
 `rotate_about a t x = a + rotate2d t (x - a)`;;

(* ------------------------------------------------------------------------- *)
(* Reflection across line (a,b).                                             *)
(* ------------------------------------------------------------------------- *)

let reflect_across = new_definition
 `reflect_across (a,b) x = a + reflect2d (Arg(b - a)) (x - a)`;;

let REFLECT_ACROSS_COMPOSE = Miz3_inline.prove
 (`!a b c.
        ~(b = a) /\ ~(c = a)
        ==> reflect_across(a,b) o reflect_across(a,c) =
            rotate_about a (&2 * Arg((b - a) / (c - a)))`,
  ("@binding:100/morley.ml:38:4:REFLECT_ACROSS_COMPOSE:0", {miz|forall a b c.
    ~(b = a) /\ ~(c = a)
    ==> reflect_across (a,b) o reflect_across (a,c) =
        rotate_about a (&2 * Arg ((b - a) / (c - a)))
proof
  let a b c be real^2;
  assume ~(b = a) /\ ~(c = a) [hyp];
  forall x.
      a + rotate2d (&2 * (Arg (b - a) - Arg (c - a))) (x - a) =
      a + rotate2d (&2 * Arg ((b - a) / (c - a))) (x - a) [sufficient3]
  proof
    let x be real^2;
    rotate2d (&2 * (Arg (b - a) - Arg (c - a))) (x - a) =
    rotate2d (&2 * Arg ((b - a) / (c - a))) (x - a) [sufficient4] by (REWRITE_TAC [REAL_MUL_2; ROTATE2D_ADD] THEN ASM_SIMP_TAC [ROTATE2D_SUB_ARG; COMPLEX_SUB_0]), hyp;
  qed by AP_TERM_TAC, sufficient4;
  forall x.
      a + reflect2d (Arg (b - a)) (reflect2d (Arg (c - a)) (x - a)) =
      a + rotate2d (&2 * Arg ((b - a) / (c - a))) (x - a) [sufficient2] by REWRITE_TAC [REWRITE_RULE [FUN_EQ_THM; o_THM] REFLECT2D_COMPOSE], sufficient3;
  forall x.
      a +
      reflect2d (Arg (b - a)) ((a + reflect2d (Arg (c - a)) (x - a)) - a) =
      a + rotate2d (&2 * Arg ((b - a) / (c - a))) (x - a) [sufficient] by REWRITE_TAC [VECTOR_ARITH `(a + x) - a:real^N = x`], sufficient2;
qed by REWRITE_TAC [reflect_across; FUN_EQ_THM; o_THM; rotate_about], sufficient;
|miz}));;

let REFLECT_ACROSS_COMPOSE_ANGLE = Miz3_inline.prove
 (`!a b c.
        ~(b = a) /\ ~(c = a) /\ &0 <= Im((c - a) / (b - a))
        ==> reflect_across(a,c) o reflect_across(a,b) =
            rotate_about a (&2 * angle(c,a,b))`,
  ("@binding:100/morley.ml:51:4:REFLECT_ACROSS_COMPOSE_ANGLE:0", {miz|forall a b c.
    ~(b = a) /\ ~(c = a) /\ &0 <= Im ((c - a) / (b - a))
    ==> reflect_across (a,c) o reflect_across (a,b) =
        rotate_about a (&2 * angle (c,a,b))
proof
  let a b c be real^2;
  assume ~(b = a) /\ ~(c = a) /\ &0 <= Im ((c - a) / (b - a)) [hyp];
  reflect_across (a,c) o reflect_across (a,b) =
  rotate_about a (&2 * angle (b,a,c)) [sufficient] by ASM_SIMP_TAC [REFLECT_ACROSS_COMPOSE; angle; VECTOR_ANGLE_ARG; COMPLEX_SUB_0; REAL_SUB_ARG; ARG_LE_PI], hyp;
qed by ONCE_REWRITE_TAC [ANGLE_SYM], sufficient;
|miz}));;

let REFLECT_ACROSS_COMPOSE_INVOLUTION = Miz3_inline.prove
 (`!a b. ~(a = b) ==> reflect_across(a,b) o reflect_across(a,b) = I`,
  ("@binding:100/morley.ml:61:4:REFLECT_ACROSS_COMPOSE_INVOLUTION:0", {miz|forall a b.
    ~(a = b) ==> reflect_across (a,b) o reflect_across (a,b) = I
proof
  forall (a :real^2) b.
      ~((a :real^2) = b)
      ==> (forall x. (a :real^2) + x - (a :real^2) = x) [sufficient3]
  proof
    let a b be real^2;
    assume ~(a = b) [hyp];
    let x be real^2;
  qed by VECTOR_ARITH_TAC, hyp;
  forall a b. ~(a = b) ==> (forall x. a + rotate2d (&0) (x - a) = I x) [sufficient2] by REWRITE_TAC [ROTATE2D_ZERO; I_THM], sufficient3;
  forall a b. ~(a = b) ==> rotate_about a (&2 * Arg (Cx (&1))) = I [sufficient] by REWRITE_TAC [ARG_NUM; REAL_MUL_RZERO; rotate_about; FUN_EQ_THM], sufficient2;
qed by SIMP_TAC [REFLECT_ACROSS_COMPOSE; COMPLEX_DIV_REFL; COMPLEX_SUB_0], sufficient;
|miz}));;

let REFLECT_ACROSS_SYM = Miz3_inline.prove
 (`!a b. reflect_across(a,b) = reflect_across(b,a)`,
  ("@binding:100/morley.ml:68:4:REFLECT_ACROSS_SYM:0", {miz|forall a b. reflect_across (a,b) = reflect_across (b,a)
proof
  let a b be real^2;
  cases;
  suppose a = b [case_hyp];
  qed by ASM_REWRITE_TAC [], case_hyp;
  suppose ~(a = b) [case_hyp2];
    cexp (ii * Cx (Arg (b - a))) = (b - a) / Cx (norm (b - a)) /\
    cexp (ii * Cx (Arg (a - b))) = (a - b) / Cx (norm (a - b)) [first]
    proof
      thus cexp (ii * Cx (Arg (b - a))) = (b - a) / Cx (norm (b - a))
      proof
        ~(Cx (norm (b - a)) = Cx (&0)) /\
        Cx (norm (b - a)) * cexp (ii * Cx (Arg (b - a))) = b - a [sufficient5] by ASM_REWRITE_TAC [GSYM ARG; CX_INJ; NORM_EQ_0; VECTOR_SUB_EQ], case_hyp2;
      qed by MATCH_MP_TAC
        (COMPLEX_FIELD `~(a = Cx(&0)) /\ a * b = c ==> b = c / a`), sufficient5;
      thus cexp (ii * Cx (Arg (a - b))) = (a - b) / Cx (norm (a - b))
      proof
        ~(Cx (norm (a - b)) = Cx (&0)) /\
        Cx (norm (a - b)) * cexp (ii * Cx (Arg (a - b))) = a - b [sufficient4] by ASM_REWRITE_TAC [GSYM ARG; CX_INJ; NORM_EQ_0; VECTOR_SUB_EQ], case_hyp2;
      qed by MATCH_MP_TAC
        (COMPLEX_FIELD `~(a = Cx(&0)) /\ a * b = c ==> b = c / a`), sufficient4;
    end;
    forall x.
        a +
        (b - a) / Cx (norm (b - a)) *
        (b - a) / Cx (norm (b - a)) *
        cnj (x - a) =
        b +
        (a - b) / Cx (norm (a - b)) *
        (a - b) / Cx (norm (a - b)) *
        cnj (x - b) [second]
    proof
      now [sufficient8]
        let z be real^2;
        thus a + ((b - a) / Cx (norm (b - a))) pow 2 * cnj (z - a) =
        b + ((a - b) / Cx (norm (b - a))) pow 2 * cnj (z - b)
        proof
          (cnj b - cnj a) * (b - a) = Cx (norm (b - a)) pow 2 /\
          ~(Cx (norm (b - a)) = Cx (&0)) [sufficient12] by (REWRITE_TAC [GSYM CNJ_SUB; COMPLEX_MUL_CNJ; CX_INJ] THEN ASM_REWRITE_TAC [COMPLEX_NORM_ZERO; COMPLEX_SUB_0]), case_hyp2;
          b - a = ((b - a) * inv (Cx (norm (b - a)))) pow 2 * (cnj b - cnj a) [sufficient11] by MATCH_MP_TAC
            (COMPLEX_FIELD
               `(b' - a') * (b - a) = n pow 2 /\ ~(n = Cx(&0))
                ==> b - a = ((b - a) * inv n) pow 2 * (b' - a')`), sufficient12;
          b - a =
          ((b - a) * inv (Cx (norm (b - a)))) pow 2 * (cnj (z - a) - cnj (z - b)) [sufficient10] by REWRITE_TAC
            [CNJ_SUB; COMPLEX_RING `(z - a) - (z - b):complex = b - a`], sufficient11;
          a + ((b - a) * inv (Cx (norm (b - a)))) pow 2 * cnj (z - a) =
          b + ((a - b) * inv (Cx (norm (b - a)))) pow 2 * cnj (z - b) [sufficient9] by MATCH_MP_TAC
            (COMPLEX_RING
               `b - a = ((b - a) * n) pow 2 * (cnj za - cnj zb)
                ==> a + ((b - a) * n) pow 2 * cnj za =
                    b + ((a - b) * n) pow 2 * cnj zb`), sufficient10;
        qed by REWRITE_TAC [complex_div], sufficient9;
      end;
      forall x.
          a + ((b - a) / Cx (norm (b - a))) pow 2 * cnj (x - a) =
          b + ((a - b) / Cx (norm (b - a))) pow 2 * cnj (x - b) [sufficient7] by X_GEN_TAC `z:complex`, case_hyp2, sufficient8;
      forall x.
          a + ((b - a) / Cx (norm (b - a))) pow 2 * cnj (x - a) =
          b + ((a - b) / Cx (norm (a - b))) pow 2 * cnj (x - b) [sufficient6] by SUBST1_TAC (ISPECL [`a:complex`; `b:complex`] NORM_SUB), case_hyp2, sufficient7;
    qed by REWRITE_TAC [COMPLEX_RING `a * a * cnj b = a pow 2 * cnj b`], sufficient6;
    forall x.
        a +
        cexp (ii * Cx (Arg (b - a))) *
        cexp (ii * Cx (Arg (b - a))) *
        cnj (x - a) =
        b +
        cexp (ii * Cx (Arg (a - b))) *
        cexp (ii * Cx (Arg (a - b))) *
        cnj (x - b) [sufficient3] by SUBGOAL_THEN
      `cexp(ii * Cx(Arg(b - a))) = (b - a) / Cx(norm(b - a)) /\
                    cexp(ii * Cx(Arg(a - b))) = (a - b) / Cx(norm(a - b))`
      (CONJUNCTS_THEN SUBST1_TAC), case_hyp2, first, second;
    forall x.
        a +
        cexp (ii * Cx (Arg (b - a))) *
        cexp (--ii * Cx (--Arg (b - a))) *
        cnj (x - a) =
        b +
        cexp (ii * Cx (Arg (a - b))) *
        cexp (--ii * Cx (--Arg (a - b))) *
        cnj (x - b) [sufficient2] by REWRITE_TAC [CX_NEG; COMPLEX_RING `--ii * --z = ii * z`], sufficient3;
    forall x.
        a + rotate2d (Arg (b - a)) (cnj (rotate2d (--Arg (b - a)) (x - a))) =
        b + rotate2d (Arg (a - b)) (cnj (rotate2d (--Arg (a - b)) (x - b))) [sufficient] by REWRITE_TAC [ROTATE2D_COMPLEX; CNJ_CEXP; CNJ_MUL; CNJ_CX; CNJ_II], sufficient2;
  qed by REWRITE_TAC [FUN_EQ_THM; reflect_across; reflect2d; o_THM], sufficient;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some additional lemmas.                                                   *)
(* ------------------------------------------------------------------------- *)

let ITER_ROTATE_ABOUT = Miz3_inline.prove
 (`!n a t. ITER n (rotate_about a t) = rotate_about a (&n * t)`,
  ("@binding:100/morley.ml:99:4:ITER_ROTATE_ABOUT:0", {miz|forall n a t. ITER n (rotate_about a t) = rotate_about a (&n * t)
proof
  forall a t x.
      ITER 0 (rotate_about a t) x = a + rotate2d (&0 * t) (x - a) [base] by REWRITE_TAC [ITER_ALT; REAL_MUL_LZERO; ROTATE2D_ZERO; VECTOR_ARITH `a + x - a:real^N = x`; GSYM REAL_OF_NUM_SUC];
  now [step]
    let n be num;
    assume forall a t x.
        ITER n (rotate_about a t) x = a + rotate2d (&n * t) (x - a) [hyp];
    thus forall a t x.
        ITER (SUC n) (rotate_about a t) x =
        a + rotate2d (&(SUC n) * t) (x - a)
    proof
      forall a t x.
          a + rotate2d (&n * t) (rotate_about a t x - a) =
          a + rotate2d (&n * t) (rotate2d (&1 * t) (x - a)) [sufficient4]
      proof
        let a be real^2;
        let t be real;
        let x be real^2;
        rotate_about a t x - a = rotate2d (&1 * t) (x - a) [sufficient6] by (REWRITE_TAC [rotate_about; REAL_MUL_LID] THEN VECTOR_ARITH_TAC), hyp;
        rotate2d (&n * t) (rotate_about a t x - a) =
        rotate2d (&n * t) (rotate2d (&1 * t) (x - a)) [sufficient5] by AP_TERM_TAC, sufficient6;
      qed by AP_TERM_TAC, sufficient5;
      forall a t x.
          ITER n (rotate_about a t) (rotate_about a t x) =
          a + rotate2d ((&n + &1) * t) (x - a) [sufficient3] by ASM_REWRITE_TAC [REAL_ADD_RDISTRIB; ROTATE2D_ADD], hyp, sufficient4;
      forall a t x.
          ITER n (rotate_about a t) (rotate_about a t x) =
          a + rotate2d (&(SUC n) * t) (x - a) [sufficient2] by REWRITE_TAC
        [VECTOR_ARITH `a + x - a:real^N = x`; GSYM REAL_OF_NUM_SUC], sufficient3;
    qed by REWRITE_TAC [ITER_ALT; REAL_MUL_LZERO; ROTATE2D_ZERO], sufficient2;
  end;
  forall n a t x.
      ITER n (rotate_about a t) x = a + rotate2d (&n * t) (x - a) [sufficient] by INDUCT_TAC, base, step;
qed by REWRITE_TAC [FUN_EQ_THM; rotate_about], sufficient;
|miz}));;

let REAL_LE_IM_DIV_CYCLIC = Miz3_inline.prove
 (`!a b c. &0 <= Im ((c - a) / (b - a)) <=> &0 <= Im((a - b) / (c - b))`,
  ("@binding:100/morley.ml:109:4:REAL_LE_IM_DIV_CYCLIC:0", {miz|forall a b c.
    &0 <= Im ((c - a) / (b - a)) <=> &0 <= Im ((a - b) / (c - b))
proof
  forall a b c.
      &0 <= Im ((c - a) * cnj (b - a)) <=>
      &0 <= Im ((a - b) * cnj (c - b)) [sufficient] by (REWRITE_TAC [complex_mul; IM; IM_SUB; RE_SUB; IM_CNJ; CNJ_SUB; RE_CNJ] THEN REAL_ARITH_TAC);
qed by REWRITE_TAC [IM_COMPLEX_DIV_GE_0], sufficient;
|miz}));;

let ROTATE_ABOUT_INVERT = Miz3_inline.prove
 (`rotate_about a t w = z <=> w = rotate_about a (--t) z`,
  ("@binding:100/morley.ml:115:4:ROTATE_ABOUT_INVERT:0", {miz|parameter w a z be real^2;
parameter t be real;
rotate_about a t w = z <=> w = rotate_about a (--t) z
proof
  forall x. a + rotate2d (&0) (x - a) = x [sufficient3] by (REWRITE_TAC [ROTATE2D_ZERO] THEN VECTOR_ARITH_TAC);
  (forall x. a + rotate2d (t + --t) (x - a) = x) /\
  (forall y. a + rotate2d (--t + t) (y - a) = y) [sufficient2] by REWRITE_TAC [REAL_ADD_LINV; REAL_ADD_RINV], sufficient3;
  (forall x. rotate_about a t ((\z. rotate_about a (--t) z) x) = x) /\
  (forall y. rotate_about a (--t) ((\w. rotate_about a t w) y) = y) [sufficient] by REWRITE_TAC [rotate_about; VECTOR_ADD_SUB; GSYM ROTATE2D_ADD], sufficient2;
qed by MATCH_MP_TAC
  (MESON []
     `(!x. f(g x) = x) /\ (!y. g(f y) = y)
    ==> (f x = y <=> x = g y)`), sufficient;
|miz}));;

let ROTATE_EQ_REFLECT_LEMMA = Miz3_inline.prove
 (`!a b z t.
        ~(b = a) /\ &2 * Arg((b - a) / (z - a)) = t
        ==> rotate_about a t z = reflect_across (a,b) z`,
  ("@binding:100/morley.ml:124:4:ROTATE_EQ_REFLECT_LEMMA:0", {miz|forall a b z t.
    ~(b = a) /\ &2 * Arg ((b - a) / (z - a)) = t
    ==> rotate_about a t z = reflect_across (a,b) z
proof
  let a b z be real^2;
  let t be real;
  assume ~(b = a) /\ &2 * Arg ((b - a) / (z - a)) = t [hyp];
  ~(b = a) [part] by MESON_TAC, hyp;
  &2 * Arg ((b - a) / (z - a)) = t [part2] by MESON_TAC, hyp;
  cexp (ii * Cx t) * (z - a) =
  cexp (ii * Cx (&2) * Cx (Arg (b - a))) * cnj (z - a) [sufficient6]
  proof
    cases;
    suppose z = a [case_hyp];
    qed by ASM_REWRITE_TAC [CNJ_CX; COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL], case_hyp;
    suppose ~(z = a) [case_hyp2];
      exists n.
          integer n /\
          Arg ((b - a) / (z - a)) -
          (if Arg (z - a) <= Arg (b - a)
           then Arg ((b - a) / (z - a))
           else Arg ((b - a) / (z - a)) - &2 * pi) =
          n * pi [sufficient18]
      proof
        cases;
        suppose Arg (z - a) <= Arg (b - a) [case_hyp3];
          exists n.
              integer n /\
              Arg ((b - a) / (z - a)) - Arg ((b - a) / (z - a)) = n * pi [reduced]
          proof
            take &0;
          qed by (SIMP_TAC [INTEGER_CLOSED] THEN REAL_ARITH_TAC), part, part2, case_hyp2, case_hyp3;
        qed by REWRITE_TAC, case_hyp3, reduced;
        suppose ~(Arg (z - a) <= Arg (b - a)) [case_hyp4];
          exists n.
              integer n /\
              Arg ((b - a) / (z - a)) - (Arg ((b - a) / (z - a)) - &2 * pi) =
              n * pi [reduced2]
          proof
            take &2;
          qed by (SIMP_TAC [INTEGER_CLOSED] THEN REAL_ARITH_TAC), part, part2, case_hyp2, case_hyp4;
        qed by REWRITE_TAC, case_hyp4, reduced2;
      end;
      exists n.
          integer n /\
          Arg ((b - a) / (z - a)) - (Arg (b - a) - Arg (z - a)) = n * pi [sufficient17] by ASM_SIMP_TAC [REAL_SUB_ARG; COMPLEX_SUB_0], part, part2, case_hyp2, sufficient18;
      exists n.
          integer n /\
          Arg ((b - a) / (z - a)) + Arg (z - a) - Arg (b - a) = n * pi [sufficient16] by ONCE_REWRITE_TAC [REAL_ARITH `a + (b - c):real = a - (c - b)`], sufficient17;
      exists n.
          integer n /\
          &2 * (Arg ((b - a) / (z - a)) + Arg (z - a) - Arg (b - a)) =
          &2 * n * pi [sufficient15] by REWRITE_TAC [REAL_ARITH `&2 * a = &2 * b <=> a = b`], sufficient16;
      exists n.
          integer n /\
          &2 * Arg ((b - a) / (z - a)) + &2 * Arg (z - a) - &2 * Arg (b - a) =
          &2 * n * pi [sufficient14] by REWRITE_TAC [GSYM REAL_SUB_LDISTRIB; GSYM REAL_ADD_LDISTRIB], sufficient15;
      exists n.
          integer n /\ t + &2 * Arg (z - a) - &2 * Arg (b - a) = &2 * n * pi [sufficient13] by EXPAND_TAC "t", part, part2, case_hyp2, sufficient14;
      exists n.
          integer n /\
          Cx t + Cx (&2) * Cx (Arg (z - a)) - Cx (&2) * Cx (Arg (b - a)) =
          Cx (&2 * n * pi) [sufficient12] by REWRITE_TAC [GSYM CX_MUL; GSYM CX_SUB; GSYM CX_ADD; CX_INJ], sufficient13;
      exists n.
          integer n /\
          ii * Cx t + Cx (&2) * ii * Cx (Arg (z - a)) =
          ii * Cx (&2) * Cx (Arg (b - a)) + Cx (&2 * n * pi) * ii [sufficient11] by REWRITE_TAC
        [COMPLEX_RING
           `ii * t + Cx(&2) * ii * z = ii * u + v * ii <=>
          t + Cx(&2) * z - u = v`], sufficient12;
      cexp (ii * Cx t) * cexp (ii * Cx (Arg (z - a))) pow 2 =
      cexp (ii * Cx (&2) * Cx (Arg (b - a))) [sufficient10] by REWRITE_TAC [GSYM CEXP_ADD; GSYM CEXP_N; CEXP_EQ], sufficient11;
      cexp (ii * Cx t) *
      (Cx (norm (z - a)) * cexp (ii * Cx (Arg (z - a)))) pow 2 =
      cexp (ii * Cx (&2) * Cx (Arg (b - a))) * Cx (norm (z - a)) pow 2 [sufficient9] by MATCH_MP_TAC
        (COMPLEX_RING
           `(e1:complex) * e2 pow 2 = e3 ==> e1 * (n * e2) pow 2 = e3 * n pow 2`), sufficient10;
      cexp (ii * Cx t) * (z - a) pow 2 =
      cexp (ii * Cx (&2) * Cx (Arg (b - a))) * Cx (norm (z - a)) pow 2 [sufficient8] by GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) LAND_CONV) [ARG], part, part2, case_hyp2, sufficient9;
      cexp (ii * Cx t) * (z - a) pow 2 =
      cexp (ii * Cx (&2) * Cx (Arg (b - a))) * cnj (z - a) * (z - a) [sufficient7] by REWRITE_TAC [COMPLEX_MUL_CNJ], sufficient8;
    qed by FIRST_ASSUM
      ((o) MATCH_MP_TAC
         (MATCH_MP
            (COMPLEX_RING
               `~(z = a)
        ==> c * (z - a) pow 2 = b * cnj (z - a) * (z - a)
            ==> c * (z - a) = b * cnj(z - a)`))), part, part2, case_hyp2, sufficient7;
  end;
  cexp (ii * Cx t) * (z - a) =
  cexp (ii * Cx (Arg (b - a)) + ii * Cx (Arg (b - a))) * cnj (z - a) [sufficient5] by REWRITE_TAC [COMPLEX_RING `ii * a + ii * a = ii * Cx(&2) * a`], sufficient6;
  cexp (ii * Cx t) * (z - a) =
  (cexp (ii * Cx (Arg (b - a))) * cexp (--ii * cnj (Cx (--Arg (b - a))))) *
  cnj (z - a) [sufficient4] by REWRITE_TAC
    [CNJ_CX;
    COMPLEX_MUL_LNEG;
    COMPLEX_MUL_RNEG;
    COMPLEX_NEG_NEG;
    GSYM CEXP_ADD;
    CX_NEG], sufficient5;
  cexp (ii * Cx t) * (z - a) =
  cexp (ii * Cx (Arg (b - a))) *
  cnj (cexp (ii * Cx (--Arg (b - a))) * (z - a)) [sufficient3] by REWRITE_TAC [CNJ_MUL; COMPLEX_MUL_ASSOC; CNJ_CEXP; CNJ_II], sufficient4;
  rotate2d t (z - a) = reflect2d (Arg (b - a)) (z - a) [sufficient2] by REWRITE_TAC [ROTATE2D_COMPLEX; reflect2d; o_THM], sufficient3;
  a + rotate2d t (z - a) = a + reflect2d (Arg (b - a)) (z - a) [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [rotate_about; reflect_across], sufficient;
|miz}));;

let ROTATE_EQ_REFLECT_PI_LEMMA = Miz3_inline.prove
 (`!a b z t.
        ~(b = a) /\ &2 * Arg((b - a) / (z - a)) = &4 * pi + t
        ==> rotate_about a t z = reflect_across (a,b) z`,
  ("@binding:100/morley.ml:157:4:ROTATE_EQ_REFLECT_PI_LEMMA:0", {miz|forall a b z t.
    ~(b = a) /\ &2 * Arg ((b - a) / (z - a)) = &4 * pi + t
    ==> rotate_about a t z = reflect_across (a,b) z
proof
  forall a b z t.
      ~(b = a) /\ t = &2 * Arg ((b - a) / (z - a)) + --(&4 * pi)
      ==> rotate_about a t z = reflect_across (a,b) z [sufficient]
  proof
    let a b z be real^2;
    let t be real;
    assume ~(b = a) /\ t = &2 * Arg ((b - a) / (z - a)) + --(&4 * pi) [hyp];
    exists y.
        rotate_about a (&2 * Arg ((b - a) / (z - a)) + --(&4 * pi)) z = y /\
        y = reflect_across (a,b) z [sufficient3]
    proof
      take rotate_about a (&2 * Arg ((b - a) / (z - a))) z;
      thus rotate_about a (&2 * Arg ((b - a) / (z - a)) + --(&4 * pi)) z =
      rotate_about a (&2 * Arg ((b - a) / (z - a))) z
      proof
        (Cx (inv (&1)) * Cx (-- &1 pow 4)) * (z - a) = z - a [sufficient11] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [COMPLEX_MUL_LID]), hyp;
        (Cx (inv (&1)) * (Cx (-- &1 pow 4) + ii * --Cx (&0))) * (z - a) = z - a [sufficient10] by REWRITE_TAC [COMPLEX_NEG_0; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID], sufficient11;
        (Cx (exp (-- &0)) * (Cx (cos (&4 * pi)) + ii * Cx (--sin (&4 * pi)))) *
        (z - a) =
        z - a [sufficient9] by REWRITE_TAC [SIN_NPI; COS_NPI; REAL_EXP_NEG; REAL_EXP_0; CX_NEG], sufficient10;
        cexp (ii * Cx (--(&4 * pi))) * (z - a) = z - a [sufficient8] by REWRITE_TAC [EULER; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX; COS_NEG; SIN_NEG], sufficient9;
        rotate2d (--(&4 * pi)) (z - a) = z - a [sufficient7] by REWRITE_TAC [ROTATE2D_COMPLEX], sufficient8;
        rotate2d (&2 * Arg ((b - a) / (z - a)))
        (rotate2d (--(&4 * pi)) (z - a)) =
        rotate2d (&2 * Arg ((b - a) / (z - a))) (z - a) [sufficient6] by AP_TERM_TAC, sufficient7;
        a +
        rotate2d (&2 * Arg ((b - a) / (z - a)))
        (rotate2d (--(&4 * pi)) (z - a)) =
        a + rotate2d (&2 * Arg ((b - a) / (z - a))) (z - a) [sufficient5] by AP_TERM_TAC, sufficient6;
      qed by REWRITE_TAC [rotate_about; ROTATE2D_ADD], sufficient5;
      thus rotate_about a (&2 * Arg ((b - a) / (z - a))) z =
      reflect_across (a,b) z
      proof
        ~(b = a) /\ &2 * Arg ((b - a) / (z - a)) = &2 * Arg ((b - a) / (z - a)) [sufficient4] by ASM_REWRITE_TAC [], hyp;
      qed by MATCH_MP_TAC ROTATE_EQ_REFLECT_LEMMA, sufficient4;
    end;
    rotate_about a (&2 * Arg ((b - a) / (z - a)) + --(&4 * pi)) z =
    reflect_across (a,b) z [sufficient2] by MATCH_MP_TAC EQ_TRANS, sufficient3;
  qed by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by REWRITE_TAC
  [REAL_ARITH `a = &4 * pi + t <=> t = a + --(&4 * pi)`], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Algebraic characterization of equilateral triangle.                       *)
(* ------------------------------------------------------------------------- *)

let EQUILATERAL_TRIANGLE_ALGEBRAIC = Miz3_inline.prove
 (`!A B C j.
        j pow 3 = Cx(&1) /\ ~(j = Cx(&1)) /\
        A + j * B + j pow 2 * C = Cx(&0)
        ==> dist(A,B) = dist(B,C) /\ dist(C,A) = dist(B,C)`,
  ("@binding:100/morley.ml:179:4:EQUILATERAL_TRIANGLE_ALGEBRAIC:0", {miz|!A B C j.
    complex_pow j 3 = Cx (real_of_num 1) /\
    ~(j = Cx (real_of_num 1)) /\
    vector_add A
    (vector_add (complex_mul j B) (complex_mul (complex_pow j 2) C)) =
    Cx (real_of_num 0)
    ==> distance (A,B) = distance (B,C) /\
        distance (C,A) = distance (B,C) [1]
proof
  !j A B C.
      complex_pow j 3 = Cx (real_of_num 1) /\
      ~(j = Cx (real_of_num 1)) /\
      vector_add A
      (vector_add (complex_mul j B) (complex_mul (complex_pow j 2) C)) =
      Cx (real_of_num 0)
      ==> distance (A,B) = distance (B,C) /\
          distance (C,A) = distance (B,C) [2]
  proof
    let j A B C be real^2;
    vector_add A (vector_add (complex_mul j B) (complex_mul (complex_pow j 2) C)) =
    Cx (real_of_num 0)
    ==> ~(j = Cx (real_of_num 1))
    ==> complex_pow j 3 = Cx (real_of_num 1)
    ==> distance (A,B) = distance (B,C) /\ distance (C,A) = distance (B,C) [3]
    proof
      assume vector_add A
             (vector_add (complex_mul j B)
             (complex_mul (complex_pow j 2) C)) =
             Cx (real_of_num 0) [4];
      assume ~(j = Cx (real_of_num 1)) [5];
      assume complex_pow j 3 = Cx (real_of_num 1) [6];
      complex_pow j 3 = Cx (real_of_num 1)
      ==> ~(j = Cx (real_of_num 1))
      ==> vector_add A
          (vector_add (complex_mul j B)
          (complex_mul (complex_pow j 2) C)) =
          Cx (real_of_num 0)
      ==> vector_sub C A = complex_mul j (vector_sub B C) /\
          vector_sub A B =
          complex_mul (complex_pow j 2) (vector_sub B C) [7]
        from CONV_TAC COMPLEX_RING;
      vector_sub C A = complex_mul j (vector_sub B C) /\
      vector_sub A B = complex_mul (complex_pow j 2) (vector_sub B C) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,5,4,7;
      vector_norm (complex_pow j 3) = (real_of_num 1) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_NUM]),6,5,4;
      vector_norm j = (real_of_num 1)
      ==> vector_norm (complex_mul (complex_pow j 2) (vector_sub B C)) =
          vector_norm (vector_sub B C) /\
          vector_norm (complex_mul j (vector_sub B C)) =
          vector_norm (vector_sub B C) [10]
      proof
        assume vector_norm j = (real_of_num 1) [11];
        real_mul (real_pow (real_of_num 1) 2)
        (vector_norm (vector_sub B C)) =
        vector_norm (vector_sub B C) /\
        real_mul (real_of_num 1) (vector_norm (vector_sub B C)) =
        vector_norm (vector_sub B C) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COMPLEX_NORM_MUL; COMPLEX_NORM_POW]),6,5,4,11,12;
      vector_norm j = (real_of_num 1) /\
      ~real_lt (vector_norm j) (real_of_num 0)
      ==> vector_norm (complex_mul (complex_pow j 2) (vector_sub B C)) =
          vector_norm (vector_sub B C) /\
          vector_norm (complex_mul j (vector_sub B C)) =
          vector_norm (vector_sub B C) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC CONJUNCT1)),6,5,4,10;
      vector_norm (complex_pow j 3) = (real_of_num 1)
      ==> vector_norm (complex_mul (complex_pow j 2) (vector_sub B C)) =
          vector_norm (vector_sub B C) /\
          vector_norm (complex_mul j (vector_sub B C)) =
          vector_norm (vector_sub B C) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_POW; REAL_POW_EQ_1; ARITH; REAL_ABS_NORM]),6,5,4,13;
      vector_norm (complex_mul (complex_pow j 2) (vector_sub B C)) =
      vector_norm (vector_sub B C) /\
      vector_norm (complex_mul j (vector_sub B C)) =
      vector_norm (vector_sub B C) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "norm(j pow 3) = &1") MP_TAC),6,5,4,9,14;
      vector_norm (vector_sub A B) = vector_norm (vector_sub B C) /\
      vector_norm (vector_sub C A) = vector_norm (vector_sub B C) [16] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "C - A:complex = j * (B - C) /\\ A - B = j pow 2 * (B - C)")
  (CONJUNCTS_THEN SUBST1_TAC)),6,5,4,8,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [dist]),6,5,4,16;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The main algebraic lemma.                                                 *)
(* ------------------------------------------------------------------------- *)

let AFFINE_GROUP_ITER_3 = Miz3_inline.prove
 (`ITER 3 (\z. a * z + b) = (\z. a pow 3 * z + b * (Cx(&1) + a + a pow 2))`,
  ("@binding:100/morley.ml:200:4:AFFINE_GROUP_ITER_3:0", {miz|parameter b a be real^2;
ITER 3 (\z. a * z + b) =
(\z. a pow 3 * z + b * (Cx (&1) + a + a pow 2))
proof
  forall x.
      a * (a * (a * x + b) + b) + b =
      a pow SUC (SUC (SUC 0)) * x + b * (Cx (&1) + a + a pow 2) [sufficient2] by (CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING);
  ITER (SUC (SUC (SUC 0))) (\z. a * z + b) =
  (\z. a pow SUC (SUC (SUC 0)) * z + b * (Cx (&1) + a + a pow 2)) [sufficient] by REWRITE_TAC [ITER; FUN_EQ_THM], sufficient2;
qed by REWRITE_TAC [TOP_DEPTH_CONV num_CONV `3`], sufficient;
|miz}));;

let AFFINE_GROUP_COMPOSE = Miz3_inline.prove
 (`(\z. a1 * z + b1) o (\z. a2 * z + b2) =
   (\z. (a1 * a2) * z + (b1 + a1 * b2))`,
  ("@binding:100/morley.ml:206:4:AFFINE_GROUP_COMPOSE:0", {miz|parameter a2 b1 a1 b2 be real^2;
(\z. a1 * z + b1) o (\z. a2 * z + b2) =
(\z. (a1 * a2) * z + b1 + a1 * b2) by (REWRITE_TAC [o_THM; FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);
|miz}));;

let AFFINE_GROUP_I = Miz3_inline.prove
 (`I = (\z. Cx(&1) * z + Cx(&0))`,
  ("@binding:100/morley.ml:211:4:AFFINE_GROUP_I:0", {miz|I = (\z. Cx (&1) * z + Cx (&0)) by (REWRITE_TAC [I_THM; FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);
|miz}));;

let AFFINE_GROUP_EQ = Miz3_inline.prove
 (`!a b a' b. (\z. a * z + b) = (\z. a' * z + b') <=> a = a' /\ b = b'`,
  ("@binding:100/morley.ml:215:4:AFFINE_GROUP_EQ:0", {miz|parameter b' be real^2;
!a (b:?1839901) a' b. ((\z. a * z + b) = (\z. a' * z + b') <=> a = a' /\ b = b')
proof
  let a be real^2;
  let b be ?1839901;
  let a' b be real^2;
  (\z. a * z + b) = (\z. a' * z + b') ==> a = a' /\ b = b' [forward]
  proof
    (forall x. a * x + b = a' * x + b') ==> a = a' /\ b = b' [sufficient]
    proof
      assume forall x. a * x + b = a' * x + b' [hyp];
      a * Cx (&0) + b = a' * Cx (&0) + b' [fact] by SPEC `Cx(&0)`, hyp;
      a * Cx (&1) + b = a' * Cx (&1) + b' [fact2] by SPEC `Cx(&1)`, hyp;
      a * Cx (&1) + b = a' * Cx (&1) + b'
      ==> a * Cx (&0) + b = a' * Cx (&0) + b'
      ==> a = a' /\ b = b' [sufficient3] by CONV_TAC COMPLEX_RING;
      a * Cx (&0) + b = a' * Cx (&0) + b' ==> a = a' /\ b = b' [sufficient2] by MATCH_MP_TAC, sufficient3, fact2;
    qed by MATCH_MP_TAC, sufficient2, fact;
  qed by SIMP_TAC [FUN_EQ_THM], sufficient;
  a = a' /\ b = b' ==> (\z. a * z + b) = (\z. a' * z + b') [backward] by SIMP_TAC [FUN_EQ_THM];
qed by EQ_TAC, forward, backward;
|miz}));;

let AFFINE_GROUP_ROTATE_ABOUT = Miz3_inline.prove
 (`!a t. rotate_about a t =
         (\z. cexp(ii * Cx(t)) * z + (Cx(&1) - cexp(ii * Cx(t))) * a)`,
  ("@binding:100/morley.ml:222:4:AFFINE_GROUP_ROTATE_ABOUT:0", {miz|forall a t.
    rotate_about a t =
    (\z. cexp (ii * Cx t) * z + (Cx (&1) - cexp (ii * Cx t)) * a) by (REWRITE_TAC [rotate_about; FUN_EQ_THM; ROTATE2D_COMPLEX] THEN CONV_TAC COMPLEX_RING);
|miz}));;

let ALGEBRAIC_LEMMA = Miz3_inline.prove
 (`!a1 a2 a3 b1 b2 b3 A B C.
        (\z. a3 * z + b3) ((\z. a1 * z + b1) B) = B /\
        (\z. a1 * z + b1) ((\z. a2 * z + b2) C) = C /\
        (\z. a2 * z + b2) ((\z. a3 * z + b3) A) = A /\
        ITER 3 (\z. a1 * z + b1) o ITER 3 (\z. a2 * z + b2) o
        ITER 3 (\z. a3 * z + b3) = I /\
        ~(a1 * a2 * a3 = Cx(&1)) /\
        ~(a1 * a2 = Cx(&1)) /\
        ~(a2 * a3 = Cx(&1)) /\
        ~(a3 * a1 = Cx(&1))
        ==> (a1 * a2 * a3) pow 3 = Cx (&1) /\
            ~(a1 * a2 * a3 = Cx (&1)) /\
            C + (a1 * a2 * a3) * A + (a1 * a2 * a3) pow 2 * B = Cx(&0)`,
  ("@binding:100/morley.ml:228:4:ALGEBRAIC_LEMMA:0", {miz|!a1 a2 a3 b1 b2 b3 A B C.
    (\z. vector_add (complex_mul a3 z) b3)
    ((\z. vector_add (complex_mul a1 z) b1) B) =
    B /\
    (\z. vector_add (complex_mul a1 z) b1)
    ((\z. vector_add (complex_mul a2 z) b2) C) =
    C /\
    (\z. vector_add (complex_mul a2 z) b2)
    ((\z. vector_add (complex_mul a3 z) b3) A) =
    A /\
    ITER 3 (\z. vector_add (complex_mul a1 z) b1) o
    ITER 3 (\z. vector_add (complex_mul a2 z) b2) o
    ITER 3 (\z. vector_add (complex_mul a3 z) b3) =
    I /\
    ~(complex_mul a1 (complex_mul a2 a3) = Cx (real_of_num 1)) /\
    ~(complex_mul a1 a2 = Cx (real_of_num 1)) /\
    ~(complex_mul a2 a3 = Cx (real_of_num 1)) /\
    ~(complex_mul a3 a1 = Cx (real_of_num 1))
    ==> complex_pow (complex_mul a1 (complex_mul a2 a3)) 3 =
        Cx (real_of_num 1) /\
        ~(complex_mul a1 (complex_mul a2 a3) = Cx (real_of_num 1)) /\
        vector_add C
        (vector_add
         (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
        (complex_mul
         (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
        B)) =
        Cx (real_of_num 0) [1]
proof
  !b1 b2 b3 C A a1 a2 a3 B.
      vector_add (complex_mul a3 (vector_add (complex_mul a1 B) b1)) b3 =
      B /\
      vector_add (complex_mul a1 (vector_add (complex_mul a2 C) b2)) b1 =
      C /\
      vector_add (complex_mul a2 (vector_add (complex_mul a3 A) b3)) b2 =
      A /\
      (complex_mul (complex_pow a1 3)
       (complex_mul (complex_pow a2 3) (complex_pow a3 3)) =
       Cx (real_of_num 1) /\
       vector_add
       (complex_mul b1
       (vector_add (Cx (real_of_num 1))
       (vector_add a1 (complex_pow a1 2))))
       (complex_mul (complex_pow a1 3)
       (vector_add
        (complex_mul b2
        (vector_add (Cx (real_of_num 1))
        (vector_add a2 (complex_pow a2 2))))
       (complex_mul (complex_pow a2 3)
       (complex_mul b3
       (vector_add (Cx (real_of_num 1))
       (vector_add a3 (complex_pow a3 2))))))) =
       Cx (real_of_num 0)) /\
      ~(complex_mul a1 (complex_mul a2 a3) = Cx (real_of_num 1)) /\
      ~(complex_mul a1 a2 = Cx (real_of_num 1)) /\
      ~(complex_mul a2 a3 = Cx (real_of_num 1)) /\
      ~(complex_mul a3 a1 = Cx (real_of_num 1))
      ==> complex_pow (complex_mul a1 (complex_mul a2 a3)) 3 =
          Cx (real_of_num 1) /\
          ~(complex_mul a1 (complex_mul a2 a3) = Cx (real_of_num 1)) /\
          vector_add C
          (vector_add
           (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
          (complex_mul
           (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
          B)) =
          Cx (real_of_num 0) [2]
  proof
    let b1 b2 b3 C A a1 a2 a3 B be real^2;
    ~(complex_mul a3 a1 = Cx (real_of_num 1))
    ==> ~(complex_mul a2 a3 = Cx (real_of_num 1))
    ==> ~(complex_mul a1 a2 = Cx (real_of_num 1))
    ==> ~(complex_mul a1 (complex_mul a2 a3) = Cx (real_of_num 1))
    ==> vector_add
    (complex_mul b1
    (vector_add (Cx (real_of_num 1)) (vector_add a1 (complex_pow a1 2))))
    (complex_mul (complex_pow a1 3)
    (vector_add
    (complex_mul b2
    (vector_add (Cx (real_of_num 1)) (vector_add a2 (complex_pow a2 2))))
    (complex_mul (complex_pow a2 3)
    (complex_mul b3
    (vector_add (Cx (real_of_num 1)) (vector_add a3 (complex_pow a3 2))))))) =
    Cx (real_of_num 0)
    ==> complex_mul (complex_pow a1 3)
    (complex_mul (complex_pow a2 3) (complex_pow a3 3)) =
    Cx (real_of_num 1)
    ==> vector_add (complex_mul a2 (vector_add (complex_mul a3 A) b3)) b2 = A
    ==> vector_add (complex_mul a1 (vector_add (complex_mul a2 C) b2)) b1 = C
    ==> vector_add (complex_mul a3 (vector_add (complex_mul a1 B) b1)) b3 = B
    ==> complex_pow (complex_mul a1 (complex_mul a2 a3)) 3 = Cx (real_of_num 1) /\
    ~(complex_mul a1 (complex_mul a2 a3) = Cx (real_of_num 1)) /\
    vector_add C
    (vector_add (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
    (complex_mul (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2) B)) =
    Cx (real_of_num 0) [3]
    proof
      assume ~(complex_mul a3 a1 = Cx (real_of_num 1)) [4];
      assume ~(complex_mul a2 a3 = Cx (real_of_num 1)) [5];
      assume ~(complex_mul a1 a2 = Cx (real_of_num 1)) [6];
      assume ~(complex_mul a1 (complex_mul a2 a3) = Cx (real_of_num 1)) [7];
      assume vector_add
             (complex_mul b1
             (vector_add (Cx (real_of_num 1))
             (vector_add a1 (complex_pow a1 2))))
             (complex_mul (complex_pow a1 3)
             (vector_add
              (complex_mul b2
              (vector_add (Cx (real_of_num 1))
              (vector_add a2 (complex_pow a2 2))))
             (complex_mul (complex_pow a2 3)
             (complex_mul b3
             (vector_add (Cx (real_of_num 1))
             (vector_add a3 (complex_pow a3 2))))))) =
             Cx (real_of_num 0) [8];
      assume complex_mul (complex_pow a1 3)
             (complex_mul (complex_pow a2 3) (complex_pow a3 3)) =
             Cx (real_of_num 1) [9];
      assume vector_add
             (complex_mul a2 (vector_add (complex_mul a3 A) b3))
             b2 =
             A [10];
      assume vector_add
             (complex_mul a1 (vector_add (complex_mul a2 C) b2))
             b1 =
             C [11];
      assume vector_add
             (complex_mul a3 (vector_add (complex_mul a1 B) b1))
             b3 =
             B [12];
      vector_add (complex_mul a3 (vector_add (complex_mul a1 B) b1)) b3 =
      B
      ==> vector_add
          (complex_mul a1 (vector_add (complex_mul a2 C) b2))
          b1 =
          C
      ==> vector_add
          (complex_mul a2 (vector_add (complex_mul a3 A) b3))
          b2 =
          A
      ==> complex_mul (complex_pow a1 3)
          (complex_mul (complex_pow a2 3) (complex_pow a3 3)) =
          Cx (real_of_num 1)
      ==> vector_add
          (complex_mul b1
          (vector_add (Cx (real_of_num 1))
          (vector_add a1 (complex_pow a1 2))))
          (complex_mul (complex_pow a1 3)
          (vector_add
           (complex_mul b2
           (vector_add (Cx (real_of_num 1))
           (vector_add a2 (complex_pow a2 2))))
          (complex_mul (complex_pow a2 3)
          (complex_mul b3
          (vector_add (Cx (real_of_num 1))
          (vector_add a3 (complex_pow a3 2))))))) =
          Cx (real_of_num 0)
      ==> ~(complex_mul a1 (complex_mul a2 a3) = Cx (real_of_num 1))
      ==> ~(complex_mul a1 a2 = Cx (real_of_num 1))
      ==> ~(complex_mul a2 a3 = Cx (real_of_num 1))
      ==> ~(complex_mul a3 a1 = Cx (real_of_num 1))
      ==> complex_pow (complex_mul a1 (complex_mul a2 a3)) 3 =
          Cx (real_of_num 1) [13] from CONV_TAC COMPLEX_RING;
      complex_pow (complex_mul a1 (complex_mul a2 a3)) 3 =
      Cx (real_of_num 1) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),12,11,10,9,8,7,6,5,4,13;
      complex_mul (complex_pow a1 3)
      (complex_mul (complex_pow a2 3) (complex_pow a3 3)) =
      Cx (real_of_num 1)
      ==> ~(complex_mul a1 (complex_mul a2 a3) = Cx (real_of_num 1))
      ==> ~(complex_mul a1 a2 = Cx (real_of_num 1))
      ==> ~(complex_mul a2 a3 = Cx (real_of_num 1))
      ==> ~(complex_mul a3 a1 = Cx (real_of_num 1))
      ==> vector_add
          (vector_add
           (complex_mul b1
           (vector_add (Cx (real_of_num 1))
           (vector_add a1 (complex_pow a1 2))))
          (complex_mul (complex_pow a1 3)
          (vector_add
           (complex_mul b2
           (vector_add (Cx (real_of_num 1))
           (vector_add a2 (complex_pow a2 2))))
          (complex_mul (complex_pow a2 3)
          (complex_mul b3
          (vector_add (Cx (real_of_num 1))
          (vector_add a3 (complex_pow a3 2))))))))
          (complex_mul (complex_mul a1 (complex_mul a2 a3))
          (complex_mul (complex_pow a1 2)
          (complex_mul a2
          (complex_mul
           (vector_sub a1 (complex_mul a1 (complex_mul a2 a3)))
          (complex_mul
           (vector_sub a2 (complex_mul a1 (complex_mul a2 a3)))
          (complex_mul
           (vector_sub a3 (complex_mul a1 (complex_mul a2 a3)))
          (vector_add
           (complex_div (vector_add (complex_mul a1 b2) b1)
           (vector_sub (Cx (real_of_num 1)) (complex_mul a2 a1)))
          (vector_add
           (complex_mul (complex_mul a1 (complex_mul a2 a3))
           (complex_div (vector_add (complex_mul a2 b3) b2)
           (vector_sub (Cx (real_of_num 1)) (complex_mul a3 a2))))
          (complex_mul
           (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
          (complex_div (vector_add (complex_mul a3 b1) b3)
          (vector_sub (Cx (real_of_num 1)) (complex_mul a1 a3)))))))))))) =
          Cx (real_of_num 0) [15] from CONV_TAC COMPLEX_FIELD;
      vector_add
      (vector_add
       (complex_mul b1
       (vector_add (Cx (real_of_num 1))
       (vector_add a1 (complex_pow a1 2))))
      (complex_mul (complex_pow a1 3)
      (vector_add
       (complex_mul b2
       (vector_add (Cx (real_of_num 1))
       (vector_add a2 (complex_pow a2 2))))
      (complex_mul (complex_pow a2 3)
      (complex_mul b3
      (vector_add (Cx (real_of_num 1))
      (vector_add a3 (complex_pow a3 2))))))))
      (complex_mul (complex_mul a1 (complex_mul a2 a3))
      (complex_mul (complex_pow a1 2)
      (complex_mul a2
      (complex_mul (vector_sub a1 (complex_mul a1 (complex_mul a2 a3)))
      (complex_mul (vector_sub a2 (complex_mul a1 (complex_mul a2 a3)))
      (complex_mul (vector_sub a3 (complex_mul a1 (complex_mul a2 a3)))
      (vector_add
       (complex_div (vector_add (complex_mul a1 b2) b1)
       (vector_sub (Cx (real_of_num 1)) (complex_mul a2 a1)))
      (vector_add
       (complex_mul (complex_mul a1 (complex_mul a2 a3))
       (complex_div (vector_add (complex_mul a2 b3) b2)
       (vector_sub (Cx (real_of_num 1)) (complex_mul a3 a2))))
      (complex_mul (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
      (complex_div (vector_add (complex_mul a3 b1) b3)
      (vector_sub (Cx (real_of_num 1)) (complex_mul a1 a3)))))))))))) =
      Cx (real_of_num 0) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),9,7,6,5,4,15;
      complex_mul (complex_mul a1 (complex_mul a2 a3))
      (complex_mul (complex_pow a1 2)
      (complex_mul a2
      (complex_mul (vector_sub a1 (complex_mul a1 (complex_mul a2 a3)))
      (complex_mul (vector_sub a2 (complex_mul a1 (complex_mul a2 a3)))
      (complex_mul (vector_sub a3 (complex_mul a1 (complex_mul a2 a3)))
      (vector_add
       (complex_div (vector_add (complex_mul a1 b2) b1)
       (vector_sub (Cx (real_of_num 1)) (complex_mul a2 a1)))
      (vector_add
       (complex_mul (complex_mul a1 (complex_mul a2 a3))
       (complex_div (vector_add (complex_mul a2 b3) b2)
       (vector_sub (Cx (real_of_num 1)) (complex_mul a3 a2))))
      (complex_mul (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
      (complex_div (vector_add (complex_mul a3 b1) b3)
      (vector_sub (Cx (real_of_num 1)) (complex_mul a1 a3))))))))))) =
      Cx (real_of_num 0) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (COMPLEX_RING
           (parse_term "s = Cx(&0) ==> s + t = Cx(&0) ==> t = Cx(&0)"))))),9,8,7,6,5,4,16;
      (~(complex_mul a1 a3 = Cx (real_of_num 1))
       ==> B =
           complex_div (vector_add (complex_mul a3 b1) b3)
           (vector_sub (Cx (real_of_num 1)) (complex_mul a1 a3)))
      ==> (~(complex_mul a2 a1 = Cx (real_of_num 1))
           ==> C =
               complex_div (vector_add (complex_mul a1 b2) b1)
               (vector_sub (Cx (real_of_num 1)) (complex_mul a2 a1)))
      ==> (~(complex_mul a3 a2 = Cx (real_of_num 1))
           ==> A =
               complex_div (vector_add (complex_mul a2 b3) b2)
               (vector_sub (Cx (real_of_num 1)) (complex_mul a3 a2)))
      ==> complex_mul (complex_mul a1 (complex_mul a2 a3))
          (complex_mul (complex_pow a1 2)
          (complex_mul a2
          (complex_mul
           (vector_sub a1 (complex_mul a1 (complex_mul a2 a3)))
          (complex_mul
           (vector_sub a2 (complex_mul a1 (complex_mul a2 a3)))
          (complex_mul
           (vector_sub a3 (complex_mul a1 (complex_mul a2 a3)))
          (vector_add C
          (vector_add
           (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
          (complex_mul
           (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
          B)))))))) =
          Cx (real_of_num 0) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT
  (thenl_ ANTS_TAC [ASM_MESON_TAC [COMPLEX_MUL_SYM]; DISCH_THEN SUBST1_TAC])),9,8,7,6,5,4,17;
      complex_mul (complex_mul a1 (complex_mul a2 a3))
      (complex_mul (complex_pow a1 2)
      (complex_mul a2
      (complex_mul (vector_sub a1 (complex_mul a1 (complex_mul a2 a3)))
      (complex_mul (vector_sub a2 (complex_mul a1 (complex_mul a2 a3)))
      (complex_mul (vector_sub a3 (complex_mul a1 (complex_mul a2 a3)))
      (vector_add C
      (vector_add (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
      (complex_mul (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
      B)))))))) =
      Cx (real_of_num 0) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC
        (MATCH_MP
           (COMPLEX_FIELD
              (parse_term
                 "a3 * (a1 * B + b1) + b3 = B\n      ==> ~(a1 * a3 = Cx(&1))\n          ==> B = (a3 * b1 + b3) / (Cx(&1) - a1 * a3)")))))),12,11,10,9,8,7,6,5,4,18;
      vector_add (complex_mul a3 (vector_add (complex_mul a1 B) b1)) b3 =
      B
      ==> vector_add
          (complex_mul a1 (vector_add (complex_mul a2 C) b2))
          b1 =
          C
      ==> vector_add
          (complex_mul a2 (vector_add (complex_mul a3 A) b3))
          b2 =
          A
      ==> complex_mul (complex_pow a1 3)
          (complex_mul (complex_pow a2 3) (complex_pow a3 3)) =
          Cx (real_of_num 1)
      ==> vector_add
          (complex_mul b1
          (vector_add (Cx (real_of_num 1))
          (vector_add a1 (complex_pow a1 2))))
          (complex_mul (complex_pow a1 3)
          (vector_add
           (complex_mul b2
           (vector_add (Cx (real_of_num 1))
           (vector_add a2 (complex_pow a2 2))))
          (complex_mul (complex_pow a2 3)
          (complex_mul b3
          (vector_add (Cx (real_of_num 1))
          (vector_add a3 (complex_pow a3 2))))))) =
          Cx (real_of_num 0)
      ==> ~(complex_mul a1 (complex_mul a2 a3) = Cx (real_of_num 1))
      ==> ~(complex_mul a1 a2 = Cx (real_of_num 1))
      ==> ~(complex_mul a2 a3 = Cx (real_of_num 1))
      ==> ~(complex_mul a3 a1 = Cx (real_of_num 1))
      ==> (a1 = Cx (real_of_num 0) \/
           a2 = Cx (real_of_num 0) \/
           a3 = Cx (real_of_num 0)) \/
          complex_pow a1 2 = Cx (real_of_num 0) \/
          a2 = Cx (real_of_num 0) \/
          vector_sub a1 (complex_mul a1 (complex_mul a2 a3)) =
          Cx (real_of_num 0) \/
          vector_sub a2 (complex_mul a1 (complex_mul a2 a3)) =
          Cx (real_of_num 0) \/
          vector_sub a3 (complex_mul a1 (complex_mul a2 a3)) =
          Cx (real_of_num 0) \/
          vector_add C
          (vector_add
           (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
          (complex_mul
           (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
          B)) =
          Cx (real_of_num 0)
      ==> vector_add C
          (vector_add
           (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
          (complex_mul
           (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
          B)) =
          Cx (real_of_num 0) [20] from CONV_TAC COMPLEX_FIELD;
      (a1 = Cx (real_of_num 0) \/
       a2 = Cx (real_of_num 0) \/
       a3 = Cx (real_of_num 0)) \/
      complex_pow a1 2 = Cx (real_of_num 0) \/
      a2 = Cx (real_of_num 0) \/
      vector_sub a1 (complex_mul a1 (complex_mul a2 a3)) =
      Cx (real_of_num 0) \/
      vector_sub a2 (complex_mul a1 (complex_mul a2 a3)) =
      Cx (real_of_num 0) \/
      vector_sub a3 (complex_mul a1 (complex_mul a2 a3)) =
      Cx (real_of_num 0) \/
      vector_add C
      (vector_add (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
      (complex_mul (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
      B)) =
      Cx (real_of_num 0)
      ==> vector_add C
          (vector_add
           (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
          (complex_mul
           (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
          B)) =
          Cx (real_of_num 0) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),12,11,10,9,8,7,6,5,4,20;
      complex_mul (complex_mul a1 (complex_mul a2 a3))
      (complex_mul (complex_pow a1 2)
      (complex_mul a2
      (complex_mul (vector_sub a1 (complex_mul a1 (complex_mul a2 a3)))
      (complex_mul (vector_sub a2 (complex_mul a1 (complex_mul a2 a3)))
      (complex_mul (vector_sub a3 (complex_mul a1 (complex_mul a2 a3)))
      (vector_add C
      (vector_add (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
      (complex_mul (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
      B)))))))) =
      Cx (real_of_num 0)
      ==> vector_add C
          (vector_add
           (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
          (complex_mul
           (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
          B)) =
          Cx (real_of_num 0) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_ENTIRE]),12,11,10,9,8,7,6,5,4,21;
      vector_add C
      (vector_add (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
      (complex_mul (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
      B)) =
      Cx (real_of_num 0) [23] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(a1 * a2 * a3) * a1 pow 2 * a2 *\n    (a1 - a1 * a2 * a3) * (a2 - a1 * a2 * a3) * (a3 - a1 * a2 * a3) *\n    (C + (a1 * a2 * a3) * A + (a1 * a2 * a3) pow 2 * B) = Cx(&0)")
  MP_TAC),12,11,10,9,8,7,6,5,4,19,22;
      complex_pow (complex_mul a1 (complex_mul a2 a3)) 3 =
      Cx (real_of_num 1) /\
      vector_add C
      (vector_add (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
      (complex_mul (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
      B)) =
      Cx (real_of_num 0) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),12,11,10,9,8,7,6,5,4,14,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,9,8,7,6,5,4,24;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !a1 a2 a3 b1 b2 b3 A B C.
      vector_add (complex_mul a3 (vector_add (complex_mul a1 B) b1)) b3 =
      B /\
      vector_add (complex_mul a1 (vector_add (complex_mul a2 C) b2)) b1 =
      C /\
      vector_add (complex_mul a2 (vector_add (complex_mul a3 A) b3)) b2 =
      A /\
      (complex_mul (complex_pow a1 3)
       (complex_mul (complex_pow a2 3) (complex_pow a3 3)) =
       Cx (real_of_num 1) /\
       vector_add
       (complex_mul b1
       (vector_add (Cx (real_of_num 1))
       (vector_add a1 (complex_pow a1 2))))
       (complex_mul (complex_pow a1 3)
       (vector_add
        (complex_mul b2
        (vector_add (Cx (real_of_num 1))
        (vector_add a2 (complex_pow a2 2))))
       (complex_mul (complex_pow a2 3)
       (complex_mul b3
       (vector_add (Cx (real_of_num 1))
       (vector_add a3 (complex_pow a3 2))))))) =
       Cx (real_of_num 0)) /\
      ~(complex_mul a1 (complex_mul a2 a3) = Cx (real_of_num 1)) /\
      ~(complex_mul a1 a2 = Cx (real_of_num 1)) /\
      ~(complex_mul a2 a3 = Cx (real_of_num 1)) /\
      ~(complex_mul a3 a1 = Cx (real_of_num 1))
      ==> complex_pow (complex_mul a1 (complex_mul a2 a3)) 3 =
          Cx (real_of_num 1) /\
          ~(complex_mul a1 (complex_mul a2 a3) = Cx (real_of_num 1)) /\
          vector_add C
          (vector_add
           (complex_mul (complex_mul a1 (complex_mul a2 a3)) A)
          (complex_mul
           (complex_pow (complex_mul a1 (complex_mul a2 a3)) 2)
          B)) =
          Cx (real_of_num 0) [25]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [AFFINE_GROUP_ITER_3;
  AFFINE_GROUP_COMPOSE;
  AFFINE_GROUP_I;
  AFFINE_GROUP_EQ])),25;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A tactic to avoid some duplication over cyclic permutations.              *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_PERM_SUBGOAL_THEN =
  let lemma = MESON[]
   `(!A B C P Q R a b c g1 g2 g3.
       Ant A B C P Q R a b c g1 g2 g3 ==> Cns A B C P Q R a b c g1 g2 g3)
    ==> (!A B C P Q R a b c g1 g2 g3.
           Ant A B C P Q R a b c g1 g2 g3
           ==> Ant B C A Q R P b c a g2 g3 g1)
        ==> (!A B C P Q R a b c g1 g2 g3.
                   Ant A B C P Q R a b c g1 g2 g3
                   ==> Cns A B C P Q R a b c g1 g2 g3 /\
                       Cns B C A Q R P b c a g2 g3 g1 /\
                       Cns C A B R P Q c a b g3 g1 g2)`
  and vars =
   [`A:complex`; `B:complex`; `C:complex`;
    `P:complex`; `Q:complex`; `R:complex`;
    `a:real`; `b:real`; `c:real`;
    `g1:complex->complex`; `g2:complex->complex`; `g3:complex->complex`] in
  fun t ttac (asl,w) ->
      let asm = list_mk_conj (map (concl o snd) (rev asl)) in
      let gnw = list_mk_forall(vars,mk_imp(asm,t)) in
      let th1 = MATCH_MP lemma (ASSUME gnw) in
      let tm1 = fst(dest_imp(concl th1)) in
      let th2 = REWRITE_CONV[INSERT_AC; CONJ_ACI; ANGLE_SYM; EQ_SYM_EQ] tm1 in
      let th3 = DISCH_ALL(MP th1 (EQT_ELIM th2)) in
      (MP_TAC th3 THEN ANTS_TAC THENL
        [POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC;
         DISCH_THEN(MP_TAC o SPEC_ALL) THEN ANTS_TAC THENL
          [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           DISCH_THEN(CONJUNCTS_THEN2 ttac MP_TAC) THEN
           DISCH_THEN(CONJUNCTS_THEN ttac)]]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Morley's theorem a la Connes.                                             *)
(* ------------------------------------------------------------------------- *)

let MORLEY = Miz3_inline.prove
 (`!A B C:real^2 P Q R.
     ~collinear{A,B,C} /\ {P,Q,R} SUBSET convex hull {A,B,C} /\
     angle(A,B,R) = angle(A,B,C) / &3 /\
     angle(B,A,R) = angle(B,A,C) / &3 /\
     angle(B,C,P) = angle(B,C,A) / &3 /\
     angle(C,B,P) = angle(C,B,A) / &3 /\
     angle(C,A,Q) = angle(C,A,B) / &3 /\
     angle(A,C,Q) = angle(A,C,B) / &3
     ==> dist(R,P) = dist(P,Q) /\ dist(Q,R) = dist(P,Q)`,
  ("@binding:100/morley.ml:301:4:MORLEY:0", {miz|!(A :real^2) B C P Q R.
    ~collinear {(A :real^2), B, C} /\
    {P, Q, R} SUBSET convex hull {(A :real^2), B, C} /\
    angle ((A :real^2),B,R) =
    real_div (angle ((A :real^2),B,C)) (real_of_num 3) /\
    angle (B,(A :real^2),R) =
    real_div (angle (B,(A :real^2),C)) (real_of_num 3) /\
    angle (B,C,P) = real_div (angle (B,C,(A :real^2))) (real_of_num 3) /\
    angle (C,B,P) = real_div (angle (C,B,(A :real^2))) (real_of_num 3) /\
    angle (C,(A :real^2),Q) =
    real_div (angle (C,(A :real^2),B)) (real_of_num 3) /\
    angle ((A :real^2),C,Q) =
    real_div (angle ((A :real^2),C,B)) (real_of_num 3)
    ==> distance (R,P) = distance (P,Q) /\
        distance (Q,R) = distance (P,Q) [1]
proof
  !B C A.
      real_le (real_of_num 0)
      (Im (complex_div (vector_sub C A) (vector_sub B A))) \/
      real_le (real_of_num 0)
      (Im (complex_div (vector_sub B A) (vector_sub C A))) [2]
  proof
    let B C A be real^2;
    real_le (real_of_num 0) (Im (complex_div (vector_sub C A) (vector_sub B A))) \/
    real_le (Im (complex_div (vector_sub C A) (vector_sub B A))) (real_of_num 0) [3]
      by REAL_ARITH_TAC;
    real_le (real_of_num 0) (Im (complex_div (vector_sub C A) (vector_sub B A))) \/
    real_le (Im (complex_inv (complex_div (vector_sub B A) (vector_sub C A))))
    (real_of_num 0) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMPLEX_INV_DIV]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM IM_COMPLEX_INV_LE_0]),4;
  !A B C.
      real_le (real_of_num 0)
      (Im (complex_div (vector_sub C A) (vector_sub B A))) \/
      real_le (real_of_num 0)
      (Im (complex_div (vector_sub B A) (vector_sub C A))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !(A :real^2) B C.
      (!P Q R.
           ~collinear {(A :real^2), B, C} /\
           {P, Q, R} SUBSET convex hull {(A :real^2), B, C} /\
           angle ((A :real^2),B,R) =
           real_div (angle ((A :real^2),B,C)) (real_of_num 3) /\
           angle (B,(A :real^2),R) =
           real_div (angle (B,(A :real^2),C)) (real_of_num 3) /\
           angle (B,C,P) =
           real_div (angle (B,C,(A :real^2))) (real_of_num 3) /\
           angle (C,B,P) =
           real_div (angle (C,B,(A :real^2))) (real_of_num 3) /\
           angle (C,(A :real^2),Q) =
           real_div (angle (C,(A :real^2),B)) (real_of_num 3) /\
           angle ((A :real^2),C,Q) =
           real_div (angle ((A :real^2),C,B)) (real_of_num 3)
           ==> distance (R,P) = distance (P,Q) /\
               distance (Q,R) = distance (P,Q))
      ==> (!P Q R.
               ~collinear {(A :real^2), C, B} /\
               {P, Q, R} SUBSET convex hull {(A :real^2), C, B} /\
               angle ((A :real^2),C,R) =
               real_div (angle ((A :real^2),C,B)) (real_of_num 3) /\
               angle (C,(A :real^2),R) =
               real_div (angle (C,(A :real^2),B)) (real_of_num 3) /\
               angle (C,B,P) =
               real_div (angle (C,B,(A :real^2))) (real_of_num 3) /\
               angle (B,C,P) =
               real_div (angle (B,C,(A :real^2))) (real_of_num 3) /\
               angle (B,(A :real^2),Q) =
               real_div (angle (B,(A :real^2),C)) (real_of_num 3) /\
               angle ((A :real^2),B,Q) =
               real_div (angle ((A :real^2),B,C)) (real_of_num 3)
               ==> distance (R,P) = distance (P,Q) /\
                   distance (Q,R) = distance (P,Q)) [6]
  proof
    let A B C be real^2;
    (!P Q R.
    ~collinear {A, B, C} /\
    {P, Q, R} SUBSET convex hull {A, B, C} /\
    angle (A,B,R) = real_div (angle (A,B,C)) (real_of_num 3) /\
    angle (B,A,R) = real_div (angle (B,A,C)) (real_of_num 3) /\
    angle (B,C,P) = real_div (angle (B,C,A)) (real_of_num 3) /\
    angle (C,B,P) = real_div (angle (C,B,A)) (real_of_num 3) /\
    angle (C,A,Q) = real_div (angle (C,A,B)) (real_of_num 3) /\
    angle (A,C,Q) = real_div (angle (A,C,B)) (real_of_num 3)
    ==> distance (R,P) = distance (P,Q) /\ distance (Q,R) = distance (P,Q))
    ==> (!P Q R.
    ~collinear {A, C, B} /\
    {P, Q, R} SUBSET convex hull {A, C, B} /\
    angle (A,C,R) = real_div (angle (A,C,B)) (real_of_num 3) /\
    angle (C,A,R) = real_div (angle (C,A,B)) (real_of_num 3) /\
    angle (C,B,P) = real_div (angle (C,B,A)) (real_of_num 3) /\
    angle (B,C,P) = real_div (angle (B,C,A)) (real_of_num 3) /\
    angle (B,A,Q) = real_div (angle (B,A,C)) (real_of_num 3) /\
    angle (A,B,Q) = real_div (angle (A,B,C)) (real_of_num 3)
    ==> distance (R,P) = distance (P,Q) /\
       distance (Q,R) = distance (P,Q)) [7]
    proof
      assume !P Q R.
                 ~collinear {A, B, C} /\
                 {P, Q, R} SUBSET convex hull {A, B, C} /\
                 angle (A,B,R) =
                 real_div (angle (A,B,C)) (real_of_num 3) /\
                 angle (B,A,R) =
                 real_div (angle (B,A,C)) (real_of_num 3) /\
                 angle (B,C,P) =
                 real_div (angle (B,C,A)) (real_of_num 3) /\
                 angle (C,B,P) =
                 real_div (angle (C,B,A)) (real_of_num 3) /\
                 angle (C,A,Q) =
                 real_div (angle (C,A,B)) (real_of_num 3) /\
                 angle (A,C,Q) =
                 real_div (angle (A,C,B)) (real_of_num 3)
                 ==> distance (R,P) = distance (P,Q) /\
                     distance (Q,R) = distance (P,Q) [8];
      !R P Q.
          ~collinear {A, C, B} /\
          {P, Q, R} SUBSET convex hull {A, C, B} /\
          angle (A,C,R) = real_div (angle (A,C,B)) (real_of_num 3) /\
          angle (C,A,R) = real_div (angle (C,A,B)) (real_of_num 3) /\
          angle (C,B,P) = real_div (angle (C,B,A)) (real_of_num 3) /\
          angle (B,C,P) = real_div (angle (B,C,A)) (real_of_num 3) /\
          angle (B,A,Q) = real_div (angle (B,A,C)) (real_of_num 3) /\
          angle (A,B,Q) = real_div (angle (A,B,C)) (real_of_num 3)
          ==> distance (R,P) = distance (P,Q) /\
              distance (Q,R) = distance (P,Q) [9]
      proof
        let R P Q be real^2;
        (~collinear {A, B, C} /\
         {P, Q, R} SUBSET convex hull {A, B, C} /\
         angle (A,B,Q) = real_div (angle (A,B,C)) (real_of_num 3) /\
         angle (B,A,Q) = real_div (angle (B,A,C)) (real_of_num 3) /\
         angle (B,C,P) = real_div (angle (A,C,B)) (real_of_num 3) /\
         angle (C,B,P) = real_div (angle (A,B,C)) (real_of_num 3) /\
         angle (C,A,R) = real_div (angle (B,A,C)) (real_of_num 3) /\
         angle (A,C,R) = real_div (angle (A,C,B)) (real_of_num 3)
         ==> distance (P,Q) = distance (P,R) /\
             distance (Q,R) = distance (P,R))
        ==> ~collinear {A, B, C} /\
            {P, Q, R} SUBSET convex hull {A, B, C} /\
            angle (A,C,R) = real_div (angle (A,C,B)) (real_of_num 3) /\
            angle (C,A,R) = real_div (angle (B,A,C)) (real_of_num 3) /\
            angle (C,B,P) = real_div (angle (A,B,C)) (real_of_num 3) /\
            angle (B,C,P) = real_div (angle (A,C,B)) (real_of_num 3) /\
            angle (B,A,Q) = real_div (angle (B,A,C)) (real_of_num 3) /\
            angle (A,B,Q) = real_div (angle (A,B,C)) (real_of_num 3)
        ==> distance (P,R) = distance (P,Q) /\
            distance (Q,R) = distance (P,Q) [10] from MESON_TAC [];
        (~collinear {A, B, C} /\
         {P, R, Q} SUBSET convex hull {A, B, C} /\
         angle (A,B,Q) = real_div (angle (A,B,C)) (real_of_num 3) /\
         angle (B,A,Q) = real_div (angle (B,A,C)) (real_of_num 3) /\
         angle (B,C,P) = real_div (angle (B,C,A)) (real_of_num 3) /\
         angle (C,B,P) = real_div (angle (C,B,A)) (real_of_num 3) /\
         angle (C,A,R) = real_div (angle (C,A,B)) (real_of_num 3) /\
         angle (A,C,R) = real_div (angle (A,C,B)) (real_of_num 3)
         ==> distance (Q,P) = distance (P,R) /\
             distance (R,Q) = distance (P,R))
        ==> ~collinear {A, B, C} /\
            {P, Q, R} SUBSET convex hull {A, B, C} /\
            angle (A,C,R) = real_div (angle (A,C,B)) (real_of_num 3) /\
            angle (C,A,R) = real_div (angle (B,A,C)) (real_of_num 3) /\
            angle (C,B,P) = real_div (angle (A,B,C)) (real_of_num 3) /\
            angle (B,C,P) = real_div (angle (A,C,B)) (real_of_num 3) /\
            angle (B,A,Q) = real_div (angle (B,A,C)) (real_of_num 3) /\
            angle (A,B,Q) = real_div (angle (A,B,C)) (real_of_num 3)
        ==> distance (P,R) = distance (P,Q) /\
            distance (Q,R) = distance (P,Q) [11]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ANGLE_SYM; DIST_SYM; INSERT_AC]),10;
        ~collinear {A, B, C} /\
        {P, Q, R} SUBSET convex hull {A, B, C} /\
        angle (A,C,R) = real_div (angle (A,C,B)) (real_of_num 3) /\
        angle (C,A,R) = real_div (angle (B,A,C)) (real_of_num 3) /\
        angle (C,B,P) = real_div (angle (A,B,C)) (real_of_num 3) /\
        angle (B,C,P) = real_div (angle (A,C,B)) (real_of_num 3) /\
        angle (B,A,Q) = real_div (angle (B,A,C)) (real_of_num 3) /\
        angle (A,B,Q) = real_div (angle (A,B,C)) (real_of_num 3)
        ==> distance (P,R) = distance (P,Q) /\
            distance (Q,R) = distance (P,Q) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "P:real^2"; parse_term "R:real^2"; parse_term "Q:real^2"]))),8,11;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ANGLE_SYM; DIST_SYM; INSERT_AC]),8,12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "P:real^2"; parse_term "Q:real^2"; parse_term "R:real^2"]),8,9;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),7;
  !A C B.
      real_le (real_of_num 0)
      (Im (complex_div (vector_sub C A) (vector_sub B A)))
      ==> (!P Q R.
               ~collinear {A, B, C} /\
               {P, Q, R} SUBSET convex hull {A, B, C} /\
               angle (A,B,R) = real_div (angle (A,B,C)) (real_of_num 3) /\
               angle (B,A,R) = real_div (angle (B,A,C)) (real_of_num 3) /\
               angle (B,C,P) = real_div (angle (B,C,A)) (real_of_num 3) /\
               angle (C,B,P) = real_div (angle (C,B,A)) (real_of_num 3) /\
               angle (C,A,Q) = real_div (angle (C,A,B)) (real_of_num 3) /\
               angle (A,C,Q) = real_div (angle (A,C,B)) (real_of_num 3)
               ==> distance (R,P) = distance (P,Q) /\
                   distance (Q,R) = distance (P,Q)) [13]
  proof
    let A C B be real^2;
    real_le (real_of_num 0) (Im (complex_div (vector_sub C A) (vector_sub B A)))
    ==> (!P Q R.
    ~collinear {A, B, C} /\
    {P, Q, R} SUBSET convex hull {A, B, C} /\
    angle (A,B,R) = real_div (angle (A,B,C)) (real_of_num 3) /\
    angle (B,A,R) = real_div (angle (B,A,C)) (real_of_num 3) /\
    angle (B,C,P) = real_div (angle (B,C,A)) (real_of_num 3) /\
    angle (C,B,P) = real_div (angle (C,B,A)) (real_of_num 3) /\
    angle (C,A,Q) = real_div (angle (C,A,B)) (real_of_num 3) /\
    angle (A,C,Q) = real_div (angle (A,C,B)) (real_of_num 3)
    ==> distance (R,P) = distance (P,Q) /\
       distance (Q,R) = distance (P,Q)) [14]
    proof
      assume real_le (real_of_num 0)
             (Im (complex_div (vector_sub C A) (vector_sub B A))) [15];
      !R P Q.
          ~collinear {A, B, C} /\
          {P, Q, R} SUBSET convex hull {A, B, C} /\
          angle (A,B,R) = real_div (angle (A,B,C)) (real_of_num 3) /\
          angle (B,A,R) = real_div (angle (B,A,C)) (real_of_num 3) /\
          angle (B,C,P) = real_div (angle (B,C,A)) (real_of_num 3) /\
          angle (C,B,P) = real_div (angle (C,B,A)) (real_of_num 3) /\
          angle (C,A,Q) = real_div (angle (C,A,B)) (real_of_num 3) /\
          angle (A,C,Q) = real_div (angle (A,C,B)) (real_of_num 3)
          ==> distance (R,P) = distance (P,Q) /\
              distance (Q,R) = distance (P,Q) [16]
      proof
        let R P Q be real^2;
        ~(B = C)
        ==> ~(A = C)
        ==> ~(A = B)
        ==> ~collinear {A, B, C} /\
            {P, Q, R} SUBSET convex hull {A, B, C} /\
            angle (A,B,R) = real_div (angle (A,B,C)) (real_of_num 3) /\
            angle (B,A,R) = real_div (angle (B,A,C)) (real_of_num 3) /\
            angle (B,C,P) = real_div (angle (B,C,A)) (real_of_num 3) /\
            angle (C,B,P) = real_div (angle (C,B,A)) (real_of_num 3) /\
            angle (C,A,Q) = real_div (angle (C,A,B)) (real_of_num 3) /\
            angle (A,C,Q) = real_div (angle (A,C,B)) (real_of_num 3)
        ==> distance (R,P) = distance (P,Q) /\
            distance (Q,R) = distance (P,Q) [17]
        proof
          assume ~(B = C) [18];
          assume ~(A = C) [19];
          assume ~(A = B) [20];
          angle (A,C,Q) = real_div (angle (A,C,B)) (real_of_num 3)
          ==> angle (C,A,Q) = real_div (angle (C,A,B)) (real_of_num 3)
          ==> angle (C,B,P) = real_div (angle (C,B,A)) (real_of_num 3)
          ==> angle (B,C,P) = real_div (angle (B,C,A)) (real_of_num 3)
          ==> angle (B,A,R) = real_div (angle (B,A,C)) (real_of_num 3)
          ==> angle (A,B,R) = real_div (angle (A,B,C)) (real_of_num 3)
          ==> {P, Q, R} SUBSET convex hull {A, B, C}
          ==> ~collinear {A, B, C}
          ==> distance (R,P) = distance (P,Q) /\
              distance (Q,R) = distance (P,Q) [21]
          proof
            assume angle (A,C,Q) =
                   real_div (angle (A,C,B)) (real_of_num 3) [22];
            assume angle (C,A,Q) =
                   real_div (angle (C,A,B)) (real_of_num 3) [23];
            assume angle (C,B,P) =
                   real_div (angle (C,B,A)) (real_of_num 3) [24];
            assume angle (B,C,P) =
                   real_div (angle (B,C,A)) (real_of_num 3) [25];
            assume angle (B,A,R) =
                   real_div (angle (B,A,C)) (real_of_num 3) [26];
            assume angle (A,B,R) =
                   real_div (angle (A,B,C)) (real_of_num 3) [27];
            assume {P, Q, R} SUBSET convex hull {A, B, C} [28];
            assume ~collinear {A, B, C} [29];
            real_le (real_of_num 0)
            (Im (complex_div (vector_sub B C) (vector_sub A C)))
            ==> real_le (real_of_num 0)
                (Im (complex_div (vector_sub A B) (vector_sub C B)))
            ==> distance (R,P) = distance (P,Q) /\
                distance (Q,R) = distance (P,Q) [30]
            proof
              assume real_le (real_of_num 0)
                     (Im
                     (complex_div (vector_sub B C) (vector_sub A C))) [31];
              assume real_le (real_of_num 0)
                     (Im
                     (complex_div (vector_sub A B) (vector_sub C B))) [32];
              !a.
                  real_div (angle (C,A,B)) (real_of_num 3) = a
                  ==> real_le (real_of_num 0)
                      (Im
                      (complex_div (vector_sub B C) (vector_sub A C)))
                  ==> real_le (real_of_num 0)
                      (Im
                      (complex_div (vector_sub A B) (vector_sub C B)))
                  ==> angle (A,C,Q) =
                      real_div (angle (A,C,B)) (real_of_num 3)
                  ==> angle (C,A,Q) = a
                  ==> distance (R,P) = distance (P,Q) /\
                      distance (Q,R) = distance (P,Q) [33]
              proof
                let a be real;
                assume real_div (angle (C,A,B)) (real_of_num 3) = a [34];
                assume real_le (real_of_num 0)
                       (Im
                       (complex_div (vector_sub B C) (vector_sub A C))) [35];
                assume real_le (real_of_num 0)
                       (Im
                       (complex_div (vector_sub A B) (vector_sub C B))) [36];
                assume angle (A,C,Q) =
                       real_div (angle (A,C,B)) (real_of_num 3) [37];
                assume angle (C,A,Q) = a [38];
                !b.
                    real_div (angle (A,B,C)) (real_of_num 3) = b
                    ==> real_div (angle (C,A,B)) (real_of_num 3) = a
                    ==> real_le (real_of_num 0)
                        (Im
                        (complex_div (vector_sub B C) (vector_sub A C)))
                    ==> real_le (real_of_num 0)
                        (Im
                        (complex_div (vector_sub A B) (vector_sub C B)))
                    ==> angle (A,C,Q) =
                        real_div (angle (A,C,B)) (real_of_num 3)
                    ==> angle (C,A,Q) = a
                    ==> angle (C,B,P) =
                        real_div (angle (C,B,A)) (real_of_num 3)
                    ==> angle (B,C,P) =
                        real_div (angle (B,C,A)) (real_of_num 3)
                    ==> angle (B,A,R) =
                        real_div (angle (B,A,C)) (real_of_num 3)
                    ==> angle (A,B,R) = b
                    ==> distance (R,P) = distance (P,Q) /\
                        distance (Q,R) = distance (P,Q) [39]
                proof
                  let b be real;
                  assume real_div (angle (A,B,C)) (real_of_num 3) = b [40];
                  assume real_div (angle (C,A,B)) (real_of_num 3) = a [41];
                  assume real_le (real_of_num 0)
                         (Im
                         (complex_div (vector_sub B C)
                         (vector_sub A C))) [42];
                  assume real_le (real_of_num 0)
                         (Im
                         (complex_div (vector_sub A B)
                         (vector_sub C B))) [43];
                  assume angle (A,C,Q) =
                         real_div (angle (A,C,B)) (real_of_num 3) [44];
                  assume angle (C,A,Q) = a [45];
                  assume angle (C,B,P) =
                         real_div (angle (C,B,A)) (real_of_num 3) [46];
                  assume angle (B,C,P) =
                         real_div (angle (B,C,A)) (real_of_num 3) [47];
                  assume angle (B,A,R) =
                         real_div (angle (B,A,C)) (real_of_num 3) [48];
                  assume angle (A,B,R) = b [49];
                  !c.
                      real_div (angle (B,C,A)) (real_of_num 3) = c
                      ==> real_div (angle (A,B,C)) (real_of_num 3) = b
                      ==> real_div (angle (C,A,B)) (real_of_num 3) = a
                      ==> real_le (real_of_num 0)
                          (Im
                          (complex_div (vector_sub B C)
                          (vector_sub A C)))
                      ==> real_le (real_of_num 0)
                          (Im
                          (complex_div (vector_sub A B)
                          (vector_sub C B)))
                      ==> angle (A,C,Q) =
                          real_div (angle (A,C,B)) (real_of_num 3)
                      ==> angle (C,A,Q) = a
                      ==> angle (C,B,P) =
                          real_div (angle (C,B,A)) (real_of_num 3)
                      ==> angle (B,C,P) = c
                      ==> distance (R,P) = distance (P,Q) /\
                          distance (Q,R) = distance (P,Q) [50]
                  proof
                    let c be real;
                    assume real_div (angle (B,C,A)) (real_of_num 3) = c [51];
                    assume real_div (angle (A,B,C)) (real_of_num 3) = b [52];
                    assume real_div (angle (C,A,B)) (real_of_num 3) = a [53];
                    assume real_le (real_of_num 0)
                           (Im
                           (complex_div (vector_sub B C)
                           (vector_sub A C))) [54];
                    assume real_le (real_of_num 0)
                           (Im
                           (complex_div (vector_sub A B)
                           (vector_sub C B))) [55];
                    assume angle (A,C,Q) =
                           real_div (angle (A,C,B)) (real_of_num 3) [56];
                    assume angle (C,A,Q) = a [57];
                    assume angle (C,B,P) =
                           real_div (angle (C,B,A)) (real_of_num 3) [58];
                    assume angle (B,C,P) = c [59];
                    !g1.
                        rotate_about A (real_mul (real_of_num 2) a) =
                        g1
                        ==> distance (R,P) = distance (P,Q) /\
                            distance (Q,R) = distance (P,Q) [60]
                    proof
                      let g1 be real^2->real^2;
                      assume rotate_about A
                             (real_mul (real_of_num 2) a) =
                             g1 [61];
                      !g2.
                          rotate_about B (real_mul (real_of_num 2) b) =
                          g2
                          ==> distance (R,P) = distance (P,Q) /\
                              distance (Q,R) = distance (P,Q) [62]
                      proof
                        let g2 be real^2->real^2;
                        assume rotate_about B
                               (real_mul (real_of_num 2) b) =
                               g2 [63];
                        !g3.
                            rotate_about C (real_mul (real_of_num 2) c) =
                            g3
                            ==> distance (R,P) = distance (P,Q) /\
                                distance (Q,R) = distance (P,Q) [64]
                        proof
                          let g3 be real^2->real^2;
                          assume rotate_about C
                                 (real_mul (real_of_num 2) c) =
                                 g3 [65];
                          !x.
                              reflect_across (A,C)
                              (reflect_across (A,B)
                              (reflect_across (A,B)
                              (reflect_across (B,C)
                              (reflect_across (B,C)
                              (reflect_across (A,C) x))))) =
                              x [66]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REWRITE_RULE [FUN_EQ_THM; I_THM; o_THM] REFLECT_ACROSS_COMPOSE_INVOLUTION]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65;
                          (reflect_across (A,C) o reflect_across (A,B)) o
                          (reflect_across (B,A) o reflect_across (B,C)) o
                          reflect_across (C,B) o
                          reflect_across (C,A) =
                          I [67]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM; I_THM; REFLECT_ACROSS_SYM]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,66;
                          rotate_about A
                          (real_mul (real_of_num 2) (angle (C,A,B))) o
                          rotate_about B
                          (real_mul (real_of_num 2) (angle (A,B,C))) o
                          rotate_about C
                          (real_mul (real_of_num 2) (angle (B,C,A))) =
                          I [68]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM REFLECT_ACROSS_COMPOSE_ANGLE]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,67;
                          rotate_about A
                          (real_mul (real_of_num 3)
                          (real_mul (real_of_num 2)
                          (real_div (angle (C,A,B)) (real_of_num 3)))) o
                          rotate_about B
                          (real_mul (real_of_num 3)
                          (real_mul (real_of_num 2)
                          (real_div (angle (A,B,C)) (real_of_num 3)))) o
                          rotate_about C
                          (real_mul (real_of_num 3)
                          (real_mul (real_of_num 2)
                          (real_div (angle (B,C,A)) (real_of_num 3)))) =
                          I [69]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&3 * &2 * a / &3 = &2 * a")]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,68;
                          rotate_about A
                          (real_mul (real_of_num 3)
                          (real_mul (real_of_num 2) a)) o
                          rotate_about B
                          (real_mul (real_of_num 3)
                          (real_mul (real_of_num 2) b)) o
                          rotate_about C
                          (real_mul (real_of_num 3)
                          (real_mul (real_of_num 2) c)) =
                          I [70]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["a"; "b"; "c"]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,69;
                          ITER 3
                          (rotate_about A (real_mul (real_of_num 2) a)) o
                          ITER 3
                          (rotate_about B (real_mul (real_of_num 2) b)) o
                          ITER 3
                          (rotate_about C (real_mul (real_of_num 2) c)) =
                          I [71]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ITER_ROTATE_ABOUT]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,70;
                          ITER 3 g1 o ITER 3 g2 o ITER 3 g3 = I [72]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["g1"; "g2"; "g3"]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,71;
                          ITER 3 g3 o ITER 3 g1 o ITER 3 g2 = I
                          ==> ITER 3 g2 o ITER 3 g3 o ITER 3 g1 = I
                          ==> ITER 3 g1 o ITER 3 g2 o ITER 3 g3 = I
                          ==> distance (R,P) = distance (P,Q) /\
                              distance (Q,R) = distance (P,Q) [73]
                          proof
                            assume ITER 3 g3 o ITER 3 g1 o ITER 3 g2 =
                                   I [74];
                            assume ITER 3 g2 o ITER 3 g3 o ITER 3 g1 =
                                   I [75];
                            assume ITER 3 g1 o ITER 3 g2 o ITER 3 g3 =
                                   I [76];
                            !w'' v'' u'' w' v' u' w v u.
                                R =
                                vector_add (u'' % A)
                                (vector_add (v'' % B) (w'' % C))
                                ==> real_add u'' (real_add v'' w'') =
                                    (real_of_num 1)
                                ==> real_le (real_of_num 0) w''
                                ==> real_le (real_of_num 0) v''
                                ==> real_le (real_of_num 0) u''
                                ==> Q =
                                    vector_add (u' % A)
                                    (vector_add (v' % B) (w' % C))
                                ==> real_add u' (real_add v' w') =
                                    (real_of_num 1)
                                ==> real_le (real_of_num 0) w'
                                ==> real_le (real_of_num 0) v'
                                ==> real_le (real_of_num 0) u'
                                ==> P =
                                    vector_add (u % A)
                                    (vector_add (v % B) (w % C))
                                ==> real_add u (real_add v w) =
                                    (real_of_num 1)
                                ==> real_le (real_of_num 0) w
                                ==> real_le (real_of_num 0) v
                                ==> real_le (real_of_num 0) u
                                ==> real_le (real_of_num 0)
                                    (Im
                                    (complex_div (vector_sub P B)
                                    (vector_sub C B))) [77]
                            proof
                              let w'' v'' u'' w' v' u' w v u be real;
                              assume R =
                                     vector_add (u'' % A)
                                     (vector_add (v'' % B) (w'' % C)) [78];
                              assume real_add u'' (real_add v'' w'') =
                                     (real_of_num 1) [79];
                              assume real_le (real_of_num 0) w'' [80];
                              assume real_le (real_of_num 0) v'' [81];
                              assume real_le (real_of_num 0) u'' [82];
                              assume Q =
                                     vector_add (u' % A)
                                     (vector_add (v' % B) (w' % C)) [83];
                              assume real_add u' (real_add v' w') =
                                     (real_of_num 1) [84];
                              assume real_le (real_of_num 0) w' [85];
                              assume real_le (real_of_num 0) v' [86];
                              assume real_le (real_of_num 0) u' [87];
                              assume P =
                                     vector_add (u % A)
                                     (vector_add (v % B) (w % C)) [88];
                              assume real_add u (real_add v w) =
                                     (real_of_num 1) [89];
                              assume real_le (real_of_num 0) w [90];
                              assume real_le (real_of_num 0) v [91];
                              assume real_le (real_of_num 0) u [92];
                              real_le (real_of_num 0) u /\
                              real_le (real_of_num 0)
                              (Im
                              (complex_div (vector_sub A B)
                              (vector_sub C B))) [93]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78;
                              real_le (real_of_num 0)
                              (real_mul u
                              (Im
                              (complex_div (vector_sub A B)
                              (vector_sub C B)))) [94]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,93;
                              real_le (real_of_num 0)
                              (real_add
                               (real_mul u
                               (Im
                               (complex_div (vector_sub A B)
                               (vector_sub C B))))
                              (real_mul w (real_of_num 0))) [95]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_MUL_RZERO; REAL_ADD_RID]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,94;
                              real_le (real_of_num 0)
                              (real_add
                               (Im
                               (complex_mul (Cx u)
                               (complex_div (vector_sub A B)
                               (vector_sub C B))))
                              (Im
                              (complex_mul (Cx w)
                              (complex_div (vector_sub C B)
                              (vector_sub C B))))) [96]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IM_MUL_CX; COMPLEX_DIV_REFL; COMPLEX_SUB_0; IM_CX]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,95;
                              real_le (real_of_num 0)
                              (real_add
                               (Im
                               (complex_mul (Cx u)
                               (complex_mul (vector_sub A B)
                               (complex_inv (vector_sub C B)))))
                              (Im
                              (complex_mul (Cx w)
                              (complex_mul (vector_sub C B)
                              (complex_inv (vector_sub C B)))))) [97]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM complex_div]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,96;
                              real_le (real_of_num 0)
                              (real_add
                               (Im
                               (complex_mul
                                (complex_mul (Cx u) (vector_sub A B))
                               (complex_inv (vector_sub C B))))
                              (Im
                              (complex_mul
                               (complex_mul (Cx w) (vector_sub C B))
                              (complex_inv (vector_sub C B))))) [98]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM COMPLEX_MUL_ASSOC]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,97;
                              real_le (real_of_num 0)
                              (Im
                              (complex_div
                               (vector_add (u % vector_sub A B)
                               (w % vector_sub C B))
                              (vector_sub C B))) [99]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [complex_div; COMPLEX_ADD_RDISTRIB; IM_ADD; COMPLEX_CMUL]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,98;
                              real_le (real_of_num 0)
                              (Im
                              (complex_div
                               (vector_add (u % vector_sub A B)
                               (vector_add (w % vector_sub C B)
                               (real_sub (real_add u (real_add v w))
                                (real_of_num 1) %
                                B)))
                              (vector_sub C B))) [100]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_REFL; VECTOR_MUL_LZERO; VECTOR_ADD_RID]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,99;
                              real_le (real_of_num 0)
                              (Im
                              (complex_div
                               (vector_sub
                                (vector_add (u % A)
                                (vector_add (v % B) (w % C)))
                               B)
                              (vector_sub C B))) [101]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [VECTOR_ARITH
     (parse_term
        "(u % A + v % B + w % C) - B:real^N =\n                 u % (A - B) + w % (C - B) + ((u + v + w) - &1) % B")]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,100;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,101;
                            (?u v w.
                                 (real_le (real_of_num 0) u /\
                                  real_le (real_of_num 0) v /\
                                  real_le (real_of_num 0) w /\
                                  real_add u (real_add v w) =
                                  (real_of_num 1)) /\
                                 P =
                                 vector_add (u % A)
                                 (vector_add (v % B) (w % C))) /\
                            (?u v w.
                                 (real_le (real_of_num 0) u /\
                                  real_le (real_of_num 0) v /\
                                  real_le (real_of_num 0) w /\
                                  real_add u (real_add v w) =
                                  (real_of_num 1)) /\
                                 Q =
                                 vector_add (u % A)
                                 (vector_add (v % B) (w % C))) /\
                            (?u v w.
                                 (real_le (real_of_num 0) u /\
                                  real_le (real_of_num 0) v /\
                                  real_le (real_of_num 0) w /\
                                  real_add u (real_add v w) =
                                  (real_of_num 1)) /\
                                 R =
                                 vector_add (u % A)
                                 (vector_add (v % B) (w % C)))
                            ==> real_le (real_of_num 0)
                                (Im
                                (complex_div (vector_sub P B)
                                (vector_sub C B))) [102]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,77;
                            P IN convex hull {A, B, C} /\
                            Q IN convex hull {A, B, C} /\
                            R IN convex hull {A, B, C}
                            ==> real_le (real_of_num 0)
                                (Im
                                (complex_div (vector_sub P B)
                                (vector_sub C B))) [103]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HULL_3; IN_ELIM_THM]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,102;
                            P IN convex hull {A, B, C} /\
                            {Q, R} SUBSET convex hull {A, B, C}
                            ==> real_le (real_of_num 0)
                                (Im
                                (complex_div (vector_sub P B)
                                (vector_sub C B))) [104]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,103;
                            real_le (real_of_num 0)
                            (Im
                            (complex_div (vector_sub P B)
                            (vector_sub C B))) [105]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [INSERT_SUBSET]))),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,104;
                            real_le (real_of_num 0)
                            (Im
                            (complex_div (vector_sub R A)
                            (vector_sub B A)))
                            ==> real_le (real_of_num 0)
                                (Im
                                (complex_div (vector_sub Q C)
                                (vector_sub A C)))
                            ==> real_le (real_of_num 0)
                                (Im
                                (complex_div (vector_sub P B)
                                (vector_sub C B)))
                            ==> distance (R,P) = distance (P,Q) /\
                                distance (Q,R) = distance (P,Q) [106]
                            proof
                              assume real_le (real_of_num 0)
                                     (Im
                                     (complex_div (vector_sub R A)
                                     (vector_sub B A))) [107];
                              assume real_le (real_of_num 0)
                                     (Im
                                     (complex_div (vector_sub Q C)
                                     (vector_sub A C))) [108];
                              assume real_le (real_of_num 0)
                                     (Im
                                     (complex_div (vector_sub P B)
                                     (vector_sub C B))) [109];
                              !w'' v'' u'' w' v' u' w v u.
                                  R =
                                  vector_add (u'' % A)
                                  (vector_add (v'' % B) (w'' % C))
                                  ==> real_add u'' (real_add v'' w'') =
                                      (real_of_num 1)
                                  ==> real_le (real_of_num 0) w''
                                  ==> real_le (real_of_num 0) v''
                                  ==> real_le (real_of_num 0) u''
                                  ==> Q =
                                      vector_add (u' % A)
                                      (vector_add (v' % B) (w' % C))
                                  ==> real_add u' (real_add v' w') =
                                      (real_of_num 1)
                                  ==> real_le (real_of_num 0) w'
                                  ==> real_le (real_of_num 0) v'
                                  ==> real_le (real_of_num 0) u'
                                  ==> P =
                                      vector_add (u % A)
                                      (vector_add (v % B) (w % C))
                                  ==> real_add u (real_add v w) =
                                      (real_of_num 1)
                                  ==> real_le (real_of_num 0) w
                                  ==> real_le (real_of_num 0) v
                                  ==> real_le (real_of_num 0) u
                                  ==> real_le
                                      (Im
                                      (complex_div (vector_sub P C)
                                      (vector_sub B C)))
                                      (real_of_num 0) [110]
                              proof
                                let w'' v'' u'' w' v' u' w v u be real;
                                assume R =
                                       vector_add (u'' % A)
                                       (vector_add (v'' % B) (w'' % C)) [111];
                                assume real_add u'' (real_add v'' w'') =
                                       (real_of_num 1) [112];
                                assume real_le (real_of_num 0) w'' [113];
                                assume real_le (real_of_num 0) v'' [114];
                                assume real_le (real_of_num 0) u'' [115];
                                assume Q =
                                       vector_add (u' % A)
                                       (vector_add (v' % B) (w' % C)) [116];
                                assume real_add u' (real_add v' w') =
                                       (real_of_num 1) [117];
                                assume real_le (real_of_num 0) w' [118];
                                assume real_le (real_of_num 0) v' [119];
                                assume real_le (real_of_num 0) u' [120];
                                assume P =
                                       vector_add (u % A)
                                       (vector_add (v % B) (w % C)) [121];
                                assume real_add u (real_add v w) =
                                       (real_of_num 1) [122];
                                assume real_le (real_of_num 0) w [123];
                                assume real_le (real_of_num 0) v [124];
                                assume real_le (real_of_num 0) u [125];
                                real_le
                                (Im
                                (complex_div (vector_sub A C)
                                (vector_sub B C)))
                                (real_of_num 0) [126]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM IM_COMPLEX_INV_GE_0; COMPLEX_INV_DIV]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111;
                                real_le (real_of_num 0)
                                (real_neg
                                (Im
                                (complex_div (vector_sub A C)
                                (vector_sub B C)))) [127]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&0 <= --x <=> x <= &0")]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,126;
                                real_le (real_of_num 0) u /\
                                real_le (real_of_num 0)
                                (real_neg
                                (Im
                                (complex_div (vector_sub A C)
                                (vector_sub B C)))) [128]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,127;
                                real_le (real_of_num 0)
                                (real_mul u
                                (real_neg
                                (Im
                                (complex_div (vector_sub A C)
                                (vector_sub B C))))) [129]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,128;
                                real_le
                                (real_mul u
                                (Im
                                (complex_div (vector_sub A C)
                                (vector_sub B C))))
                                (real_of_num 0) [130]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= u * --a ==> u * a <= &0"))),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,129;
                                real_le
                                (real_add (real_mul v (real_of_num 0))
                                (real_mul u
                                (Im
                                (complex_div (vector_sub A C)
                                (vector_sub B C)))))
                                (real_of_num 0) [131]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_MUL_RZERO; REAL_ADD_LID]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,130;
                                real_le
                                (real_add
                                 (Im
                                 (complex_mul (Cx v)
                                 (complex_div (vector_sub B C)
                                 (vector_sub B C))))
                                (Im
                                (complex_mul (Cx u)
                                (complex_div (vector_sub A C)
                                (vector_sub B C)))))
                                (real_of_num 0) [132]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IM_MUL_CX; COMPLEX_DIV_REFL; COMPLEX_SUB_0; IM_CX]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,131;
                                real_le
                                (real_add
                                 (Im
                                 (complex_mul (Cx v)
                                 (complex_mul (vector_sub B C)
                                 (complex_inv (vector_sub B C)))))
                                (Im
                                (complex_mul (Cx u)
                                (complex_mul (vector_sub A C)
                                (complex_inv (vector_sub B C))))))
                                (real_of_num 0) [133]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM complex_div]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,132;
                                real_le
                                (real_add
                                 (Im
                                 (complex_mul
                                  (complex_mul (Cx v) (vector_sub B C))
                                 (complex_inv (vector_sub B C))))
                                (Im
                                (complex_mul
                                 (complex_mul (Cx u) (vector_sub A C))
                                (complex_inv (vector_sub B C)))))
                                (real_of_num 0) [134]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM COMPLEX_MUL_ASSOC]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,133;
                                real_le
                                (Im
                                (complex_div
                                 (vector_add (v % vector_sub B C)
                                 (u % vector_sub A C))
                                (vector_sub B C)))
                                (real_of_num 0) [135]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [complex_div; COMPLEX_ADD_RDISTRIB; IM_ADD; COMPLEX_CMUL]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,134;
                                real_le
                                (Im
                                (complex_div
                                 (vector_add (v % vector_sub B C)
                                 (vector_add (u % vector_sub A C)
                                 (real_sub (real_add u (real_add v w))
                                  (real_of_num 1) %
                                  C)))
                                (vector_sub B C)))
                                (real_of_num 0) [136]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_REFL; VECTOR_MUL_LZERO; VECTOR_ADD_RID]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,135;
                                real_le
                                (Im
                                (complex_div
                                 (vector_sub
                                  (vector_add (u % A)
                                  (vector_add (v % B) (w % C)))
                                 C)
                                (vector_sub B C)))
                                (real_of_num 0) [137]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [VECTOR_ARITH
     (parse_term
        "(u % A + v % B + w % C) - C:real^N =\n                   v % (B - C) + u % (A - C) + ((u + v + w) - &1) % C")]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,136;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,137;
                              (?u v w.
                                   (real_le (real_of_num 0) u /\
                                    real_le (real_of_num 0) v /\
                                    real_le (real_of_num 0) w /\
                                    real_add u (real_add v w) =
                                    (real_of_num 1)) /\
                                   P =
                                   vector_add (u % A)
                                   (vector_add (v % B) (w % C))) /\
                              (?u v w.
                                   (real_le (real_of_num 0) u /\
                                    real_le (real_of_num 0) v /\
                                    real_le (real_of_num 0) w /\
                                    real_add u (real_add v w) =
                                    (real_of_num 1)) /\
                                   Q =
                                   vector_add (u % A)
                                   (vector_add (v % B) (w % C))) /\
                              (?u v w.
                                   (real_le (real_of_num 0) u /\
                                    real_le (real_of_num 0) v /\
                                    real_le (real_of_num 0) w /\
                                    real_add u (real_add v w) =
                                    (real_of_num 1)) /\
                                   R =
                                   vector_add (u % A)
                                   (vector_add (v % B) (w % C)))
                              ==> real_le
                                  (Im
                                  (complex_div (vector_sub P C)
                                  (vector_sub B C)))
                                  (real_of_num 0) [138]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,110;
                              P IN convex hull {A, B, C} /\
                              Q IN convex hull {A, B, C} /\
                              R IN convex hull {A, B, C}
                              ==> real_le
                                  (Im
                                  (complex_div (vector_sub P C)
                                  (vector_sub B C)))
                                  (real_of_num 0) [139]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONVEX_HULL_3; IN_ELIM_THM]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,138;
                              P IN convex hull {A, B, C} /\
                              {Q, R} SUBSET convex hull {A, B, C}
                              ==> real_le
                                  (Im
                                  (complex_div (vector_sub P C)
                                  (vector_sub B C)))
                                  (real_of_num 0) [140]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET]),15,20,19,18,29,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,139;
                              real_le
                              (Im
                              (complex_div (vector_sub P C)
                              (vector_sub B C)))
                              (real_of_num 0) [141]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [INSERT_SUBSET]))),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,140;
                              real_le (real_of_num 0)
                              (Im
                              (complex_div (vector_sub B C)
                              (vector_sub P C))) [142]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM IM_COMPLEX_INV_LE_0; COMPLEX_INV_DIV]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,141;
                              real_le (real_of_num 0)
                              (Im
                              (complex_div (vector_sub A B)
                              (vector_sub R B)))
                              ==> real_le (real_of_num 0)
                                  (Im
                                  (complex_div (vector_sub C A)
                                  (vector_sub Q A)))
                              ==> real_le (real_of_num 0)
                                  (Im
                                  (complex_div (vector_sub B C)
                                  (vector_sub P C)))
                              ==> distance (R,P) = distance (P,Q) /\
                                  distance (Q,R) = distance (P,Q) [143]
                              proof
                                assume real_le (real_of_num 0)
                                       (Im
                                       (complex_div (vector_sub A B)
                                       (vector_sub R B))) [144];
                                assume real_le (real_of_num 0)
                                       (Im
                                       (complex_div (vector_sub C A)
                                       (vector_sub Q A))) [145];
                                assume real_le (real_of_num 0)
                                       (Im
                                       (complex_div (vector_sub B C)
                                       (vector_sub P C))) [146];
                                !x y z.
                                    ~(real_div
                                      ((angle :real^2#real^2#real^2->real)
                                      (x,y,z))
                                      (real_of_num 3) =
                                      real_div pi (real_of_num 2)) [147]
                                proof
                                  let x y z be real^2;
                                  real_le (angle (x,y,z)) pi /\
                                  real_lt (real_of_num 0) pi [148]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ANGLE_RANGE; PI_POS]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "a <= pi /\\ &0 < pi ==> ~(a / &3 = pi / &2)"))),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,148;
                                ~(P = B) /\ ~(P = C) [149]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!x y z. ~(angle(x:real^2,y,z) / &3 = pi / &2)")
  (fun th -> ASM_MESON_TAC [th; ANGLE_REFL])),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,147;
                                ~(R = B)
                                ==> ~(R = A)
                                ==> ~(Q = A)
                                ==> ~(Q = C)
                                ==> ~(P = C)
                                ==> ~(P = B)
                                ==> distance (R,P) = distance (P,Q) /\
                                    distance (Q,R) = distance (P,Q) [150]
                                proof
                                  assume ~(R = B) [151];
                                  assume ~(R = A) [152];
                                  assume ~(Q = A) [153];
                                  assume ~(Q = C) [154];
                                  assume ~(P = C) [155];
                                  assume ~(P = B) [156];
                                  Arg
                                  (complex_div (vector_sub C A)
                                  (vector_sub Q A)) =
                                  vector_angle (vector_sub Q A)
                                  (vector_sub C A) [157]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [VECTOR_ANGLE_ARG; COMPLEX_SUB_0]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151;
                                  Arg
                                  (complex_div (vector_sub C A)
                                  (vector_sub Q A)) =
                                  vector_angle (vector_sub C A)
                                  (vector_sub Q A) [158]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [VECTOR_ANGLE_SYM]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,157;
                                  Arg
                                  (complex_div (vector_sub C A)
                                  (vector_sub Q A)) =
                                  angle (C,A,Q) [159]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [angle]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,158;
                                  Arg
                                  (complex_div (vector_sub C A)
                                  (vector_sub Q A)) =
                                  a [160]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV
  [SYM (ASSUME (parse_term "angle(C:real^2,A,Q) = a"))]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,159;
                                  real_mul (real_of_num 2)
                                  (Arg
                                  (complex_div (vector_sub C A)
                                  (vector_sub Q A))) =
                                  real_mul (real_of_num 2) a [161]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,160;
                                  ~(C = A) /\
                                  real_mul (real_of_num 2)
                                  (Arg
                                  (complex_div (vector_sub C A)
                                  (vector_sub Q A))) =
                                  real_mul (real_of_num 2) a [162]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,161;
                                  rotate_about A
                                  (real_mul (real_of_num 2) a)
                                  Q =
                                  reflect_across (A,C) Q [163]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ROTATE_EQ_REFLECT_LEMMA),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,162;
                                  Arg
                                  (complex_div (vector_sub Q C)
                                  (vector_sub A C)) =
                                  (real_of_num 0)
                                  ==> F [164]
                                  proof
                                    assume Arg
                                           (complex_div
                                            (vector_sub Q C)
                                           (vector_sub A C)) =
                                           (real_of_num 0) [165];
                                    vector_angle (vector_sub A C)
                                    (vector_sub Q C) =
                                    (real_of_num 0) [166]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [VECTOR_ANGLE_ARG; COMPLEX_SUB_0]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,165;
                                    angle (A,C,Q) = (real_of_num 0) [167]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [angle]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,165,166;
                                    ~(angle (A,C,B) = (real_of_num 0)) [168]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COLLINEAR_ANGLE; ANGLE_SYM; INSERT_AC]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,165;
                                    angle (A,C,Q) = (real_of_num 0)
                                    ==> F [169]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ARITH (parse_term "a / &3 = &0 <=> a = &0")]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,165,168;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "angle(A:real^2,C,Q) = &0") MP_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,165,167,169;
                                  ~(Arg
                                    (complex_div (vector_sub Q C)
                                    (vector_sub A C)) =
                                    (real_of_num 0)) [170]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,164;
                                  ~(real
                                    (complex_div (vector_sub Q C)
                                    (vector_sub A C)) /\
                                    real_le (real_of_num 0)
                                    (Re
                                    (complex_div (vector_sub Q C)
                                    (vector_sub A C)))) [171]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ARG_EQ_0]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,170;
                                  Arg
                                  (complex_inv
                                  (complex_div (vector_sub Q C)
                                  (vector_sub A C))) =
                                  real_sub
                                  (real_mul (real_of_num 2) pi)
                                  (Arg
                                  (complex_div (vector_sub Q C)
                                  (vector_sub A C))) [172]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ARG_INV),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,171;
                                  Arg
                                  (complex_div (vector_sub A C)
                                  (vector_sub Q C)) =
                                  real_sub
                                  (real_mul (real_of_num 2) pi)
                                  (Arg
                                  (complex_div (vector_sub Q C)
                                  (vector_sub A C))) [173]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM COMPLEX_INV_DIV]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,172;
                                  Arg
                                  (complex_div (vector_sub A C)
                                  (vector_sub Q C)) =
                                  real_sub
                                  (real_mul (real_of_num 2) pi)
                                  (vector_angle (vector_sub A C)
                                  (vector_sub Q C)) [174]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [VECTOR_ANGLE_ARG; COMPLEX_SUB_0]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,173;
                                  Arg
                                  (complex_div (vector_sub A C)
                                  (vector_sub Q C)) =
                                  real_sub
                                  (real_mul (real_of_num 2) pi)
                                  (angle (A,C,Q)) [175]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [angle]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,174;
                                  Arg
                                  (complex_div (vector_sub A C)
                                  (vector_sub Q C)) =
                                  real_sub
                                  (real_mul (real_of_num 2) pi)
                                  (real_div (angle (A,C,B))
                                  (real_of_num 3)) [176]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [SYM th])),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,175;
                                  Arg
                                  (complex_div (vector_sub A C)
                                  (vector_sub Q C)) =
                                  real_sub
                                  (real_mul (real_of_num 2) pi)
                                  (real_div (angle (B,C,A))
                                  (real_of_num 3)) [177]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ANGLE_SYM]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,176;
                                  Arg
                                  (complex_div (vector_sub A C)
                                  (vector_sub Q C)) =
                                  real_sub
                                  (real_mul (real_of_num 2) pi)
                                  c [178]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV)
  [SYM (ASSUME (parse_term "angle(B:real^2,C,A) / &3 = c"))]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,177;
                                  real_mul (real_of_num 2)
                                  (Arg
                                  (complex_div (vector_sub A C)
                                  (vector_sub Q C))) =
                                  real_add
                                  (real_mul (real_of_num 4) pi)
                                  (real_mul (real_of_num 2)
                                  (real_neg c)) [179]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "&2 * a = &4 * pi + &2 * --c <=>\n                            a = &2 * pi - c")]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,178;
                                  ~(A = C) /\
                                  real_mul (real_of_num 2)
                                  (Arg
                                  (complex_div (vector_sub A C)
                                  (vector_sub Q C))) =
                                  real_add
                                  (real_mul (real_of_num 4) pi)
                                  (real_neg
                                  (real_mul (real_of_num 2) c)) [180]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_MUL_RNEG]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,179;
                                  rotate_about C
                                  (real_neg
                                  (real_mul (real_of_num 2) c))
                                  Q =
                                  reflect_across (C,A) Q [181]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ROTATE_EQ_REFLECT_PI_LEMMA),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,180;
                                  rotate_about C
                                  (real_neg
                                  (real_mul (real_of_num 2) c))
                                  Q =
                                  reflect_across (A,C) Q [182]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REFLECT_ACROSS_SYM]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,181;
                                  reflect_across (A,C) Q =
                                  rotate_about C
                                  (real_neg
                                  (real_mul (real_of_num 2) c))
                                  Q [183]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,182;
                                  rotate_about A
                                  (real_mul (real_of_num 2) a)
                                  Q =
                                  reflect_across (A,C) Q /\
                                  reflect_across (A,C) Q =
                                  rotate_about C
                                  (real_neg
                                  (real_mul (real_of_num 2) c))
                                  Q [184]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,163,183;
                                  ?y.
                                      rotate_about A
                                      (real_mul (real_of_num 2) a)
                                      Q =
                                      y /\
                                      y =
                                      rotate_about C
                                      (real_neg
                                      (real_mul (real_of_num 2) c))
                                      Q [185]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "reflect_across(A,C) Q")),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,184;
                                  rotate_about A
                                  (real_mul (real_of_num 2) a)
                                  Q =
                                  rotate_about C
                                  (real_neg
                                  (real_mul (real_of_num 2) c))
                                  Q [186]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,185;
                                  rotate_about C
                                  (real_mul (real_of_num 2) c)
                                  (rotate_about A
                                   (real_mul (real_of_num 2) a)
                                  Q) =
                                  Q [187]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ROTATE_ABOUT_INVERT]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,186;
                                  g3 (g1 Q) = Q [188]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["g1"; "g3"]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,187;
                                  g2 (g3 P) = P
                                  ==> g1 (g2 R) = R
                                  ==> g3 (g1 Q) = Q
                                  ==> distance (R,P) = distance (P,Q) /\
                                      distance (Q,R) = distance (P,Q) [189]
                                  proof
                                    assume g2 (g3 P) = P [190];
                                    assume g1 (g2 R) = R [191];
                                    assume g3 (g1 Q) = Q [192];
                                    real_add (angle (C,A,B))
                                    (real_add (angle (A,B,C))
                                    (angle (B,C,A))) =
                                    pi [193]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [TRIANGLE_ANGLE_SUM; ADD_AC; ANGLE_SYM]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190;
                                    ~(angle (B,C,A) = pi) [194]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COLLINEAR_ANGLE; ANGLE_SYM; INSERT_AC]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190;
                                    real_add (angle (C,A,B))
                                    (real_add (angle (A,B,C))
                                    (angle (B,C,A))) =
                                    pi /\
                                    ~(angle (B,C,A) = pi) [195]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,193,194;
                                    real_le (real_of_num 0)
                                    (real_div (angle (C,A,B))
                                    (real_of_num 3)) /\
                                    real_le (real_of_num 0)
                                    (real_div (angle (A,B,C))
                                    (real_of_num 3)) /\
                                    real_le (real_of_num 0)
                                    (real_div (angle (B,C,A))
                                    (real_of_num 3)) /\
                                    real_add (angle (C,A,B))
                                    (real_add (angle (A,B,C))
                                    (angle (B,C,A))) =
                                    pi /\
                                    ~(angle (B,C,A) = pi) [196]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ANGLE_RANGE; REAL_LE_DIV; REAL_POS]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,195;
                                    real_le (real_of_num 0)
                                    (real_div (angle (C,A,B))
                                    (real_of_num 3)) /\
                                    real_le (real_of_num 0)
                                    (real_div (angle (A,B,C))
                                    (real_of_num 3)) /\
                                    real_le (real_of_num 0)
                                    (real_div (angle (B,C,A))
                                    (real_of_num 3)) /\
                                    real_lt (real_of_num 0) pi /\
                                    real_add
                                    (real_mul (real_of_num 3)
                                    (real_div (angle (C,A,B))
                                    (real_of_num 3)))
                                    (real_add
                                     (real_mul (real_of_num 3)
                                     (real_div (angle (A,B,C))
                                     (real_of_num 3)))
                                    (real_mul (real_of_num 3)
                                    (real_div (angle (B,C,A))
                                    (real_of_num 3)))) =
                                    pi /\
                                    ~(real_mul (real_of_num 3)
                                      (real_div (angle (B,C,A))
                                      (real_of_num 3)) =
                                      pi) [197]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&3 * x / &3 = x"); PI_POS]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,196;
                                    real_le (real_of_num 0) a /\
                                    real_le (real_of_num 0) b /\
                                    real_le (real_of_num 0) c /\
                                    real_lt (real_of_num 0) pi /\
                                    real_add
                                    (real_mul (real_of_num 3) a)
                                    (real_add
                                     (real_mul (real_of_num 3) b)
                                    (real_mul (real_of_num 3) c)) =
                                    pi /\
                                    ~(real_mul (real_of_num 3) c = pi) [198]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["a"; "b"; "c"]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,197;
                                    real_lt (real_of_num 0)
                                    (real_add
                                     (real_mul (real_of_num 2) a)
                                    (real_mul (real_of_num 2) b)) /\
                                    real_lt
                                    (real_add
                                     (real_mul (real_of_num 2) a)
                                    (real_mul (real_of_num 2) b))
                                    (real_mul (real_of_num 2) pi)
                                    ==> ~(cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_add
                                           (real_mul (real_of_num 2) a)
                                          (real_mul (real_of_num 2) b)))) =
                                          Cx (real_of_num 1)) [199]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [CEXP_II_NE_1; GSYM CX_ADD]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190;
                                    real_lt (real_of_num 0)
                                    (real_add
                                     (real_mul (real_of_num 2) a)
                                    (real_add
                                     (real_mul (real_of_num 2) b)
                                    (real_mul (real_of_num 2) c))) /\
                                    real_lt
                                    (real_add
                                     (real_mul (real_of_num 2) a)
                                    (real_add
                                     (real_mul (real_of_num 2) b)
                                    (real_mul (real_of_num 2) c)))
                                    (real_mul (real_of_num 2) pi)
                                    ==> ~(cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_add
                                           (real_mul (real_of_num 2) a)
                                          (real_add
                                           (real_mul (real_of_num 2) b)
                                          (real_mul (real_of_num 2) c))))) =
                                          Cx (real_of_num 1)) [200]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [CEXP_II_NE_1; GSYM CX_ADD]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190;
                                    (real_lt (real_of_num 0)
                                     (real_add
                                      (real_mul (real_of_num 2) a)
                                     (real_mul (real_of_num 2) b)) /\
                                     real_lt
                                     (real_add
                                      (real_mul (real_of_num 2) a)
                                     (real_mul (real_of_num 2) b))
                                     (real_mul (real_of_num 2) pi)
                                     ==> ~(cexp
                                           (complex_mul ii
                                           (Cx
                                           (real_add
                                            (real_mul (real_of_num 2)
                                            a)
                                           (real_mul (real_of_num 2) b)))) =
                                           Cx (real_of_num 1))) /\
                                    (real_lt (real_of_num 0)
                                     (real_add
                                      (real_mul (real_of_num 2) a)
                                     (real_add
                                      (real_mul (real_of_num 2) b)
                                     (real_mul (real_of_num 2) c))) /\
                                     real_lt
                                     (real_add
                                      (real_mul (real_of_num 2) a)
                                     (real_add
                                      (real_mul (real_of_num 2) b)
                                     (real_mul (real_of_num 2) c)))
                                     (real_mul (real_of_num 2) pi)
                                     ==> ~(cexp
                                           (complex_mul ii
                                           (Cx
                                           (real_add
                                            (real_mul (real_of_num 2)
                                            a)
                                           (real_add
                                            (real_mul (real_of_num 2)
                                            b)
                                           (real_mul (real_of_num 2) c))))) =
                                           Cx (real_of_num 1))) [201]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,199,200;
                                    (real_lt (real_of_num 0)
                                     (real_add
                                      (real_mul (real_of_num 2) a)
                                     (real_mul (real_of_num 2) b)) /\
                                     real_lt
                                     (real_add
                                      (real_mul (real_of_num 2) a)
                                     (real_mul (real_of_num 2) b))
                                     (real_mul (real_of_num 2) pi)) /\
                                    real_lt (real_of_num 0)
                                    (real_add
                                     (real_mul (real_of_num 2) a)
                                    (real_add
                                     (real_mul (real_of_num 2) b)
                                    (real_mul (real_of_num 2) c))) /\
                                    real_lt
                                    (real_add
                                     (real_mul (real_of_num 2) a)
                                    (real_add
                                     (real_mul (real_of_num 2) b)
                                    (real_mul (real_of_num 2) c)))
                                    (real_mul (real_of_num 2) pi)
                                    ==> ~(cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_add
                                           (real_mul (real_of_num 2) a)
                                          (real_mul (real_of_num 2) b)))) =
                                          Cx (real_of_num 1)) /\
                                        ~(cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_add
                                           (real_mul (real_of_num 2) a)
                                          (real_add
                                           (real_mul (real_of_num 2) b)
                                          (real_mul (real_of_num 2) c))))) =
                                          Cx (real_of_num 1)) [202]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_AND),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,201;
                                    (real_le (real_of_num 0) a /\
                                     real_le (real_of_num 0) b /\
                                     real_le (real_of_num 0) c /\
                                     real_lt (real_of_num 0) pi /\
                                     real_add
                                     (real_mul (real_of_num 3) a)
                                     (real_add
                                      (real_mul (real_of_num 3) b)
                                     (real_mul (real_of_num 3) c)) =
                                     pi /\
                                     ~(real_mul (real_of_num 3) c = pi)
                                     ==> (real_lt (real_of_num 0)
                                          (real_add
                                           (real_mul (real_of_num 2) a)
                                          (real_mul (real_of_num 2) b)) /\
                                          real_lt
                                          (real_add
                                           (real_mul (real_of_num 2) a)
                                          (real_mul (real_of_num 2) b))
                                          (real_mul (real_of_num 2) pi)) /\
                                         real_lt (real_of_num 0)
                                         (real_add
                                          (real_mul (real_of_num 2) a)
                                         (real_add
                                          (real_mul (real_of_num 2) b)
                                         (real_mul (real_of_num 2) c))) /\
                                         real_lt
                                         (real_add
                                          (real_mul (real_of_num 2) a)
                                         (real_add
                                          (real_mul (real_of_num 2) b)
                                         (real_mul (real_of_num 2) c)))
                                         (real_mul (real_of_num 2) pi))
                                    ==> ~(cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_add
                                           (real_mul (real_of_num 2) a)
                                          (real_mul (real_of_num 2) b)))) =
                                          Cx (real_of_num 1)) /\
                                        ~(cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_add
                                           (real_mul (real_of_num 2) a)
                                          (real_add
                                           (real_mul (real_of_num 2) b)
                                          (real_mul (real_of_num 2) c))))) =
                                          Cx (real_of_num 1)) [203]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,198,202;
                                    ~(cexp
                                      (complex_mul ii
                                      (Cx
                                      (real_add
                                       (real_mul (real_of_num 2) a)
                                      (real_mul (real_of_num 2) b)))) =
                                      Cx (real_of_num 1)) /\
                                    ~(cexp
                                      (complex_mul ii
                                      (Cx
                                      (real_add
                                       (real_mul (real_of_num 2) a)
                                      (real_add
                                       (real_mul (real_of_num 2) b)
                                      (real_mul (real_of_num 2) c))))) =
                                      Cx (real_of_num 1)) [204]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (REAL_ARITH
     (parse_term
        "&0 <= a /\\ &0 <= b /\\ &0 <= c /\\ &0 < pi /\\\n      &3 * a + &3 * b + &3 * c = pi /\\ ~(&3 * c = pi)\n      ==> (&0 < &2 * a + &2 * b /\\ &2 * a + &2 * b < &2 * pi) /\\\n          (&0 < &2 * a + &2 * b + &2 * c /\\\n           &2 * a + &2 * b + &2 * c < &2 * pi)"))),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,203;
                                    ~(complex_mul
                                      (cexp
                                      (complex_mul ii
                                      (Cx (real_mul (real_of_num 2) a))))
                                      (cexp
                                      (complex_mul ii
                                      (Cx (real_mul (real_of_num 2) b)))) =
                                      Cx (real_of_num 1)) /\
                                    ~(complex_mul
                                      (cexp
                                      (complex_mul ii
                                      (Cx (real_mul (real_of_num 2) a))))
                                      (complex_mul
                                       (cexp
                                       (complex_mul ii
                                       (Cx
                                       (real_mul (real_of_num 2) b))))
                                      (cexp
                                      (complex_mul ii
                                      (Cx (real_mul (real_of_num 2) c))))) =
                                      Cx (real_of_num 1)) [205]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CEXP_ADD; GSYM COMPLEX_ADD_LDISTRIB; GSYM CX_ADD]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,204;
                                    ~(complex_mul
                                      (cexp
                                      (complex_mul ii
                                      (Cx (real_mul (real_of_num 2) c))))
                                      (complex_mul
                                       (cexp
                                       (complex_mul ii
                                       (Cx
                                       (real_mul (real_of_num 2) a))))
                                      (cexp
                                      (complex_mul ii
                                      (Cx (real_mul (real_of_num 2) b))))) =
                                      Cx (real_of_num 1))
                                    ==> ~(complex_mul
                                          (cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_mul (real_of_num 2) c))))
                                          (cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_mul (real_of_num 2) a)))) =
                                          Cx (real_of_num 1))
                                    ==> ~(complex_mul
                                          (cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_mul (real_of_num 2) b))))
                                          (complex_mul
                                           (cexp
                                           (complex_mul ii
                                           (Cx
                                           (real_mul (real_of_num 2) c))))
                                          (cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_mul (real_of_num 2) a))))) =
                                          Cx (real_of_num 1))
                                    ==> ~(complex_mul
                                          (cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_mul (real_of_num 2) b))))
                                          (cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_mul (real_of_num 2) c)))) =
                                          Cx (real_of_num 1))
                                    ==> ~(complex_mul
                                          (cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_mul (real_of_num 2) a))))
                                          (complex_mul
                                           (cexp
                                           (complex_mul ii
                                           (Cx
                                           (real_mul (real_of_num 2) b))))
                                          (cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_mul (real_of_num 2) c))))) =
                                          Cx (real_of_num 1))
                                    ==> ~(complex_mul
                                          (cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_mul (real_of_num 2) a))))
                                          (cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_mul (real_of_num 2) b)))) =
                                          Cx (real_of_num 1))
                                    ==> (\z.
                                             vector_add
                                             (complex_mul
                                              (cexp
                                              (complex_mul ii
                                              (Cx
                                              (real_mul (real_of_num 2)
                                              a))))
                                             z)
                                             (complex_mul
                                              (vector_sub
                                               (Cx (real_of_num 1))
                                              (cexp
                                              (complex_mul ii
                                              (Cx
                                              (real_mul (real_of_num 2)
                                              a)))))
                                             A)) =
                                        g1
                                    ==> (\z.
                                             vector_add
                                             (complex_mul
                                              (cexp
                                              (complex_mul ii
                                              (Cx
                                              (real_mul (real_of_num 2)
                                              b))))
                                             z)
                                             (complex_mul
                                              (vector_sub
                                               (Cx (real_of_num 1))
                                              (cexp
                                              (complex_mul ii
                                              (Cx
                                              (real_mul (real_of_num 2)
                                              b)))))
                                             B)) =
                                        g2
                                    ==> (\z.
                                             vector_add
                                             (complex_mul
                                              (cexp
                                              (complex_mul ii
                                              (Cx
                                              (real_mul (real_of_num 2)
                                              c))))
                                             z)
                                             (complex_mul
                                              (vector_sub
                                               (Cx (real_of_num 1))
                                              (cexp
                                              (complex_mul ii
                                              (Cx
                                              (real_mul (real_of_num 2)
                                              c)))))
                                             C)) =
                                        g3
                                    ==> distance (R,P) = distance (P,Q) /\
                                        distance (Q,R) = distance (P,Q) [206]
                                    proof
                                      assume ~(complex_mul
                                               (cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               c))))
                                               (complex_mul
                                                (cexp
                                                (complex_mul ii
                                                (Cx
                                                (real_mul
                                                 (real_of_num 2)
                                                a))))
                                               (cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               b))))) =
                                               Cx (real_of_num 1)) [207];
                                      assume ~(complex_mul
                                               (cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               c))))
                                               (cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               a)))) =
                                               Cx (real_of_num 1)) [208];
                                      assume ~(complex_mul
                                               (cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               b))))
                                               (complex_mul
                                                (cexp
                                                (complex_mul ii
                                                (Cx
                                                (real_mul
                                                 (real_of_num 2)
                                                c))))
                                               (cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               a))))) =
                                               Cx (real_of_num 1)) [209];
                                      assume ~(complex_mul
                                               (cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               b))))
                                               (cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               c)))) =
                                               Cx (real_of_num 1)) [210];
                                      assume ~(complex_mul
                                               (cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               a))))
                                               (complex_mul
                                                (cexp
                                                (complex_mul ii
                                                (Cx
                                                (real_mul
                                                 (real_of_num 2)
                                                b))))
                                               (cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               c))))) =
                                               Cx (real_of_num 1)) [211];
                                      assume ~(complex_mul
                                               (cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               a))))
                                               (cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               b)))) =
                                               Cx (real_of_num 1)) [212];
                                      !a1 b1 a2 b2 a3 b3.
                                          complex_mul
                                          (vector_sub
                                           (Cx (real_of_num 1))
                                          a3)
                                          C =
                                          b3
                                          ==> complex_mul
                                              (vector_sub
                                               (Cx (real_of_num 1))
                                              a2)
                                              B =
                                              b2
                                          ==> complex_mul
                                              (vector_sub
                                               (Cx (real_of_num 1))
                                              a1)
                                              A =
                                              b1
                                          ==> cexp
                                              (complex_mul ii
                                              (Cx
                                              (real_mul (real_of_num 2)
                                              c))) =
                                              a3
                                          ==> cexp
                                              (complex_mul ii
                                              (Cx
                                              (real_mul (real_of_num 2)
                                              b))) =
                                              a2
                                          ==> cexp
                                              (complex_mul ii
                                              (Cx
                                              (real_mul (real_of_num 2)
                                              a))) =
                                              a1
                                          ==> ~(complex_mul a3
                                                (complex_mul a1 a2) =
                                                Cx (real_of_num 1))
                                          ==> ~(complex_mul a3 a1 =
                                                Cx (real_of_num 1))
                                          ==> ~(complex_mul a2
                                                (complex_mul a3 a1) =
                                                Cx (real_of_num 1))
                                          ==> ~(complex_mul a2 a3 =
                                                Cx (real_of_num 1))
                                          ==> ~(complex_mul a1
                                                (complex_mul a2 a3) =
                                                Cx (real_of_num 1))
                                          ==> ~(complex_mul a1 a2 =
                                                Cx (real_of_num 1))
                                          ==> (\z.
                                                   vector_add
                                                   (complex_mul a1 z)
                                                   b1) =
                                              g1
                                          ==> (\z.
                                                   vector_add
                                                   (complex_mul a2 z)
                                                   b2) =
                                              g2
                                          ==> (\z.
                                                   vector_add
                                                   (complex_mul a3 z)
                                                   b3) =
                                              g3
                                          ==> distance (R,P) =
                                              distance (P,Q) /\
                                              distance (Q,R) =
                                              distance (P,Q) [213]
                                      proof
                                        let a1 b1 a2 b2 a3 b3 be real^2;
                                        assume complex_mul
                                               (vector_sub
                                                (Cx (real_of_num 1))
                                               a3)
                                               C =
                                               b3 [214];
                                        assume complex_mul
                                               (vector_sub
                                                (Cx (real_of_num 1))
                                               a2)
                                               B =
                                               b2 [215];
                                        assume complex_mul
                                               (vector_sub
                                                (Cx (real_of_num 1))
                                               a1)
                                               A =
                                               b1 [216];
                                        assume cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               c))) =
                                               a3 [217];
                                        assume cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               b))) =
                                               a2 [218];
                                        assume cexp
                                               (complex_mul ii
                                               (Cx
                                               (real_mul
                                                (real_of_num 2)
                                               a))) =
                                               a1 [219];
                                        assume ~(complex_mul a3
                                                 (complex_mul a1 a2) =
                                                 Cx (real_of_num 1)) [220];
                                        assume ~(complex_mul a3 a1 =
                                                 Cx (real_of_num 1)) [221];
                                        assume ~(complex_mul a2
                                                 (complex_mul a3 a1) =
                                                 Cx (real_of_num 1)) [222];
                                        assume ~(complex_mul a2 a3 =
                                                 Cx (real_of_num 1)) [223];
                                        assume ~(complex_mul a1
                                                 (complex_mul a2 a3) =
                                                 Cx (real_of_num 1)) [224];
                                        assume ~(complex_mul a1 a2 =
                                                 Cx (real_of_num 1)) [225];
                                        (\z.
                                             vector_add
                                             (complex_mul a3 z)
                                             b3) =
                                        g3
                                        ==> (\z.
                                                 vector_add
                                                 (complex_mul a2 z)
                                                 b2) =
                                            g2
                                        ==> (\z.
                                                 vector_add
                                                 (complex_mul a1 z)
                                                 b1) =
                                            g1
                                        ==> distance (R,P) =
                                            distance (P,Q) /\
                                            distance (Q,R) =
                                            distance (P,Q) [226]
                                        proof
                                          assume (\z.
                                                      vector_add
                                                      (complex_mul a3
                                                      z)
                                                      b3) =
                                                 g3 [227];
                                          assume (\z.
                                                      vector_add
                                                      (complex_mul a2
                                                      z)
                                                      b2) =
                                                 g2 [228];
                                          assume (\z.
                                                      vector_add
                                                      (complex_mul a1
                                                      z)
                                                      b1) =
                                                 g1 [229];
                                          Q = Q /\
                                          R = R /\
                                          P = P /\
                                          (I :real^2->real^2) =
                                          (I :real^2->real^2) /\
                                          ~F /\
                                          ~F /\
                                          ~F /\
                                          ~F [230]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,225,224,223,222,221,220,219,218,217,216,215,214,229,228,227;
                                          (\z.
                                               vector_add
                                               (complex_mul a3 z)
                                               b3)
                                          ((\z.
                                                vector_add
                                                (complex_mul a1 z)
                                                b1)
                                          Q) =
                                          Q /\
                                          (\z.
                                               vector_add
                                               (complex_mul a1 z)
                                               b1)
                                          ((\z.
                                                vector_add
                                                (complex_mul a2 z)
                                                b2)
                                          R) =
                                          R /\
                                          (\z.
                                               vector_add
                                               (complex_mul a2 z)
                                               b2)
                                          ((\z.
                                                vector_add
                                                (complex_mul a3 z)
                                                b3)
                                          P) =
                                          P /\
                                          ITER 3
                                          (\z.
                                               vector_add
                                               (complex_mul a1 z)
                                               b1) o
                                          ITER 3
                                          (\z.
                                               vector_add
                                               (complex_mul a2 z)
                                               b2) o
                                          ITER 3
                                          (\z.
                                               vector_add
                                               (complex_mul a3 z)
                                               b3) =
                                          I /\
                                          ~(complex_mul a1
                                            (complex_mul a2 a3) =
                                            Cx (real_of_num 1)) /\
                                          ~(complex_mul a1 a2 =
                                            Cx (real_of_num 1)) /\
                                          ~(complex_mul a2 a3 =
                                            Cx (real_of_num 1)) /\
                                          ~(complex_mul a3 a1 =
                                            Cx (real_of_num 1)) [231]
                                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (PURE_ASM_REWRITE_TAC [])),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,225,224,223,222,221,220,219,218,217,216,215,214,229,228,227,230;
                                          ?b1 b2 b3.
                                              (\z.
                                                   vector_add
                                                   (complex_mul a3 z)
                                                   b3)
                                              ((\z.
                                                    vector_add
                                                    (complex_mul a1 z)
                                                    b1)
                                              Q) =
                                              Q /\
                                              (\z.
                                                   vector_add
                                                   (complex_mul a1 z)
                                                   b1)
                                              ((\z.
                                                    vector_add
                                                    (complex_mul a2 z)
                                                    b2)
                                              R) =
                                              R /\
                                              (\z.
                                                   vector_add
                                                   (complex_mul a2 z)
                                                   b2)
                                              ((\z.
                                                    vector_add
                                                    (complex_mul a3 z)
                                                    b3)
                                              P) =
                                              P /\
                                              ITER 3
                                              (\z.
                                                   vector_add
                                                   (complex_mul a1 z)
                                                   b1) o
                                              ITER 3
                                              (\z.
                                                   vector_add
                                                   (complex_mul a2 z)
                                                   b2) o
                                              ITER 3
                                              (\z.
                                                   vector_add
                                                   (complex_mul a3 z)
                                                   b3) =
                                              I /\
                                              ~(complex_mul a1
                                                (complex_mul a2 a3) =
                                                Cx (real_of_num 1)) /\
                                              ~(complex_mul a1 a2 =
                                                Cx (real_of_num 1)) /\
                                              ~(complex_mul a2 a3 =
                                                Cx (real_of_num 1)) /\
                                              ~(complex_mul a3 a1 =
                                                Cx (real_of_num 1)) [232]
                                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "b1:complex"; parse_term "b2:complex"; parse_term "b3:complex"])),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,225,224,223,222,221,220,219,218,217,216,215,214,229,228,227,231;
                                          complex_pow
                                          (complex_mul a1
                                          (complex_mul a2 a3))
                                          3 =
                                          Cx (real_of_num 1) /\
                                          ~(complex_mul a1
                                            (complex_mul a2 a3) =
                                            Cx (real_of_num 1)) /\
                                          vector_add R
                                          (vector_add
                                           (complex_mul
                                            (complex_mul a1
                                            (complex_mul a2 a3))
                                           P)
                                          (complex_mul
                                           (complex_pow
                                            (complex_mul a1
                                            (complex_mul a2 a3))
                                           2)
                                          Q)) =
                                          Cx (real_of_num 0) [233]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALGEBRAIC_LEMMA),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,225,224,223,222,221,220,219,218,217,216,215,214,229,228,227,232;
                                          ?j.
                                              complex_pow j 3 =
                                              Cx (real_of_num 1) /\
                                              ~(j = Cx (real_of_num 1)) /\
                                              vector_add R
                                              (vector_add
                                               (complex_mul j P)
                                              (complex_mul
                                               (complex_pow j 2)
                                              Q)) =
                                              Cx (real_of_num 0) [234]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a1 * a2 * a3:complex")),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,225,224,223,222,221,220,219,218,217,216,215,214,229,228,227,233;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQUILATERAL_TRIANGLE_ALGEBRAIC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,225,224,223,222,221,220,219,218,217,216,215,214,229,228,227,234;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,225,224,223,222,221,220,219,218,217,216,215,214,226;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY ABBREV_TAC
  [parse_term "a1 = cexp(ii * Cx(&2 * a))";
  parse_term "a2 = cexp(ii * Cx(&2 * b))";
  parse_term "a3 = cexp(ii * Cx(&2 * c))";
  parse_term "b1 = (Cx (&1) - a1) * A";
  parse_term "b2 = (Cx (&1) - a2) * B";
  parse_term "b3 = (Cx (&1) - a3) * C"]),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,212,211,210,209,208,207,213;
                                    (\z.
                                         vector_add
                                         (complex_mul
                                          (cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_mul (real_of_num 2) a))))
                                         z)
                                         (complex_mul
                                          (vector_sub
                                           (Cx (real_of_num 1))
                                          (cexp
                                          (complex_mul ii
                                          (Cx
                                          (real_mul (real_of_num 2) a)))))
                                         A)) =
                                    g1
                                    ==> (\z.
                                             vector_add
                                             (complex_mul
                                              (cexp
                                              (complex_mul ii
                                              (Cx
                                              (real_mul (real_of_num 2)
                                              b))))
                                             z)
                                             (complex_mul
                                              (vector_sub
                                               (Cx (real_of_num 1))
                                              (cexp
                                              (complex_mul ii
                                              (Cx
                                              (real_mul (real_of_num 2)
                                              b)))))
                                             B)) =
                                        g2
                                    ==> (\z.
                                             vector_add
                                             (complex_mul
                                              (cexp
                                              (complex_mul ii
                                              (Cx
                                              (real_mul (real_of_num 2)
                                              c))))
                                             z)
                                             (complex_mul
                                              (vector_sub
                                               (Cx (real_of_num 1))
                                              (cexp
                                              (complex_mul ii
                                              (Cx
                                              (real_mul (real_of_num 2)
                                              c)))))
                                             C)) =
                                        g3
                                    ==> distance (R,P) = distance (P,Q) /\
                                        distance (Q,R) = distance (P,Q) [235]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CYCLIC_PERM_SUBGOAL_THEN
  (parse_term
     "~(cexp(ii * Cx(&2 * a)) * cexp(ii * Cx(&2 * b)) = Cx(&1)) /\\\n    ~(cexp(ii * Cx(&2 * a)) * cexp(ii * Cx(&2 * b)) *\n      cexp(ii * Cx(&2 * c)) = Cx(&1))")
  STRIP_ASSUME_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,205,206;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (GEN_REWRITE_RULE LAND_CONV [AFFINE_GROUP_ROTATE_ABOUT])))),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,192,191,190,235;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CYCLIC_PERM_SUBGOAL_THEN (parse_term "(g3:complex->complex)(g1(Q)) = Q")
  ASSUME_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,156,155,154,153,152,151,188,189;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CYCLIC_PERM_SUBGOAL_THEN (parse_term "~(P:real^2 = B) /\\ ~(P = C)")
  STRIP_ASSUME_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,146,145,144,149,150;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CYCLIC_PERM_SUBGOAL_THEN (parse_term "&0 <= Im((B - C) / (P - C))")
  STRIP_ASSUME_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,109,108,107,142,143;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CYCLIC_PERM_SUBGOAL_THEN (parse_term "&0 <= Im((P - B) / (C - B))")
  STRIP_ASSUME_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,76,75,74,105,106;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CYCLIC_PERM_SUBGOAL_THEN
  (parse_term "ITER 3 g1 o ITER 3 g2 o ITER 3 g3 = (I:real^2->real^2)")
  ASSUME_TAC),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,65,72,73;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "g3 = rotate_about C (&2 * c)")),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,63,64;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "g2 = rotate_about B (&2 * b)")),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,61,62;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "g1 = rotate_about A (&2 * a)")),15,20,19,18,29,28,49,48,59,58,57,56,55,54,53,52,51,60;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "c = angle(B:real^2,C,A) / &3")),15,20,19,18,29,28,49,48,47,46,45,44,43,42,41,40,50;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "b = angle(A:real^2,B,C) / &3")),15,20,19,18,29,28,27,26,25,24,38,37,36,35,34,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "a = angle(C:real^2,A,B) / &3")),15,20,19,18,29,28,27,26,25,24,23,22,32,31,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "FIRST_ASSUM\n  (fun th ->\n     let th' = GEN_REWRITE_RULE I [REAL_LE_IM_DIV_CYCLIC] th in\n     let th'' = GEN_REWRITE_RULE I [REAL_LE_IM_DIV_CYCLIC] th' in\n     then_ (ASSUME_TAC th') (ASSUME_TAC th''))"),15,20,19,18,29,28,27,26,25,24,23,22,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),15,20,19,18,21;
      qed by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY
  (fun t ->
     thenl_ (ASM_CASES_TAC t)
       [ASM_REWRITE_TAC [COLLINEAR_2; INSERT_AC]; ALL_TAC])
  [parse_term "A:real^2 = B";
  parse_term "A:real^2 = C";
  parse_term "B:real^2 = C"]),15,17;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),15,16;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),14;
  !A B C.
      real_le (real_of_num 0)
      (Im (complex_div (vector_sub C A) (vector_sub B A)))
      ==> (!P Q R.
               ~collinear {A, B, C} /\
               {P, Q, R} SUBSET convex hull {A, B, C} /\
               angle (A,B,R) = real_div (angle (A,B,C)) (real_of_num 3) /\
               angle (B,A,R) = real_div (angle (B,A,C)) (real_of_num 3) /\
               angle (B,C,P) = real_div (angle (B,C,A)) (real_of_num 3) /\
               angle (C,B,P) = real_div (angle (C,B,A)) (real_of_num 3) /\
               angle (C,A,Q) = real_div (angle (C,A,B)) (real_of_num 3) /\
               angle (A,C,Q) = real_div (angle (A,C,B)) (real_of_num 3)
               ==> distance (R,P) = distance (P,Q) /\
                   distance (Q,R) = distance (P,Q)) [236]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),13;
  (!(A :real^2) B C.
       real_le (real_of_num 0)
       (Im
       (complex_div (vector_sub C (A :real^2))
       (vector_sub B (A :real^2)))) \/
       real_le (real_of_num 0)
       (Im
       (complex_div (vector_sub B (A :real^2))
       (vector_sub C (A :real^2))))) /\
  (!(A :real^2) B C.
       (!P Q R.
            ~collinear {(A :real^2), B, C} /\
            {P, Q, R} SUBSET convex hull {(A :real^2), B, C} /\
            angle ((A :real^2),B,R) =
            real_div (angle ((A :real^2),B,C)) (real_of_num 3) /\
            angle (B,(A :real^2),R) =
            real_div (angle (B,(A :real^2),C)) (real_of_num 3) /\
            angle (B,C,P) =
            real_div (angle (B,C,(A :real^2))) (real_of_num 3) /\
            angle (C,B,P) =
            real_div (angle (C,B,(A :real^2))) (real_of_num 3) /\
            angle (C,(A :real^2),Q) =
            real_div (angle (C,(A :real^2),B)) (real_of_num 3) /\
            angle ((A :real^2),C,Q) =
            real_div (angle ((A :real^2),C,B)) (real_of_num 3)
            ==> distance (R,P) = distance (P,Q) /\
                distance (Q,R) = distance (P,Q))
       ==> (!P Q R.
                ~collinear {(A :real^2), C, B} /\
                {P, Q, R} SUBSET convex hull {(A :real^2), C, B} /\
                angle ((A :real^2),C,R) =
                real_div (angle ((A :real^2),C,B)) (real_of_num 3) /\
                angle (C,(A :real^2),R) =
                real_div (angle (C,(A :real^2),B)) (real_of_num 3) /\
                angle (C,B,P) =
                real_div (angle (C,B,(A :real^2))) (real_of_num 3) /\
                angle (B,C,P) =
                real_div (angle (B,C,(A :real^2))) (real_of_num 3) /\
                angle (B,(A :real^2),Q) =
                real_div (angle (B,(A :real^2),C)) (real_of_num 3) /\
                angle ((A :real^2),B,Q) =
                real_div (angle ((A :real^2),B,C)) (real_of_num 3)
                ==> distance (R,P) = distance (P,Q) /\
                    distance (Q,R) = distance (P,Q))) /\
  (!(A :real^2) B C.
       real_le (real_of_num 0)
       (Im
       (complex_div (vector_sub C (A :real^2))
       (vector_sub B (A :real^2))))
       ==> (!P Q R.
                ~collinear {(A :real^2), B, C} /\
                {P, Q, R} SUBSET convex hull {(A :real^2), B, C} /\
                angle ((A :real^2),B,R) =
                real_div (angle ((A :real^2),B,C)) (real_of_num 3) /\
                angle (B,(A :real^2),R) =
                real_div (angle (B,(A :real^2),C)) (real_of_num 3) /\
                angle (B,C,P) =
                real_div (angle (B,C,(A :real^2))) (real_of_num 3) /\
                angle (C,B,P) =
                real_div (angle (C,B,(A :real^2))) (real_of_num 3) /\
                angle (C,(A :real^2),Q) =
                real_div (angle (C,(A :real^2),B)) (real_of_num 3) /\
                angle ((A :real^2),C,Q) =
                real_div (angle ((A :real^2),C,B)) (real_of_num 3)
                ==> distance (R,P) = distance (P,Q) /\
                    distance (Q,R) = distance (P,Q))) [237]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),5,6,236;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "(!A B C. &0 <= Im((C - A) / (B - A)) \\/\n              &0 <= Im((B - A) / (C - A))) /\\\n     (!A B C. Property A B C ==> Property A C B) /\\\n     (!A B C. &0 <= Im((C - A) / (B - A)) ==> Property A B C)\n     ==> !A B C. Property A B C"))),237;
|miz}));;

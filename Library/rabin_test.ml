(* ======================================================================== *)
(* Rabin's test for irreducibility of polynomials over finite fields.       *)
(*                                                                          *)
(* All development (statements and proof) written by Claude Code, Opus 4.6  *)
(* ======================================================================== *)

needs "Library/fieldtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let RING_DIVIDES_POW_ITERATE = Miz3_inline.prove
 (`!r (p:A) x m k. integral_domain r /\
     p IN ring_carrier r /\ x IN ring_carrier r /\
     ring_divides r p (ring_sub r (ring_pow r x m) x) /\ ~(k = 0) /\ 1 <= m
     ==> ring_divides r p (ring_sub r (ring_pow r x (m EXP k)) x)`,
  ("@binding:Library/rabin_test.ml:13:4:RING_DIVIDES_POW_ITERATE:0", {miz|!(r:(A)ring) p x m k. (integral_domain r /\
p IN ring_carrier r /\
x IN ring_carrier r /\
ring_divides r p (ring_sub r (ring_pow r x m) x) /\
~(k = 0) /\
1 <= m
==> ring_divides r p (ring_sub r (ring_pow r x (m EXP k)) x))
proof
  let r be (A)ring;
  let p be A;
  let x be A;
  let m be num;
  integral_domain r /\
  p IN ring_carrier r /\
  x IN ring_carrier r /\
  ring_divides r p (ring_sub r (ring_pow r x m) x) /\
  ~(0 = 0) /\
  1 <= m
  ==> ring_divides r p (ring_sub r (ring_pow r x (m EXP 0)) x) [base] by MESON_TAC [];
  now [step]
    let k be num;
    assume integral_domain r /\
    p IN ring_carrier r /\
    x IN ring_carrier r /\
    ring_divides r p (ring_sub r (ring_pow r x m) x) /\
    ~(k = 0) /\
    1 <= m
    ==> ring_divides r p (ring_sub r (ring_pow r x (m EXP k)) x) [hyp];
    thus integral_domain r /\
    p IN ring_carrier r /\
    x IN ring_carrier r /\
    ring_divides r p (ring_sub r (ring_pow r x m) x) /\
    ~(SUC k = 0) /\
    1 <= m
    ==> ring_divides r p (ring_sub r (ring_pow r x (m EXP SUC k)) x)
    proof
      integral_domain r /\
      p IN ring_carrier r /\
      x IN ring_carrier r /\
      ring_divides r p (ring_sub r (ring_pow r x m) x) /\
      1 <= m
      ==> ring_divides r p (ring_sub r (ring_pow r x (m EXP SUC k)) x) [sufficient]
      proof
        assume integral_domain r /\
        p IN ring_carrier r /\
        x IN ring_carrier r /\
        ring_divides r p (ring_sub r (ring_pow r x m) x) /\
        1 <= m [hyp2];
        cases;
        suppose k = 0 [case_hyp];
        qed by ASM_REWRITE_TAC [EXP; EXP_1; MULT_CLAUSES], hyp2, case_hyp;
        suppose ~(k = 0) [case_hyp2];
          ring_divides r p (ring_sub r (ring_pow r x (m EXP k)) x) [fact]
          proof
            integral_domain r /\
            p IN ring_carrier r /\
            x IN ring_carrier r /\
            ring_divides r p (ring_sub r (ring_pow r x m) x) /\
            ~(k = 0) /\
            1 <= m [sufficient9] by ASM_REWRITE_TAC [], hyp2, case_hyp2;
          qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, case_hyp2, sufficient9;
          ring_pow r x (m EXP k) IN ring_carrier r [fact2]
          proof
            x IN ring_carrier r [sufficient8] by ASM_REWRITE_TAC [], hyp2;
          qed by MATCH_MP_TAC RING_POW, sufficient8;
          ring_pow r x (m EXP SUC k) = ring_pow r (ring_pow r x (m EXP k)) m [first]
          proof
            ring_pow r x (m * m EXP k) = ring_pow r (ring_pow r x (m EXP k)) m [sufficient2] by (ONCE_REWRITE_TAC [MULT_SYM] THEN ASM_SIMP_TAC [RING_POW_POW]), hyp, hyp2, case_hyp2, fact, fact2;
          qed by REWRITE_TAC [EXP], sufficient2;
          ring_divides r p (ring_sub r (ring_pow r (ring_pow r x (m EXP k)) m) x) [second]
          proof
            ring_sub r (ring_pow r (ring_pow r x (m EXP k)) m) x =
            ring_add r
            (ring_sub r (ring_pow r (ring_pow r x (m EXP k)) m) (ring_pow r x m))
            (ring_sub r (ring_pow r x m) x) [first2]
            proof
              ring_pow r (ring_pow r x (m EXP k)) m IN ring_carrier r /\
              ring_pow r x m IN ring_carrier r /\
              x IN ring_carrier r [sufficient3] by ASM_SIMP_TAC [RING_POW], hyp2;
            qed by MATCH_MP_TAC (GSYM RING_SUB_TELESCOPE), sufficient3;
            ring_divides r p
            (ring_add r
             (ring_sub r (ring_pow r (ring_pow r x (m EXP k)) m) (ring_pow r x m))
            (ring_sub r (ring_pow r x m) x)) [second2]
            proof
              ring_divides r p
              (ring_sub r (ring_pow r (ring_pow r x (m EXP k)) m) (ring_pow r x m)) /\
              ring_divides r p (ring_sub r (ring_pow r x m) x) [sufficient4]
              proof
                thus ring_divides r p
                (ring_sub r (ring_pow r (ring_pow r x (m EXP k)) m) (ring_pow r x m))
                proof
                  exists b.
                      ring_divides r p b /\
                      ring_divides r b
                      (ring_sub r (ring_pow r (ring_pow r x (m EXP k)) m)
                      (ring_pow r x m)) [sufficient5]
                  proof
                    take ring_sub r (ring_pow r x (m EXP k)) x;
                    ring_pow r x (m EXP k) IN ring_carrier r /\
                    x IN ring_carrier r /\
                    ~(m = 0) [sufficient7] by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), hyp, hyp2, case_hyp2, fact, fact2;
                    ring_divides r (ring_sub r (ring_pow r x (m EXP k)) x)
                    (ring_sub r (ring_pow r (ring_pow r x (m EXP k)) m) (ring_pow r x m)) [sufficient6] by MATCH_MP_TAC RING_DIVIDES_SUB_POW, sufficient7;
                  qed by ASM_REWRITE_TAC [], hyp, hyp2, case_hyp2, fact, fact2, sufficient6;
                qed by MATCH_MP_TAC RING_DIVIDES_TRANS, sufficient5;
                thus ring_divides r p (ring_sub r (ring_pow r x m) x) by ASM_REWRITE_TAC [], hyp2;
              end;
            qed by MATCH_MP_TAC RING_DIVIDES_ADD, sufficient4;
          qed by SUBGOAL_THEN
            `ring_sub r (ring_pow r (ring_pow r (x:A) (m EXP k)) m) x = ring_add r
                 (ring_sub r (ring_pow r (ring_pow r x (m EXP k)) m) (ring_pow r x m))
                 (ring_sub r (ring_pow r x m) x)`
            SUBST1_TAC, hyp, hyp2, case_hyp2, fact, fact2, first2, second2;
        qed by SUBGOAL_THEN
          `ring_pow r (x:A) (m EXP (SUC k)) =
                        ring_pow r (ring_pow r x (m EXP k)) m`
          SUBST1_TAC, hyp, hyp2, case_hyp2, fact, fact2, first, second;
      end;
    qed by REWRITE_TAC [NOT_SUC], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* Helper: non-unit non-zero polynomial over a field has degree >= 1 *)
let POLY_NONUNIT_DEGREE_GE_1 = Miz3_inline.prove
 (`!f:A ring p (s:V->bool).
     field f /\
     p IN ring_carrier(poly_ring f s) /\
     ~(p = ring_0(poly_ring f s)) /\
     ~(ring_unit (poly_ring f s) p)
     ==> 1 <= poly_deg f p`,
  ("@binding:Library/rabin_test.ml:45:4:POLY_NONUNIT_DEGREE_GE_1:0", {miz|!f (p:(V->num)->A) s. (field f /\
p IN ring_carrier (poly_ring f s) /\
~(p = ring_0 (poly_ring f s)) /\
~ring_unit (poly_ring f s) p
==> 1 <= poly_deg f p)
proof
  forall f (p :(V->num)->A) s.
      field f /\
      (ring_polynomial f (p :(V->num)->A) /\
       poly_vars f (p :(V->num)->A) SUBSET s) /\
      ~((p :(V->num)->A) = ring_0 (poly_ring f s)) /\
      ~ring_unit (poly_ring f s) (p :(V->num)->A)
      ==> ~(poly_deg f (p :(V->num)->A) = 0) [sufficient] by (SIMP_TAC [POLY_DEG_EQ_0] THEN MESON_TAC [RING_UNIT_POLY_CONST; FIELD_UNIT; POLY_CONST_0; POLY_RING]);
qed by REWRITE_TAC
  [IN_POLY_RING_CARRIER; ARITH_RULE `1 <= d <=> ~(d = 0)`], sufficient;
|miz}));;

(* Helper: if p | (u - x) and p | (u^m - x) and m >= 1, then p | (x^m - x) *)
let RING_DIVIDES_REDUCE = Miz3_inline.prove
 (`!r (p:A) u x m.
    u IN ring_carrier r /\ x IN ring_carrier r /\
    ring_divides r p (ring_sub r u x) /\
    ring_divides r p (ring_sub r (ring_pow r u m) x) /\ ~(m = 0)
    ==> ring_divides r p (ring_sub r (ring_pow r x m) x)`,
  ("@binding:Library/rabin_test.ml:57:4:RING_DIVIDES_REDUCE:0", {miz|!(r:(A)ring) p u x m. (u IN ring_carrier r /\
x IN ring_carrier r /\
ring_divides r p (ring_sub r u x) /\
ring_divides r p (ring_sub r (ring_pow r u m) x) /\
~(m = 0)
==> ring_divides r p (ring_sub r (ring_pow r x m) x))
proof
  let r be (A)ring;
  let p u x be A;
  let m be num;
  assume u IN ring_carrier r /\
  x IN ring_carrier r /\
  ring_divides r p (ring_sub r u x) /\
  ring_divides r p (ring_sub r (ring_pow r u m) x) /\
  ~(m = 0) [hyp];
  p IN ring_carrier r [fact] by ASM_MESON_TAC [ring_divides], hyp;
  ring_divides r p (ring_sub r (ring_pow r u m) (ring_pow r x m)) [fact2]
  proof
    exists b.
        ring_divides r p b /\
        ring_divides r b (ring_sub r (ring_pow r u m) (ring_pow r x m)) [sufficient3]
    proof
      take ring_sub r u x;
      u IN ring_carrier r /\ x IN ring_carrier r /\ ~(m = 0) [sufficient5] by ASM_REWRITE_TAC [], hyp, fact;
      ring_divides r (ring_sub r u x)
      (ring_sub r (ring_pow r u m) (ring_pow r x m)) [sufficient4] by MATCH_MP_TAC RING_DIVIDES_SUB_POW, sufficient5;
    qed by ASM_REWRITE_TAC [], hyp, fact, sufficient4;
  qed by MATCH_MP_TAC RING_DIVIDES_TRANS, sufficient3;
  ring_divides r p
  (ring_sub r (ring_sub r (ring_pow r u m) x)
  (ring_sub r (ring_pow r u m) (ring_pow r x m))) [first]
  proof
    ring_divides r p (ring_sub r (ring_pow r u m) x) /\
    ring_divides r p (ring_sub r (ring_pow r u m) (ring_pow r x m)) [sufficient] by ASM_SIMP_TAC [RING_POW; RING_SUB], hyp, fact, fact2;
  qed by MATCH_MP_TAC RING_DIVIDES_SUB, sufficient;
  ring_divides r p
  (ring_sub r (ring_sub r (ring_pow r u m) x)
  (ring_sub r (ring_pow r u m) (ring_pow r x m)))
  ==> ring_divides r p (ring_sub r (ring_pow r x m) x) [second]
  proof
    ring_sub r (ring_sub r (ring_pow r u m) x)
    (ring_sub r (ring_pow r u m) (ring_pow r x m)) =
    ring_sub r (ring_pow r x m) x [sufficient2] by ASM_SIMP_TAC
      [RING_POW;
      RING_RULE
        `ring_sub r (ring_sub r (a:A) b) (ring_sub r a c) = ring_sub r c b`], hyp, fact, fact2;
  qed by SUBGOAL_THEN
    `ring_sub r (ring_sub r (ring_pow r (u:A) m) x)
                  (ring_sub r (ring_pow r u m) (ring_pow r x m)) =
       ring_sub r (ring_pow r x m) x`
    (fun th -> REWRITE_TAC [th]), hyp, fact, fact2, sufficient2;
qed by SUBGOAL_THEN
  `ring_divides r (p:A)
    (ring_sub r (ring_sub r (ring_pow r u m) x)
                (ring_sub r (ring_pow r u m) (ring_pow r x m)))`
  MP_TAC, hyp, fact, fact2, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Finite field Fermat / Frobenius                                           *)
(* ------------------------------------------------------------------------- *)

let FIELD_NONZERO_PRODUCT_PERMUTE = Miz3_inline.prove
 (`!f:A ring x. field f /\ FINITE(ring_carrier f) /\
    x IN ring_carrier f /\ ~(x = ring_0 f)
    ==> ring_product f (ring_carrier f DELETE ring_0 f) (\y. ring_mul f x y) =
        ring_product f (ring_carrier f DELETE ring_0 f) (\y. y)`,
  ("@binding:Library/rabin_test.ml:86:4:FIELD_NONZERO_PRODUCT_PERMUTE:0", {miz|!(f:(A)ring) x. (field f /\
FINITE (ring_carrier f) /\
x IN ring_carrier f /\
~(x = ring_0 f)
==> ring_product f (ring_carrier f DELETE ring_0 f)
    (\y. ring_mul f x y) =
    ring_product f (ring_carrier f DELETE ring_0 f) (\y. y))
proof
  let f be (A)ring;
  let x be A;
  assume field f /\
  FINITE (ring_carrier f) /\
  x IN ring_carrier f /\
  ~(x = ring_0 f) [hyp];
  exists h k.
      (forall y.
           y IN ring_carrier f DELETE ring_0 f
           ==> k y IN ring_carrier f DELETE ring_0 f /\ h (k y) = y) /\
      (forall x'.
           x' IN ring_carrier f DELETE ring_0 f
           ==> h x' IN ring_carrier f DELETE ring_0 f /\
               k (h x') = x' /\
               (\y. y) (h x') = (\y. ring_mul f x y) x') [sufficient]
  proof
    take \y. ring_mul f x y;
    take \y. ring_mul f (ring_inv f x) y;
    ring_inv f x IN ring_carrier f /\ ~(ring_inv f x = ring_0 f) [first] by ASM_MESON_TAC [RING_INV; FIELD_UNIT; RING_UNIT_INV], hyp;
    now [second]
      assume ring_inv f x IN ring_carrier f [hyp2];
      assume ~(ring_inv f x = ring_0 f) [hyp3];
      thus (forall y.
           y IN ring_carrier f DELETE ring_0 f
           ==> (\y. ring_mul f (ring_inv f x) y) y IN
               ring_carrier f DELETE ring_0 f /\
               (\y. ring_mul f x y) ((\y. ring_mul f (ring_inv f x) y) y) = y) /\
      (forall x'.
           x' IN ring_carrier f DELETE ring_0 f
           ==> (\y. ring_mul f x y) x' IN ring_carrier f DELETE ring_0 f /\
               (\y. ring_mul f (ring_inv f x) y) ((\y. ring_mul f x y) x') =
               x' /\
               (\y. y) ((\y. ring_mul f x y) x') = (\y. ring_mul f x y) x')
      proof
        (forall y.
             y IN ring_carrier f DELETE ring_0 f
             ==> ring_mul f (ring_inv f x) y IN ring_carrier f DELETE ring_0 f /\
                 ring_mul f x (ring_mul f (ring_inv f x) y) = y) /\
        (forall x'.
             x' IN ring_carrier f DELETE ring_0 f
             ==> ring_mul f x x' IN ring_carrier f DELETE ring_0 f /\
                 ring_mul f (ring_inv f x) (ring_mul f x x') = x') [sufficient2]
        proof
          thus forall y.
              y IN ring_carrier f DELETE ring_0 f
              ==> ring_mul f (ring_inv f x) y IN ring_carrier f DELETE ring_0 f /\
                  ring_mul f x (ring_mul f (ring_inv f x) y) = y
          proof
            let y be A;
            y IN ring_carrier f /\ ~(y = ring_0 f)
            ==> (ring_mul f (ring_inv f x) y IN ring_carrier f /\
                 ~(ring_mul f (ring_inv f x) y = ring_0 f)) /\
                ring_mul f x (ring_mul f (ring_inv f x) y) = y [sufficient5]
            proof
              assume y IN ring_carrier f /\ ~(y = ring_0 f) [hyp5];
              ring_mul f (ring_inv f x) y IN ring_carrier f [branch4] by ASM_MESON_TAC [RING_MUL], hyp, hyp2, hyp3, hyp5;
              ~(ring_mul f (ring_inv f x) y = ring_0 f) [branch5] by ASM_SIMP_TAC [FIELD_MUL_EQ_0], hyp, hyp2, hyp3, hyp5;
              ring_mul f x (ring_mul f (ring_inv f x) y) = y [branch6] by ASM_SIMP_TAC [RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_LID], hyp, hyp2, hyp3, hyp5;
            qed by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp5, branch4, branch5, branch6;
          qed by REWRITE_TAC [IN_DELETE], sufficient5;
          thus forall x'.
              x' IN ring_carrier f DELETE ring_0 f
              ==> ring_mul f x x' IN ring_carrier f DELETE ring_0 f /\
                  ring_mul f (ring_inv f x) (ring_mul f x x') = x'
          proof
            now [sufficient3]
              let y be A;
              thus y IN ring_carrier f DELETE ring_0 f
              ==> ring_mul f x y IN ring_carrier f DELETE ring_0 f /\
                  ring_mul f (ring_inv f x) (ring_mul f x y) = y
              proof
                y IN ring_carrier f /\ ~(y = ring_0 f)
                ==> (ring_mul f x y IN ring_carrier f /\ ~(ring_mul f x y = ring_0 f)) /\
                    ring_mul f (ring_inv f x) (ring_mul f x y) = y [sufficient4]
                proof
                  assume y IN ring_carrier f /\ ~(y = ring_0 f) [hyp4];
                  ring_mul f x y IN ring_carrier f [branch] by ASM_MESON_TAC [RING_MUL], hyp, hyp2, hyp3, hyp4;
                  ~(ring_mul f x y = ring_0 f) [branch2] by ASM_SIMP_TAC [FIELD_MUL_EQ_0], hyp, hyp2, hyp3, hyp4;
                  ring_mul f (ring_inv f x) (ring_mul f x y) = y [branch3] by ASM_SIMP_TAC [RING_MUL_ASSOC; FIELD_MUL_LINV; RING_MUL_LID], hyp, hyp2, hyp3, hyp4;
                qed by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp4, branch, branch2, branch3;
              qed by REWRITE_TAC [IN_DELETE], sufficient4;
            end;
          qed by X_GEN_TAC `y:A`, hyp, hyp2, hyp3, sufficient3;
        end;
      qed by REWRITE_TAC [], sufficient2;
    end;
  qed by SUBGOAL_THEN
    `ring_inv f (x:A) IN ring_carrier f /\
                  ~(ring_inv f x = ring_0 f)`
    STRIP_ASSUME_TAC, hyp, first, second;
qed by MATCH_MP_TAC RING_PRODUCT_EQ_GENERAL_INVERSES, sufficient;
|miz}));;

let FINITE_FIELD_ELEMENT_POW = Miz3_inline.prove
 (`!f:A ring. field f /\ FINITE(ring_carrier f) ==> !x. x IN ring_carrier f
       ==> ring_pow f x (CARD(ring_carrier f)) = x`, ("@binding:Library/rabin_test.ml:107:4:FINITE_FIELD_ELEMENT_POW:0", {miz|!(f:(A)ring). (field f /\ FINITE (ring_carrier f)
==> (forall x.
         x IN ring_carrier f
         ==> ring_pow f x (CARD (ring_carrier f)) = x))
proof
  let f be (A)ring;
  assume field f /\ FINITE (ring_carrier f) [hyp];
  let x be A;
  assume x IN ring_carrier f [hyp2];
  cases;
  suppose x = ring_0 f [case_hyp];
    (if CARD (ring_carrier f) = 0 then ring_1 f else ring_0 f) = ring_0 f [sufficient]
    proof
      cases;
      suppose CARD (ring_carrier f) = 0 [case_hyp2];
        ring_1 f = ring_0 f [reduced] by ASM_MESON_TAC [CARD_EQ_0; RING_CARRIER_NONEMPTY], hyp, hyp2, case_hyp, case_hyp2;
      qed by REWRITE_TAC, case_hyp2, reduced;
      suppose ~(CARD (ring_carrier f) = 0) [case_hyp3];
      qed by REWRITE_TAC, case_hyp3;
    end;
  qed by ASM_SIMP_TAC [RING_POW_ZERO], hyp, hyp2, case_hyp, sufficient;
  suppose ~(x = ring_0 f) [case_hyp4];
    CARD (ring_carrier f) = CARD (ring_carrier f) - 1 + 1 [first]
    proof
      ~(CARD (ring_carrier f) = 0) [sufficient2] by ASM_MESON_TAC [CARD_EQ_0; RING_CARRIER_NONEMPTY], hyp, hyp2, case_hyp4;
    qed by MATCH_MP_TAC (ARITH_RULE `~(n = 0) ==> n = (n - 1) + 1`), sufficient2;
    ring_pow f x (CARD (ring_carrier f) - 1 + 1) = x [second]
    proof
      ring_pow f x (CARD (ring_carrier f) - 1) = ring_1 f [sufficient4]
      proof
        set s = ring_carrier f DELETE ring_0 f [definition];
        ring_carrier f DELETE ring_0 f = s [fold] by SYM, definition;
        FINITE s /\ CARD s = CARD (ring_carrier f) - 1 [first2] by (EXPAND_TAC "s" THEN ASM_SIMP_TAC [FINITE_DELETE; CARD_DELETE; RING_0]), hyp, hyp2, case_hyp4, fold;
        now [second2]
          assume FINITE s [hyp3];
          assume CARD s = CARD (ring_carrier f) - 1 [hyp4];
          thus ring_pow f x (CARD (ring_carrier f) - 1) = ring_1 f
          proof
            x IN s [fact] by (EXPAND_TAC "s" THEN ASM_REWRITE_TAC [IN_DELETE]), hyp, hyp2, case_hyp4, fold, hyp3, hyp4;
            forall y. y IN s ==> y IN ring_carrier f /\ ~(y = ring_0 f) [fact2] by (EXPAND_TAC "s" THEN SIMP_TAC [IN_DELETE]), hyp, hyp2, case_hyp4, fold, hyp3, hyp4, fact;
            ~(ring_product f s (\y. y) = ring_0 f) [fact3] by (ASM_SIMP_TAC [INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN ASM_MESON_TAC []), hyp, hyp2, case_hyp4, fold, hyp3, hyp4, fact, fact2;
            ring_product f s (\y. ring_mul f x y) = ring_product f s (\y. y) [fact4]
            proof
              field f /\
              FINITE (ring_carrier f) /\
              x IN ring_carrier f /\
              ~(x = ring_0 f) [sufficient9] by ASM_REWRITE_TAC [], hyp, hyp2, case_hyp4, fold, hyp3, hyp4, fact, fact2, fact3;
              ring_product f (ring_carrier f DELETE ring_0 f) (\y. ring_mul f x y) =
              ring_product f (ring_carrier f DELETE ring_0 f) (\y. y) [sufficient8] by MATCH_MP_TAC FIELD_NONZERO_PRODUCT_PERMUTE, sufficient9;
            qed by EXPAND_TAC "s", hyp, hyp2, case_hyp4, fold, hyp3, hyp4, fact, fact2, fact3, sufficient8;
            ring_product f s (\y. ring_mul f x y) =
            ring_mul f (ring_pow f x (CARD s)) (ring_product f s (\y. y)) [fact5]
            proof
              FINITE s /\
              x IN ring_carrier f /\
              (forall y. y IN s ==> y IN ring_carrier f) [sufficient7] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp, hyp2, case_hyp4, fold, hyp3, hyp4, fact, fact2, fact3, fact4;
            qed by MATCH_MP_TAC RING_PRODUCT_LMUL, sufficient7;
            (integral_domain f /\
             ring_product f s (\y. y) IN ring_carrier f /\
             ~(ring_product f s (\y. y) = ring_0 f) /\
             ring_pow f x (CARD s) IN ring_carrier f /\
             ring_1 f IN ring_carrier f /\
             ring_mul f (ring_pow f x (CARD s)) (ring_product f s (\y. y)) =
             ring_mul f (ring_1 f) (ring_product f s (\y. y))
             ==> ring_pow f x (CARD s) = ring_1 f)
            ==> ring_pow f x (CARD s) = ring_1 f [sufficient6] by (ASM_SIMP_TAC
              [FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1; RING_MUL_LID; RING_PRODUCT] THEN ASM_MESON_TAC []), hyp, hyp2, case_hyp4, fold, hyp3, hyp4, fact, fact2, fact3, fact4, fact5;
            ring_pow f x (CARD s) = ring_1 f [sufficient5] by MP_TAC
              (ISPECL
                 [`f:A ring`;
                 `ring_product f s (\y:A. y)`;
                 `ring_pow f (x:A) (CARD(s:A->bool))`;
                 `ring_1 (f:A ring)`] INTEGRAL_DOMAIN_MUL_RCANCEL), hyp, hyp2, case_hyp4, fold, hyp3, hyp4, fact, fact2, fact3, fact4, fact5, sufficient6;
          qed by SUBGOAL_THEN
            `ring_pow f x (CARD(s:A->bool)) = ring_1 (f:A ring)`
            (fun th -> ASM_MESON_TAC [th]), hyp, hyp2, case_hyp4, fold, hyp3, hyp4, fact, fact2, fact3, fact4, fact5, sufficient5;
        end;
      qed by SUBGOAL_THEN
        `FINITE (s:A->bool) /\ CARD s = CARD(ring_carrier(f:A ring)) - 1`
        STRIP_ASSUME_TAC, hyp, hyp2, case_hyp4, fold, first2, second2;
      ring_mul f (ring_pow f x (CARD (ring_carrier f) - 1)) (ring_pow f x 1) =
      x [sufficient3] by SUBGOAL_THEN
        `ring_pow f x (CARD(ring_carrier(f:A ring)) - 1) = ring_1 f`
        (fun th ->
           ASM_SIMP_TAC [th; RING_MUL_RID; RING_MUL_LID; RING_POW_1; RING_POW]), hyp, hyp2, case_hyp4, sufficient4;
    qed by ASM_SIMP_TAC [RING_POW_ADD; RING_POW], hyp, hyp2, case_hyp4, sufficient3;
  qed by SUBGOAL_THEN
    `CARD(ring_carrier(f:A ring)) =
                  (CARD(ring_carrier f) - 1) + 1`
    SUBST1_TAC, hyp, hyp2, case_hyp4, first, second;
end;
|miz}));;

(* Helper: The quotient F[x]/(p) for irreducible p of degree d over a
   finite field F with q elements is a finite field with q^d elements *)
let QUOTIENT_POLY_RING_FINITE_CARD = Miz3_inline.prove
 (`!f:A ring p. field f /\ FINITE(ring_carrier f) /\
   ring_irreducible (poly_ring f (:1)) p
   ==> field(quotient_ring (poly_ring f (:1))
              (ideal_generated (poly_ring f (:1)) {p})) /\
       FINITE(ring_carrier(quotient_ring (poly_ring f (:1))
              (ideal_generated (poly_ring f (:1)) {p}))) /\
       CARD(ring_carrier(quotient_ring (poly_ring f (:1))
              (ideal_generated (poly_ring f (:1)) {p}))) =
       CARD(ring_carrier f) EXP (poly_deg f p)`,
  ("@binding:Library/rabin_test.ml:152:4:QUOTIENT_POLY_RING_FINITE_CARD:0", {miz|!(f :(A)ring) p.
    field (f :(A)ring) /\
    FINITE (ring_carrier (f :(A)ring)) /\
    ring_irreducible (poly_ring (f :(A)ring) (:1)) p
    ==> field
        (quotient_ring (poly_ring (f :(A)ring) (:1))
        (ideal_generated (poly_ring (f :(A)ring) (:1)) {p})) /\
        FINITE
        (ring_carrier
        (quotient_ring (poly_ring (f :(A)ring) (:1))
        (ideal_generated (poly_ring (f :(A)ring) (:1)) {p}))) /\
        CARD
        (ring_carrier
        (quotient_ring (poly_ring (f :(A)ring) (:1))
        (ideal_generated (poly_ring (f :(A)ring) (:1)) {p}))) =
        CARD (ring_carrier (f :(A)ring)) EXP poly_deg (f :(A)ring) p [1]
proof
  let f be (A)ring;
  let p be (1->num)->A;
  ring_irreducible (poly_ring f (:1)) p
  ==> FINITE (ring_carrier f)
  ==> field f
  ==> field
      (quotient_ring (poly_ring f (:1))
      (ideal_generated (poly_ring f (:1)) {p})) /\
      FINITE
      (ring_carrier
      (quotient_ring (poly_ring f (:1))
      (ideal_generated (poly_ring f (:1)) {p}))) /\
      CARD
      (ring_carrier
      (quotient_ring (poly_ring f (:1))
      (ideal_generated (poly_ring f (:1)) {p}))) =
      CARD (ring_carrier f) EXP poly_deg f p [2]
  proof
    assume ring_irreducible (poly_ring f (:1)) p [3];
    assume FINITE (ring_carrier f) [4];
    assume field f [5];
    p IN ring_carrier (poly_ring f (:1)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ring_irreducible]),5,4,3;
    p IN ring_carrier (poly_ring f (:1))
    ==> field
    (quotient_ring (poly_ring f (:1))
    (ideal_generated (poly_ring f (:1)) {p})) /\
    FINITE
    (ring_carrier
    (quotient_ring (poly_ring f (:1))
    (ideal_generated (poly_ring f (:1)) {p}))) /\
    CARD
    (ring_carrier
    (quotient_ring (poly_ring f (:1))
    (ideal_generated (poly_ring f (:1)) {p}))) =
    CARD (ring_carrier f) EXP poly_deg f p [7]
    proof
      assume p IN ring_carrier (poly_ring f (:1)) [8];
      !R.
          poly_ring f (:1) = R
          ==> p IN ring_carrier R
          ==> ring_irreducible R p
          ==> field (quotient_ring R (ideal_generated R {p})) /\
              FINITE
              (ring_carrier (quotient_ring R (ideal_generated R {p}))) /\
              CARD
              (ring_carrier (quotient_ring R (ideal_generated R {p}))) =
              CARD (ring_carrier f) EXP poly_deg f p [9]
      proof
        let R be ((1->num)->A)ring;
        assume poly_ring f (:1) = R [10];
        assume p IN ring_carrier R [11];
        assume ring_irreducible R p [12];
        !J.
            ideal_generated R {p} = J
            ==> field (quotient_ring R J) /\
                FINITE (ring_carrier (quotient_ring R J)) /\
                CARD (ring_carrier (quotient_ring R J)) =
                CARD (ring_carrier f) EXP poly_deg f p [13]
        proof
          let J be ((1->num)->A)->bool;
          assume ideal_generated R {p} = J [14];
          !K.
              quotient_ring R J = K
              ==> field K /\
                  FINITE (ring_carrier K) /\
                  CARD (ring_carrier K) =
                  CARD (ring_carrier f) EXP poly_deg f p [15]
          proof
            let K be (((1->num)->A)->bool)ring;
            assume quotient_ring R J = K [16];
            !h.
                ring_coset R J o poly_const f = h
                ==> field K /\
                    FINITE (ring_carrier K) /\
                    CARD (ring_carrier K) =
                    CARD (ring_carrier f) EXP poly_deg f p [17]
            proof
              let h be A->((1->num)->A)->bool;
              assume ring_coset R J o poly_const f = h [18];
              !a.
                  ring_coset R J (poly_var f one) = a
                  ==> field K /\
                      FINITE (ring_carrier K) /\
                      CARD (ring_carrier K) =
                      CARD (ring_carrier f) EXP poly_deg f p [19]
              proof
                let a be ((1->num)->A)->bool;
                assume ring_coset R J (poly_var f one) = a [20];
                PID (poly_ring f (:1)) [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PID_POLY_RING]),5,4,12,11,10,14,16,18,20;
                PID R [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "R"),5,4,12,11,10,14,16,18,20,21;
                PID R
                ==> field K /\
                    FINITE (ring_carrier K) /\
                    CARD (ring_carrier K) =
                    CARD (ring_carrier f) EXP poly_deg f p [23]
                proof
                  assume PID R [24];
                  maximal_ideal R (ideal_generated R {p}) /\
                  ring_ideal R (ideal_generated R {p}) [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL; MAXIMAL_IMP_RING_IDEAL]),5,4,12,11,10,14,16,18,20,24;
                  maximal_ideal R J /\ ring_ideal R J [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "J"),5,4,12,11,10,14,16,18,20,24,25;
                  ring_ideal R J
                  ==> maximal_ideal R J
                  ==> field K /\
                      FINITE (ring_carrier K) /\
                      CARD (ring_carrier K) =
                      CARD (ring_carrier f) EXP poly_deg f p [27]
                  proof
                    assume ring_ideal R J [28];
                    assume maximal_ideal R J [29];
                    field (quotient_ring R J) [30]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FIELD_QUOTIENT_RING]),5,4,12,11,10,14,16,18,20,24,29,28;
                    field K [31]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "K"),5,4,12,11,10,14,16,18,20,24,29,28,30;
                    field K
                    ==> field K /\
                        FINITE (ring_carrier K) /\
                        CARD (ring_carrier K) =
                        CARD (ring_carrier f) EXP poly_deg f p [32]
                    proof
                      assume field K [33];
                      maximal_ideal (poly_ring f (:1))
                      (ideal_generated (poly_ring f (:1)) {p}) [34]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33;
                      field f /\
                      maximal_ideal (poly_ring f (:1))
                      (ideal_generated (poly_ring f (:1)) {p}) [35]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,5,34;
                      field_extension
                      (f,
                       quotient_ring (poly_ring f (:1))
                       (ideal_generated (poly_ring f (:1)) {p}))
                      (ring_coset (poly_ring f (:1))
                       (ideal_generated (poly_ring f (:1)) {p}) o
                       poly_const f) [36]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC KRONECKER_FIELD_EXTENSION),5,4,12,11,10,14,16,18,20,24,29,28,33,35;
                      field_extension
                      (f,quotient_ring R (ideal_generated R {p}))
                      (ring_coset R (ideal_generated R {p}) o
                       poly_const f) [37]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "R"),5,4,12,11,10,14,16,18,20,24,29,28,33,36;
                      field_extension (f,quotient_ring R J)
                      (ring_coset R J o poly_const f) [38]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "J"),5,4,12,11,10,14,16,18,20,24,29,28,33,37;
                      field_extension (f,quotient_ring R J) h [39]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "h"),5,4,12,11,10,14,16,18,20,24,29,28,33,38;
                      field_extension (f,K) h [40]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "K"),5,4,12,11,10,14,16,18,20,24,29,28,33,39;
                      field_extension (f,K) h
                      ==> field K /\
                          FINITE (ring_carrier K) /\
                          CARD (ring_carrier K) =
                          CARD (ring_carrier f) EXP poly_deg f p [41]
                      proof
                        assume field_extension (f,K) h [42];
                        ring_homomorphism (R,quotient_ring R J)
                        (ring_coset R J) [43]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RING_HOMOMORPHISM_RING_COSET]),5,4,12,11,10,14,16,18,20,24,29,28,33,42;
                        ring_homomorphism (R,K) (ring_coset R J) [44]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "K"),5,4,12,11,10,14,16,18,20,24,29,28,33,42,43;
                        ring_homomorphism (R,K) (ring_coset R J)
                        ==> field K /\
                            FINITE (ring_carrier K) /\
                            CARD (ring_carrier K) =
                            CARD (ring_carrier f) EXP poly_deg f p [45]
                        proof
                          assume ring_homomorphism (R,K)
                                 (ring_coset R J) [46];
                          ring_homomorphism (f,K) h [47]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46;
                          ring_homomorphism (f,K) h
                          ==> field K /\
                              FINITE (ring_carrier K) /\
                              CARD (ring_carrier K) =
                              CARD (ring_carrier f) EXP poly_deg f p [48]
                          proof
                            assume ring_homomorphism (f,K) h [49];
                            poly_var f one IN
                            ring_carrier (poly_ring f (:1)) [50]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [POLY_VAR_UNIV]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49;
                            poly_var f one IN ring_carrier R [51]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "R"),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,50;
                            poly_var f one IN ring_carrier R
                            ==> a IN ring_carrier K [52]
                            proof
                              assume poly_var f one IN ring_carrier R [53];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ring_homomorphism; IN_IMAGE; SUBSET]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,53;
                            a IN ring_carrier K [54] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "poly_var (f:A ring) one IN ring_carrier R")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,51,52;
                            a IN ring_carrier K
                            ==> field K /\
                                FINITE (ring_carrier K) /\
                                CARD (ring_carrier K) =
                                CARD (ring_carrier f) EXP poly_deg f p [55]
                            proof
                              assume a IN ring_carrier K [56];
                              !g.
                                  g IN ring_carrier R
                                  ==> poly_extend (f,K) h (\v. a) g =
                                      ring_coset R J g [57]
                              proof
                                let g be (1->num)->A;
                                g IN ring_carrier R
                                ==> poly_extend (f,K) h (\v. a) g =
                                    ring_coset R J g [58]
                                proof
                                  assume g IN ring_carrier R [59];
                                  !c.
                                      c IN ring_carrier f
                                      ==> ring_coset R J
                                          (poly_const f c) =
                                          h c [60]
                                  proof
                                    let c be A;
                                    c IN ring_carrier f
                                    ==> ring_coset R J (poly_const f c) =
                                        h c [61]
                                    proof
                                      assume c IN ring_carrier f [62];
                                      ring_coset R J (poly_const f c) =
                                      (ring_coset R J o poly_const f) c [63]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [o_THM]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,59,62;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "h"),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,59,62,63;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,59,61;
                                  !a.
                                      a IN ring_carrier f
                                      ==> ring_coset R J
                                          (poly_const f a) =
                                          h a [64]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "c:A")),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,59,60;
                                  !i.
                                      i IN (:1)
                                      ==> ring_coset R J (poly_var f i) =
                                          a [65]
                                  proof
                                    let i be 1;
                                    i = one [66]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [one]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,59;
                                    ring_coset R J (poly_var f i) = a [67]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "i:1 = one") SUBST1_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,59,66,20;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNIV]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,59,67;
                                  (!a.
                                       a IN ring_carrier f
                                       ==> ring_coset R J
                                           (poly_const f a) =
                                           h a) /\
                                  (!i.
                                       i IN (:1)
                                       ==> ring_coset R J
                                           (poly_var f i) =
                                           a) [68]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,59,64,65;
                                  ((!a.
                                        a IN ring_carrier f
                                        ==> ring_coset R J
                                            (poly_const f a) =
                                            h a) /\
                                   (!i.
                                        i IN (:1)
                                        ==> ring_coset R J
                                            (poly_var f i) =
                                            a)
                                   ==> poly_extend (f,K) h (\v. a) g =
                                       ring_coset R J g)
                                  ==> poly_extend (f,K) h (\v. a) g =
                                      ring_coset R J g [69]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,59,68;
                                  (ring_homomorphism (f,K) h /\
                                   ring_homomorphism
                                   (poly_ring f (:1),K)
                                   (ring_coset R J) /\
                                   (!a.
                                        a IN ring_carrier f
                                        ==> ring_coset R J
                                            (poly_const f a) =
                                            h a) /\
                                   (!i.
                                        i IN (:1)
                                        ==> ring_coset R J
                                            (poly_var f i) =
                                            (\v. a) i) /\
                                   g IN ring_carrier (poly_ring f (:1))
                                   ==> poly_extend (f,K) h (\v. a) g =
                                       ring_coset R J g)
                                  ==> poly_extend (f,K) h (\v. a) g =
                                      ring_coset R J g [70]
                                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,59,69;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A ring";
     parse_term "K:(((1->num)->A)->bool)ring";
     parse_term "(:1)";
     parse_term "h:A->((1->num)->A)->bool";
     parse_term "(\\v:1. a:((1->num)->A)->bool)";
     parse_term "ring_coset R (J:((1->num)->A)->bool)";
     parse_term "g:(1->num)->A"] POLY_EXTEND_UNIQUE)),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,59,70;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,58;
                              (!g.
                                   g IN ring_carrier R
                                   ==> poly_extend (f,K) h (\v. a) g =
                                       ring_coset R J g)
                              ==> field K /\
                                  FINITE (ring_carrier K) /\
                                  CARD (ring_carrier K) =
                                  CARD (ring_carrier f) EXP
                                  poly_deg f p [71]
                              proof
                                assume !g.
                                           g IN ring_carrier R
                                           ==> poly_extend (f,K) h
                                               (\v. a)
                                               g =
                                               ring_coset R J g [72];
                                p IN ideal_generated R {p} [73]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IDEAL_GENERATED_SELF]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,11;
                                p IN J [74]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "J"),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,73;
                                p IN J
                                ==> field K /\
                                    FINITE (ring_carrier K) /\
                                    CARD (ring_carrier K) =
                                    CARD (ring_carrier f) EXP
                                    poly_deg f p [75]
                                proof
                                  assume p IN J [76];
                                  ring_coset R J p = J [77]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RING_COSET_EQ_IDEAL]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76;
                                  ring_coset R J p =
                                  ring_0 (quotient_ring R J) [78]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [QUOTIENT_RING_0]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,77;
                                  ring_coset R J p = ring_0 K [79]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "K"),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,78;
                                  ring_coset R J p = ring_0 K
                                  ==> field K /\
                                      FINITE (ring_carrier K) /\
                                      CARD (ring_carrier K) =
                                      CARD (ring_carrier f) EXP
                                      poly_deg f p [80]
                                  proof
                                    assume ring_coset R J p = ring_0 K [81];
                                    ~(p = ring_0 R) [82]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ring_irreducible; POLY_RING_CLAUSES]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81;
                                    poly_extend (f,K) h (\v. a) p =
                                    ring_coset R J p [83]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81;
                                    poly_extend (f,K) h (\v. a) p =
                                    ring_0 K [84]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "poly_extend (f:A ring,K:(((1->num)->A)->bool)ring)\n       h (\\v:1. a) p = ring_coset R (J:((1->num)->A)->bool) p")
  SUBST1_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,83,81;
                                    ~(p = ring_0 R) /\
                                    poly_extend (f,K) h (\v. a) p =
                                    ring_0 K [85]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,82,84;
                                    p IN
                                    ring_carrier (poly_ring f (:1)) /\
                                    ~(p = ring_0 (poly_ring f (:1))) /\
                                    poly_extend (f,K) h (\v. a) p =
                                    ring_0 K [86]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,85;
                                    ?p.
                                        p IN
                                        ring_carrier (poly_ring f (:1)) /\
                                        ~(p =
                                          ring_0 (poly_ring f (:1))) /\
                                        poly_extend (f,K) h (\v. a) p =
                                        ring_0 K [87]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:(1->num)->A")),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,86;
                                    a IN ring_carrier K /\
                                    (?p.
                                         p IN
                                         ring_carrier
                                         (poly_ring f (:1)) /\
                                         ~(p =
                                           ring_0 (poly_ring f (:1))) /\
                                         poly_extend (f,K) h (\v. a) p =
                                         ring_0 K) [88]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,56,87;
                                    algebraic_over (f,K) h a [89]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [algebraic_over]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,88;
                                    algebraic_over (f,K) h a
                                    ==> field K /\
                                        FINITE (ring_carrier K) /\
                                        CARD (ring_carrier K) =
                                        CARD (ring_carrier f) EXP
                                        poly_deg f p [90]
                                    proof
                                      assume algebraic_over (f,K) h a [91];
                                      ring_carrier (quotient_ring R J) =
                                      {ring_coset R J x | x | x IN
                                                              ring_carrier
                                                              R} [92]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [QUOTIENT_RING_CARRIER]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91;
                                      ring_carrier K =
                                      {ring_coset R J x | x | x IN
                                                              ring_carrier
                                                              R} [93]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "K"),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,92;
                                      !g.
                                          g IN ring_carrier R
                                          ==> (?x'.
                                                   ring_coset R J g =
                                                   poly_extend (f,K) h
                                                   (\v. a)
                                                   x' /\
                                                   x' IN ring_carrier R) [94]
                                      proof
                                        let g be (1->num)->A;
                                        g IN ring_carrier R
                                        ==> (?x'.
                                                 ring_coset R J g =
                                                 poly_extend (f,K) h
                                                 (\v. a)
                                                 x' /\
                                                 x' IN ring_carrier R) [95]
                                        proof
                                          assume g IN ring_carrier R [96];
                                          ring_coset R J g =
                                          poly_extend (f,K) h (\v. a) g /\
                                          g IN ring_carrier R [97]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,96;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "g:(1->num)->A")),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,96,97;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,95;
                                      !x.
                                          x IN ring_carrier R
                                          ==> (?x'.
                                                   ring_coset R J x =
                                                   poly_extend (f,K) h
                                                   (\v. a)
                                                   x' /\
                                                   x' IN ring_carrier R) [98]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "g:(1->num)->A")),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,94;
                                      {ring_coset R J x | x | x IN
                                                              ring_carrier
                                                              R} SUBSET
                                      IMAGE
                                      (poly_extend (f,K) h (\v. a))
                                      (ring_carrier R) [99]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_GSPEC; IN_IMAGE]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,98;
                                      ring_carrier K SUBSET
                                      IMAGE
                                      (poly_extend (f,K) h (\v. a))
                                      (ring_carrier R) [100]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_carrier(K:(((1->num)->A)->bool)ring) =\n      {ring_coset R (J:((1->num)->A)->bool) x |x| x IN ring_carrier R}")
  SUBST1_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,93,99;
                                      IMAGE
                                      (poly_extend (f,K) h (\v. a))
                                      (ring_carrier R) =
                                      ring_carrier
                                      (subring_generated K
                                      (a INSERT
                                       IMAGE h (ring_carrier f)))
                                      ==> ring_carrier K SUBSET
                                          ring_carrier
                                          (subring_generated K
                                          (a INSERT
                                           IMAGE h (ring_carrier f))) [101]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [GSYM th])),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,100;
                                      (ring_homomorphism (f,K) h /\
                                       a IN ring_carrier K
                                       ==> IMAGE
                                           (poly_extend (f,K) h
                                           (\v. a))
                                           (ring_carrier
                                           (poly_ring f (:1))) =
                                           ring_carrier
                                           (subring_generated K
                                           (a INSERT
                                            IMAGE h (ring_carrier f))))
                                      ==> ring_carrier K SUBSET
                                          ring_carrier
                                          (subring_generated K
                                          (a INSERT
                                           IMAGE h (ring_carrier f))) [102]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,101;
                                      ring_carrier K SUBSET
                                      ring_carrier
                                      (subring_generated K
                                      (a INSERT
                                       IMAGE h (ring_carrier f))) [103]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "h:A->((1->num)->A)->bool";
     parse_term "f:A ring";
     parse_term "K:(((1->num)->A)->bool)ring";
     parse_term "a:((1->num)->A)->bool"] IMAGE_POLY_EXTEND_1)),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,102;
                                      subring_generated K
                                      (a INSERT
                                       IMAGE h (ring_carrier f)) =
                                      K [104]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBRING_GENERATED_SUPERSET]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,103;
                                      subring_generated K
                                      (a INSERT
                                       IMAGE h (ring_carrier f)) =
                                      K
                                      ==> field K /\
                                          FINITE (ring_carrier K) /\
                                          CARD (ring_carrier K) =
                                          CARD (ring_carrier f) EXP
                                          poly_deg f p [105]
                                      proof
                                        assume subring_generated K
                                               (a INSERT
                                                IMAGE h
                                                (ring_carrier f)) =
                                               K [106];
                                        (field_extension (f,K) h /\
                                         algebraic_over (f,K) h a
                                         ==> finite_extension
                                             (f,
                                              subring_generated K
                                              (a INSERT
                                               IMAGE h (ring_carrier f)))
                                             h)
                                        ==> finite_extension (f,K) h [107]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106;
                                        finite_extension (f,K) h [108]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "h:A->((1->num)->A)->bool";
     parse_term "f:A ring";
     parse_term "K:(((1->num)->A)->bool)ring";
     parse_term "a:((1->num)->A)->bool"] FINITE_SIMPLE_ALGEBRAIC_EXTENSION)),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,107;
                                        finite_extension (f,K) h
                                        ==> field K /\
                                            FINITE (ring_carrier K) /\
                                            CARD (ring_carrier K) =
                                            CARD (ring_carrier f) EXP
                                            poly_deg f p [109]
                                        proof
                                          assume finite_extension (f,K)
                                                 h [110];
                                          !b.
                                              ring_basis (f,K) h b
                                              ==> FINITE b
                                              ==> field K /\
                                                  FINITE
                                                  (ring_carrier K) /\
                                                  CARD (ring_carrier K) =
                                                  CARD (ring_carrier f) EXP
                                                  poly_deg f p [111]
                                          proof
                                            let b be (((1->num)->A)->bool)->bool;
                                            assume ring_basis (f,K) h b [112];
                                            assume FINITE b [113];
                                            FINITE (ring_carrier K)
                                            ==> FINITE (ring_carrier K) /\
                                                CARD (ring_carrier f) EXP
                                                CARD b =
                                                CARD (ring_carrier f) EXP
                                                poly_deg f p [114]
                                            proof
                                              assume FINITE
                                                     (ring_carrier K) [115];
                                              !d.
                                                  poly_deg f p = d
                                                  ==> CARD b = d [116]
                                              proof
                                                let d be num;
                                                assume poly_deg f p = d [117];
                                                ~(p = ring_0 R)
                                                ==> CARD b <= d [118]
                                                proof
                                                  assume ~(p =
                                                           ring_0 R) [119];
                                                  poly_extend (f,K) h
                                                  (\v. a)
                                                  p =
                                                  ring_0 K
                                                  ==> CARD b <= d [120]
                                                  proof
                                                    assume poly_extend
                                                           (f,K)
                                                           h
                                                           (\v. a)
                                                           p =
                                                           ring_0 K [121];
                                                    ring_independent
                                                    (f,K)
                                                    h
                                                    b [122]
                                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ring_basis]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121;
                                                    ring_independent
                                                    (f,K)
                                                    h
                                                    b
                                                    ==> CARD b <= d [123]
                                                    proof
                                                      assume ring_independent
                                                             (f,K)
                                                             h
                                                             b [124];
                                                      b SUBSET
                                                      ring_carrier K [125]
                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ring_independent]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124;
                                                      b SUBSET
                                                      ring_carrier K
                                                      ==> CARD b <= d [126]
                                                      proof
                                                        assume b SUBSET
                                                               ring_carrier
                                                               K [127];
                                                        ring_carrier K =
                                                        ring_span (f,K)
                                                        h
                                                        {ring_pow K a n | 
                                                        n <
                                                        d}
                                                        ==> CARD b <= d [128]
                                                        proof
                                                          assume ring_carrier
                                                                 K =
                                                                 ring_span
                                                                 (f,K)
                                                                 h
                                                                 {ring_pow
                                                                  K
                                                                  a
                                                                  n | 
                                                                 n <
                                                                 d} [129];
                                                          !n.
                                                              n < d
                                                              ==> 
                                                              ring_pow
                                                              K
                                                              a
                                                              n IN
                                                              ring_carrier
                                                              K [130]
                                                          proof
                                                            let n be num;
                                                            n < d
                                                            ==> ring_pow
                                                                K
                                                                a
                                                                n IN
                                                                ring_carrier
                                                                K [131]
                                                            proof
                                                              assume n < d [132];
                                                            qed
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RING_POW),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,132,56;
                                                          qed
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,131;
                                                          {ring_pow K a
                                                           n | n < d} SUBSET
                                                          ring_carrier
                                                          K [133]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_GSPEC]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,130;
                                                          FINITE
                                                          {n | n < d} [134]
                                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [FINITE_NUMSEG_LT]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129;
                                                          FINITE
                                                          (IMAGE
                                                           (\n.
                                                                ring_pow
                                                                K
                                                                a
                                                                n)
                                                          {n | n < d}) [135]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_IMAGE),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,134;
                                                          FINITE
                                                          {ring_pow K a
                                                           n | n < d} [136]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,135;
                                                          ring_span
                                                          (f,K)
                                                          h
                                                          {ring_pow K a
                                                           n | n < d} =
                                                          ring_carrier
                                                          K [137]
                                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129;
                                                          b SUBSET
                                                          ring_span
                                                          (f,K)
                                                          h
                                                          {ring_pow K a
                                                           n | n < d} [138]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_span (f:A ring,K:(((1->num)->A)->bool)ring)\n        (h:A->((1->num)->A)->bool)\n        {ring_pow K (a:((1->num)->A)->bool) n | n < d} =\n       ring_carrier (K:(((1->num)->A)->bool)ring)")
  (fun th -> REWRITE_TAC [th])),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,137,127;
                                                          field f /\
                                                          ring_homomorphism
                                                          (f,K)
                                                          h /\
                                                          {ring_pow K a
                                                           n | n < d} SUBSET
                                                          ring_carrier
                                                          K /\
                                                          FINITE
                                                          {ring_pow K a
                                                           n | n < d} /\
                                                          ring_independent
                                                          (f,K)
                                                          h
                                                          b /\
                                                          b SUBSET
                                                          ring_span
                                                          (f,K)
                                                          h
                                                          {ring_pow K a
                                                           n | n < d} [139]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 6 (REPEAT CONJ_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,5,49,133,136,124,138;
                                                          CARD
                                                          (IMAGE
                                                           (\n.
                                                                ring_pow
                                                                K
                                                                a
                                                                n)
                                                          {n | n < d}) <=
                                                          CARD
                                                          {n | n < d} [140]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_IMAGE_LE),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,134;
                                                          CARD
                                                          {n | n < d} <=
                                                          d [141]
                                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [CARD_NUMSEG_LT; LE_REFL]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129;
                                                          CARD
                                                          (IMAGE
                                                           (\n.
                                                                ring_pow
                                                                K
                                                                a
                                                                n)
                                                          {n | n < d}) <=
                                                          CARD
                                                          {n | n < d} /\
                                                          CARD
                                                          {n | n < d} <=
                                                          d [142]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,140,141;
                                                          CARD
                                                          (IMAGE
                                                           (\n.
                                                                ring_pow
                                                                K
                                                                a
                                                                n)
                                                          {n | n < d}) <=
                                                          d [143]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "CARD {n:num | n < d}")),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,142;
                                                          CARD
                                                          {ring_pow K a
                                                           n | n < d} <=
                                                          d [144]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,143;
                                                          CARD b <=
                                                          CARD
                                                          {ring_pow K a
                                                           n | n < d}
                                                          ==> CARD b <=
                                                              d [145]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "b <= c ==> a <= b ==> a <= c"))),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,144;
                                                          FINITE b /\
                                                          CARD b <=
                                                          CARD
                                                          {ring_pow K a
                                                           n | n < d}
                                                          ==> CARD b <=
                                                              d [146]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> MP_TAC (CONJUNCT2 th))),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,145;
                                                          (field f /\
                                                           ring_homomorphism
                                                           (f,K)
                                                           h /\
                                                           {ring_pow K
                                                            a
                                                            n | n < d} SUBSET
                                                           ring_carrier
                                                           K /\
                                                           FINITE
                                                           {ring_pow K
                                                            a
                                                            n | n < d} /\
                                                           ring_independent
                                                           (f,K)
                                                           h
                                                           b /\
                                                           b SUBSET
                                                           ring_span
                                                           (f,K)
                                                           h
                                                           {ring_pow K
                                                            a
                                                            n | n < d}
                                                           ==> FINITE b /\
                                                               CARD b <=
                                                               CARD
                                                               {ring_pow
                                                                K
                                                                a
                                                                n | 
                                                               n <
                                                               d})
                                                          ==> CARD b <=
                                                              d [147]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,139,146;
                                                        qed
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "h:A->((1->num)->A)->bool";
     parse_term "f:A ring";
     parse_term "K:(((1->num)->A)->bool)ring";
     parse_term "b:(((1->num)->A)->bool)->bool";
     parse_term
       "{ring_pow (K:(((1->num)->A)->bool)ring)\n                (a:((1->num)->A)->bool) n | n < d}"]
     RING_INDEPENDENT_LE_SPAN)),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,129,147;
                                                        (field f /\
                                                         ring_homomorphism
                                                         (f,K)
                                                         h /\
                                                         a IN
                                                         ring_carrier K /\
                                                         p IN
                                                         ring_carrier
                                                         (poly_ring f
                                                         (:1)) /\
                                                         ~(p =
                                                           ring_0
                                                           (poly_ring f
                                                           (:1))) /\
                                                         poly_extend
                                                         (f,K)
                                                         h
                                                         (\v. a)
                                                         p =
                                                         ring_0 K
                                                         ==> ring_carrier
                                                             (subring_generated
                                                              K
                                                             (a INSERT
                                                              IMAGE h
                                                              (ring_carrier
                                                              f))) =
                                                             ring_span
                                                             (f,K)
                                                             h
                                                             {ring_pow
                                                              K
                                                              a
                                                              n | 
                                                             n <
                                                             poly_deg f
                                                             p})
                                                        ==> CARD b <= d [148]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,128;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "h:A->((1->num)->A)->bool";
     parse_term "f:A ring";
     parse_term "K:(((1->num)->A)->bool)ring";
     parse_term "p:(1->num)->A";
     parse_term "a:((1->num)->A)->bool"] RING_SIMPLE_ALGEBRAIC_EXTENSION_SPAN)),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,127,148;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(b:(((1->num)->A)->bool)->bool) SUBSET\n     ring_carrier (K:(((1->num)->A)->bool)ring)")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,124,125,126;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_independent (f:A ring,K:(((1->num)->A)->bool)ring)\n     (h:A->((1->num)->A)->bool) (b:(((1->num)->A)->bool)->bool)")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,121,122,123;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "poly_extend (f:A ring,K:(((1->num)->A)->bool)ring)\n     h (\\v:1. a) p = ring_0 K")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,119,84,120;
                                                CARD b <= d [149]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(p:(1->num)->A = ring_0 R)") ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,82,118;
                                                ring_span (f,K) h b =
                                                ring_carrier K [150]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ring_basis; ring_spanning]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117;
                                                ring_span (f,K) h b =
                                                ring_carrier K
                                                ==> d <= CARD b [151]
                                                proof
                                                  assume ring_span
                                                         (f,K)
                                                         h
                                                         b =
                                                         ring_carrier K [152];
                                                  b SUBSET
                                                  ring_carrier K [153]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ring_basis; ring_independent]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152;
                                                  b SUBSET
                                                  ring_carrier K
                                                  ==> d <= CARD b [154]
                                                  proof
                                                    assume b SUBSET
                                                           ring_carrier
                                                           K [155];
                                                    field f /\
                                                    ring_homomorphism
                                                    (f,K)
                                                    h /\
                                                    a IN ring_carrier K /\
                                                    b HAS_SIZE CARD b /\
                                                    b SUBSET
                                                    ring_carrier K /\
                                                    ring_carrier K SUBSET
                                                    ring_span (f,K) h b [156]
                                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [HAS_SIZE; SUBSET_REFL]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155;
                                                    !q.
                                                        poly_extend
                                                        (f,K)
                                                        h
                                                        (\v. a)
                                                        q =
                                                        ring_0 K
                                                        ==> poly_deg f
                                                            q <=
                                                            CARD b
                                                        ==> ~(q =
                                                              ring_0
                                                              (
                                                              poly_ring
                                                              f
                                                              (:1)))
                                                        ==> q IN
                                                            ring_carrier
                                                            (poly_ring
                                                             f
                                                            (:1))
                                                        ==> d <= CARD b [157]
                                                    proof
                                                      let q be (1->num)->A;
                                                      assume poly_extend
                                                             (f,K)
                                                             h
                                                             (\v. a)
                                                             q =
                                                             ring_0 K [158];
                                                      assume poly_deg f
                                                             q <=
                                                             CARD b [159];
                                                      assume ~(q =
                                                               ring_0
                                                               (poly_ring
                                                                f
                                                               (:1))) [160];
                                                      assume q IN
                                                             ring_carrier
                                                             (poly_ring
                                                              f
                                                             (:1)) [161];
                                                      q IN
                                                      ring_carrier R [162]
                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158;
                                                      q IN
                                                      ring_carrier R
                                                      ==> d <= CARD b [163]
                                                      proof
                                                        assume q IN
                                                               ring_carrier
                                                               R [164];
                                                        ring_0 K =
                                                        ring_0 K [165]
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164;
                                                        ring_0 K =
                                                        ring_coset R J
                                                        q
                                                        ==> ring_coset
                                                            R
                                                            J
                                                            q =
                                                            ring_0 K [166]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,165;
                                                        (q IN
                                                         ring_carrier R
                                                         ==> poly_extend
                                                             (f,K)
                                                             h
                                                             (\v. a)
                                                             q =
                                                             ring_coset
                                                             R
                                                             J
                                                             q)
                                                        ==> ring_coset
                                                            R
                                                            J
                                                            q =
                                                            ring_0 K [167]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,166;
                                                        ring_coset R J
                                                        q =
                                                        ring_0 K [168]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> MP_TAC (SPEC (parse_term "q:(1->num)->A") th))),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,167;
                                                        ring_coset R J
                                                        q =
                                                        ring_0 K
                                                        ==> d <= CARD b [169]
                                                        proof
                                                          assume ring_coset
                                                                 R
                                                                 J
                                                                 q =
                                                                 ring_0
                                                                 K [170];
                                                          ring_kernel
                                                          (R,
                                                           subring_generated
                                                           K
                                                           (a INSERT
                                                            IMAGE h
                                                            (ring_carrier
                                                            f)))
                                                          (ring_coset R
                                                          J) =
                                                          J [171]
                                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RING_KERNEL_RING_COSET]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170;
                                                          ring_kernel
                                                          (R,K)
                                                          (ring_coset R
                                                          J) =
                                                          J [172]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "K"),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,171;
                                                          q IN
                                                          ring_carrier
                                                          R /\
                                                          ring_coset R
                                                          J
                                                          q =
                                                          ring_0 K [173]
                                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170;
                                                          q IN
                                                          ring_kernel
                                                          (R,K)
                                                          (ring_coset R
                                                          J) [174]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ring_kernel; IN_ELIM_THM]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,173;
                                                          q IN J [175]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "ring_kernel(R,K) (ring_coset R (J:((1->num)->A)->bool)) = J")
  ((o) SUBST1_TAC SYM)),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,172,174;
                                                          q IN J
                                                          ==> d <=
                                                              CARD b [176]
                                                          proof
                                                            assume q IN
                                                                   J [177];
                                                            (p IN
                                                             ring_carrier
                                                             R
                                                             ==> (q IN
                                                                  ideal_generated
                                                                  R
                                                                  {p}) =
                                                                 ring_divides
                                                                 R
                                                                 p
                                                                 q)
                                                            ==> ring_divides
                                                                R
                                                                p
                                                                q [178]
                                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177;
                                                            ring_divides
                                                            R
                                                            p
                                                            q [179]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "R:((1->num)->A)ring";
     parse_term "p:(1->num)->A";
     parse_term "q:(1->num)->A"] IN_IDEAL_GENERATED_SING_EQ)),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,178;
                                                            ring_divides
                                                            R
                                                            p
                                                            q
                                                            ==> d <=
                                                                CARD b [180]
                                                            proof
                                                              assume ring_divides R p q [181];
                                                              !s.
                                                                  q =
                                                                  poly_mul
                                                                  f
                                                                  p
                                                                  s
                                                                  ==> 
                                                                  ring_polynomial
                                                                  f
                                                                  s
                                                                  ==> 
                                                                  ring_polynomial
                                                                  f
                                                                  q
                                                                  ==> 
                                                                  ring_polynomial
                                                                  f
                                                                  p
                                                                  ==> 
                                                                  poly_deg
                                                                  f
                                                                  p <=
                                                                  poly_deg
                                                                  f
                                                                  q [182]
                                                              proof
                                                                let s be (1->num)->A;
                                                                assume q = poly_mul f p s [183];
                                                                assume ring_polynomial f s [184];
                                                                assume ring_polynomial f q [185];
                                                                assume ring_polynomial f p [186];
                                                                poly_0
                                                                f =
                                                                ring_0
                                                                (poly_ring
                                                                 f
                                                                (:1)) [187]
                                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [POLY_RING_CLAUSES]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183;
                                                                poly_0
                                                                f =
                                                                ring_0
                                                                R [188]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "R"),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,187;
                                                                (!a b.
                                                                    a IN
                                                                    ring_carrier
                                                                    R /\
                                                                    b IN
                                                                    ring_carrier
                                                                    R /\
                                                                    ring_mul
                                                                    R
                                                                    a
                                                                    b =
                                                                    p
                                                                    ==> 
                                                                    ring_unit
                                                                    R
                                                                    a \/
                                                                    ring_unit
                                                                    R
                                                                    b)
                                                                ==> ~
                                                                ring_unit
                                                                R
                                                                p
                                                                ==> ~
                                                                (p =
                                                                 ring_0
                                                                 R)
                                                                ==> ~
                                                                    (p =
                                                                    ring_0
                                                                    R) /\
                                                                    ~
                                                                    (s =
                                                                    ring_0
                                                                    R) [189]
                                                                proof
                                                                  assume !a b.
                                                                             a IN ring_carrier R /\ b IN ring_carrier R /\ ring_mul R a b = p
                                                                             ==> ring_unit R a \/ ring_unit R b [190];
                                                                  assume ~ring_unit R p [191];
                                                                  assume ~(p = ring_0 R) [192];
                                                                  s =
                                                                  ring_0
                                                                  R
                                                                  ==> F [193]
                                                                  proof
                                                                    assume s = ring_0 R [194];
                                                                    ring_mul
                                                                    R
                                                                    p
                                                                    (ring_0
                                                                    R) =
                                                                    ring_0
                                                                    R [195]
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RING_MUL_RZERO),5,4,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,192,191,190,194,11;
                                                                    ring_mul
                                                                    R
                                                                    p
                                                                    (ring_0
                                                                    R) =
                                                                    ring_0
                                                                    R
                                                                    ==> F [196]
                                                                    proof
                                                                      assume ring_mul R p (ring_0 R) = ring_0 R [197];
                                                                      poly_mul f p (ring_0 (poly_ring f (:1))) =
                                                                      ring_mul (poly_ring f (:1)) p (ring_0 (poly_ring f (:1))) [198]
                                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [POLY_RING_CLAUSES]),5,4,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,192,191,190,194,197;
                                                                      poly_mul f p (ring_0 R) = ring_mul R p (ring_0 R) [199]
                                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "R"),5,4,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,192,191,190,194,197,198;
                                                                      poly_mul f p (ring_0 R) = ring_mul R p (ring_0 R) ==> F [200]
                                                                      proof
                                                                        assume poly_mul f p (ring_0 R) = ring_mul R p (ring_0 R) [201];
                                                                      qed
                                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,192,191,190,194,197,201;
                                                                    qed
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "poly_mul (f:A ring) (p:(1->num)->A)\n        (ring_0 (R:((1->num)->A)ring)) =\n        ring_mul R p (ring_0 R)")
  ASSUME_TAC),5,4,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,192,191,190,194,197,199,200;
                                                                  qed
                                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_mul (R:((1->num)->A)ring) (p:(1->num)->A)\n        (ring_0 R) = ring_0 R")
  ASSUME_TAC),5,4,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,192,191,190,194,195,196;
                                                                  ~(s =
                                                                    ring_0
                                                                    R) [202]
                                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,192,191,190,193;
                                                                qed
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,192,191,190,192,202;
                                                                ~(p =
                                                                  ring_0
                                                                  R) /\
                                                                ~(s =
                                                                  ring_0
                                                                  R) [203]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [ring_irreducible]))),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,189;
                                                                (p =
                                                                 ring_0
                                                                 R) =
                                                                s =
                                                                ring_0
                                                                R [204]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~p /\\ ~q ==> (p <=> q)"))),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,203;
                                                                (p =
                                                                 poly_0
                                                                 f) =
                                                                s =
                                                                poly_0
                                                                f [205]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "poly_0 (f:A ring) = ring_0 (R:((1->num)->A)ring)")
  (fun th -> REWRITE_TAC [th])),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,188,204;
                                                                integral_domain
                                                                f /\
                                                                ring_polynomial
                                                                f
                                                                p /\
                                                                ring_polynomial
                                                                f
                                                                s /\
                                                                (p =
                                                                 poly_0
                                                                 f) =
                                                                s =
                                                                poly_0
                                                                f [206]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,205;
                                                                poly_deg
                                                                f
                                                                (poly_mul
                                                                 f
                                                                 p
                                                                s) =
                                                                poly_deg
                                                                f
                                                                p +
                                                                poly_deg
                                                                f
                                                                s [207]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POLY_DEG_MUL),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,206;
                                                                poly_deg
                                                                f
                                                                q =
                                                                poly_deg
                                                                f
                                                                p +
                                                                poly_deg
                                                                f
                                                                s [208]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(q:(1->num)->A) = poly_mul (f:A ring) p s")
  SUBST1_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,183,207;
                                                                poly_deg
                                                                f
                                                                q =
                                                                poly_deg
                                                                f
                                                                p +
                                                                poly_deg
                                                                f
                                                                s
                                                                ==> poly_deg
                                                                    f
                                                                    p <=
                                                                    poly_deg
                                                                    f
                                                                    q [209]
                                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183;
                                                              qed
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "poly_deg (f:A ring) (q:(1->num)->A) =\n      poly_deg f (p:(1->num)->A) + poly_deg f (s:(1->num)->A)")
  MP_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,186,185,184,183,208,209;
                                                              ring_polynomial
                                                              f
                                                              p /\
                                                              ring_polynomial
                                                              f
                                                              q /\
                                                              (?x.
                                                                   ring_polynomial
                                                                   f
                                                                   x /\
                                                                   q =
                                                                   poly_mul
                                                                   f
                                                                   p
                                                                   x)
                                                              ==> poly_deg
                                                                  f
                                                                  p <=
                                                                  poly_deg
                                                                  f
                                                                  q [210]
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN (parse_term "s:(1->num)->A") STRIP_ASSUME_TAC)))),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,182;
                                                              p IN
                                                              ring_carrier
                                                              (poly_ring
                                                               f
                                                              (:1)) /\
                                                              q IN
                                                              ring_carrier
                                                              (poly_ring
                                                               f
                                                              (:1)) /\
                                                              (?x.
                                                                   x IN
                                                                   ring_carrier
                                                                   (
                                                                   poly_ring
                                                                   f
                                                                   (:1)) /\
                                                                   q =
                                                                   ring_mul
                                                                   (
                                                                   poly_ring
                                                                   f
                                                                   (:1))
                                                                   p
                                                                   x)
                                                              ==> poly_deg
                                                                  f
                                                                  p <=
                                                                  poly_deg
                                                                  f
                                                                  q [211]
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [POLY_RING_CLAUSES; SUBSET_UNIV; IN_ELIM_THM]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,210;
                                                              p IN
                                                              ring_carrier
                                                              R /\
                                                              q IN
                                                              ring_carrier
                                                              R /\
                                                              (?x.
                                                                   x IN
                                                                   ring_carrier
                                                                   R /\
                                                                   q =
                                                                   ring_mul
                                                                   R
                                                                   p
                                                                   x)
                                                              ==> poly_deg
                                                                  f
                                                                  p <=
                                                                  poly_deg
                                                                  f
                                                                  q [212]
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "R"),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,211;
                                                              poly_deg
                                                              f
                                                              p <=
                                                              poly_deg
                                                              f
                                                              q [213]
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [ring_divides]))),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,181,212;
                                                              d <=
                                                              poly_deg
                                                              f
                                                              q [214]
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "d"),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,181,213;
                                                              d <=
                                                              poly_deg
                                                              f
                                                              q /\
                                                              poly_deg
                                                              f
                                                              q <=
                                                              CARD b [215]
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,181,214,159;
                                                            qed
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "poly_deg (f:A ring) (q:(1->num)->A)")),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,181,215;
                                                          qed
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "ring_divides R (p:(1->num)->A) q") ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,177,179,180;
                                                        qed
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(q:(1->num)->A) IN J") ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,170,175,176;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_coset R (J:((1->num)->A)->bool) (q:(1->num)->A) =\n     ring_0 (K:(((1->num)->A)->bool)ring)")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,164,168,169;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(q:(1->num)->A) IN ring_carrier R") ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,161,160,159,158,162,163;
                                                    (?p.
                                                         p IN
                                                         ring_carrier
                                                         (poly_ring f
                                                         (:1)) /\
                                                         ~(p =
                                                           ring_0
                                                           (poly_ring f
                                                           (:1))) /\
                                                         poly_deg f p <=
                                                         CARD b /\
                                                         poly_extend
                                                         (f,K)
                                                         h
                                                         (\v. a)
                                                         p =
                                                         ring_0 K)
                                                    ==> d <= CARD b [216]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:(1->num)->A") STRIP_ASSUME_TAC)),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,157;
                                                    (field f /\
                                                     ring_homomorphism
                                                     (f,K)
                                                     h /\
                                                     a IN
                                                     ring_carrier K /\
                                                     b HAS_SIZE CARD b /\
                                                     b SUBSET
                                                     ring_carrier K /\
                                                     ring_carrier K SUBSET
                                                     ring_span (f,K) h
                                                     b
                                                     ==> (?p.
                                                              p IN
                                                              ring_carrier
                                                              (
                                                              poly_ring
                                                              f
                                                              (:1)) /\
                                                              ~
                                                              (p =
                                                              ring_0
                                                              (
                                                              poly_ring
                                                              f
                                                              (:1))) /\
                                                              poly_deg
                                                              f
                                                              p <=
                                                              CARD b /\
                                                              poly_extend
                                                              (f,K)
                                                              h
                                                              (\v. a)
                                                              p =
                                                              ring_0 K))
                                                    ==> d <= CARD b [217]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,156,216;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "h:A->((1->num)->A)->bool";
     parse_term "f:A ring";
     parse_term "K:(((1->num)->A)->bool)ring";
     parse_term "a:((1->num)->A)->bool";
     parse_term "b:(((1->num)->A)->bool)->bool";
     parse_term "CARD (b:(((1->num)->A)->bool)->bool)"]
     FINITE_IMP_ALGEBRAIC_EXTENSION_EXPLICIT)),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,155,217;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(b:(((1->num)->A)->bool)->bool) SUBSET\n     ring_carrier (K:(((1->num)->A)->bool)ring)")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,152,153,154;
                                                d <= CARD b [218]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_span (f:A ring,K:(((1->num)->A)->bool)ring)\n     (h:A->((1->num)->A)->bool) (b:(((1->num)->A)->bool)->bool) =\n     ring_carrier K")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,150,151;
                                                CARD b <= d /\
                                                d <= CARD b [219]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,149,218;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM LE_ANTISYM]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,117,219;
                                              CARD b = poly_deg f p [220]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "d = poly_deg (f:A ring) (p:(1->num)->A)")),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,116;
                                              CARD (ring_carrier f) EXP
                                              CARD b =
                                              CARD (ring_carrier f) EXP
                                              poly_deg f p [221]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "CARD (b:(((1->num)->A)->bool)->bool) =\n                poly_deg (f:A ring) (p:(1->num)->A)")
  (fun th -> REWRITE_TAC [th])),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,220;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,115,221;
                                            FINITE (ring_carrier K) /\
                                            CARD (ring_carrier K) =
                                            CARD (ring_carrier f) EXP
                                            CARD b
                                            ==> FINITE (ring_carrier K) /\
                                                CARD (ring_carrier K) =
                                                CARD (ring_carrier f) EXP
                                                poly_deg f p [222]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC [th]))),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,114;
                                            ring_carrier K HAS_SIZE
                                            CARD (ring_carrier f) EXP
                                            CARD b
                                            ==> FINITE (ring_carrier K) /\
                                                CARD (ring_carrier K) =
                                                CARD (ring_carrier f) EXP
                                                poly_deg f p [223]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE]),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,222;
                                            (field_extension (f,K) h /\
                                             ring_basis (f,K) h b /\
                                             FINITE (ring_carrier f) /\
                                             FINITE b
                                             ==> ring_carrier K HAS_SIZE
                                                 CARD (ring_carrier f) EXP
                                                 CARD b)
                                            ==> FINITE (ring_carrier K) /\
                                                CARD (ring_carrier K) =
                                                CARD (ring_carrier f) EXP
                                                poly_deg f p [224]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,223;
                                            FINITE (ring_carrier K) /\
                                            CARD (ring_carrier K) =
                                            CARD (ring_carrier f) EXP
                                            poly_deg f p [225]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "h:A->((1->num)->A)->bool";
     parse_term "f:A ring";
     parse_term "K:(((1->num)->A)->bool)ring";
     parse_term "b:(((1->num)->A)->bool)->bool"] HAS_SIZE_FINITE_EXTENSION)),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,224;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,113,112,33,225;
                                          field_extension (f,K) h /\
                                          (?b.
                                               FINITE b /\
                                               ring_basis (f,K) h b)
                                          ==> field K /\
                                              FINITE (ring_carrier K) /\
                                              CARD (ring_carrier K) =
                                              CARD (ring_carrier f) EXP
                                              poly_deg f p [226]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (fun _ -> ALL_TAC)
     (X_CHOOSE_THEN (parse_term "b:(((1->num)->A)->bool)->bool")
        STRIP_ASSUME_TAC))),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,111;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [FINITE_EXTENSION_BASIS]))),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,110,226;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "finite_extension (f:A ring, K:(((1->num)->A)->bool)ring)\n    (h:A->((1->num)->A)->bool)")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,106,108,109;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "subring_generated K ((a:((1->num)->A)->bool) INSERT\n        IMAGE (h:A->((1->num)->A)->bool) (ring_carrier f)) = K")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,91,104,105;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "algebraic_over (f:A ring,K:(((1->num)->A)->bool)ring)\n      (h:A->((1->num)->A)->bool) (a:((1->num)->A)->bool)")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,81,89,90;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_coset R (J:((1->num)->A)->bool) (p:(1->num)->A) =\n     ring_0 (K:(((1->num)->A)->bool)ring)")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,76,79,80;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p:(1->num)->A IN J") ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,72,74,75;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!g. g IN ring_carrier R\n         ==> poly_extend (f:A ring,K:(((1->num)->A)->bool)ring) h (\\v:1. a) g =\n             ring_coset R (J:((1->num)->A)->bool) g")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,56,57,71;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(a:((1->num)->A)->bool) IN ring_carrier K")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,49,54,55;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_homomorphism (f:A ring, K:(((1->num)->A)->bool)ring)\n    (h:A->((1->num)->A)->bool)")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,46,47,48;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_homomorphism\n    (R:((1->num)->A)ring, K:(((1->num)->A)->bool)ring)\n    (ring_coset R (J:((1->num)->A)->bool))")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,42,44,45;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "field_extension (f:A ring, K:(((1->num)->A)->bool)ring)\n    (h:A->((1->num)->A)->bool)")
  ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,33,40,41;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "field (K:(((1->num)->A)->bool)ring)") ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,29,28,31,32;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "maximal_ideal R (J:((1->num)->A)->bool) /\\\n                ring_ideal R (J:((1->num)->A)->bool)")
  STRIP_ASSUME_TAC),5,4,12,11,10,14,16,18,20,24,26,27;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "PID (R:((1->num)->A)ring)") ASSUME_TAC),5,4,12,11,10,14,16,18,20,22,23;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "a:((1->num)->A)->bool =\n    ring_coset R J (poly_var (f:A ring) one)")),5,4,12,11,10,14,16,18,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "h:A->((1->num)->A)->bool =\n    ring_coset R J o poly_const (f:A ring)")),5,4,12,11,10,14,16,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "K = quotient_ring R (J:((1->num)->A)->bool)")),5,4,12,11,10,14,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "J = ideal_generated R {p:(1->num)->A}")),5,4,12,11,10,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "R = poly_ring (f:A ring) (:1)")),5,4,3,8,9;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(p:(1->num)->A) IN ring_carrier(poly_ring f (:1))")
  ASSUME_TAC),5,4,3,6,7;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* Generalized: irreducible p with deg(p) | n implies p | x^(q^n) - x *)
let IRREDUCIBLE_DIVIDES_XQ_MINUS_X_GEN = Miz3_inline.prove
 (`!f:A ring p n. field f /\ FINITE(ring_carrier f) /\
   ring_irreducible (poly_ring f (:1)) p /\ (poly_deg f p) divides n
   ==> ring_divides (poly_ring f (:1)) p (ring_sub (poly_ring f (:1))
            (ring_pow (poly_ring f (:1)) (poly_var f one)
                      (CARD(ring_carrier f) EXP n))
            (poly_var f one))`, ("@binding:Library/rabin_test.ml:366:4:IRREDUCIBLE_DIVIDES_XQ_MINUS_X_GEN:0", {miz|!(f :(A)ring) p n.
    field (f :(A)ring) /\
    FINITE (ring_carrier (f :(A)ring)) /\
    ring_irreducible (poly_ring (f :(A)ring) (:1)) p /\
    num_divides (poly_deg (f :(A)ring) p) n
    ==> ring_divides (poly_ring (f :(A)ring) (:1)) p
        (ring_sub (poly_ring (f :(A)ring) (:1))
         (ring_pow (poly_ring (f :(A)ring) (:1))
          (poly_var (f :(A)ring) one)
         (CARD (ring_carrier (f :(A)ring)) EXP n))
        (poly_var (f :(A)ring) one)) [1]
proof
  !p n (f :(A)ring).
      field (f :(A)ring) /\
      FINITE (ring_carrier (f :(A)ring)) /\
      ring_irreducible (poly_ring (f :(A)ring) (:1)) p /\
      num_divides (poly_deg (f :(A)ring) p) n
      ==> ring_divides (poly_ring (f :(A)ring) (:1)) p
          (ring_sub (poly_ring (f :(A)ring) (:1))
           (ring_pow (poly_ring (f :(A)ring) (:1))
            (poly_var (f :(A)ring) one)
           (CARD (ring_carrier (f :(A)ring)) EXP n))
          (poly_var (f :(A)ring) one)) [2]
  proof
    let p be (1->num)->A;
    let n be num;
    let f be (A)ring;
    num_divides (poly_deg f p) n
    ==> ring_irreducible (poly_ring f (:1)) p
    ==> FINITE (ring_carrier f)
    ==> field f
    ==> ring_divides (poly_ring f (:1)) p
    (ring_sub (poly_ring f (:1))
    (ring_pow (poly_ring f (:1)) (poly_var f one)
    (CARD (ring_carrier f) EXP n))
    (poly_var f one)) [3]
    proof
      assume num_divides (poly_deg f p) n [4];
      assume ring_irreducible (poly_ring f (:1)) p [5];
      assume FINITE (ring_carrier f) [6];
      assume field f [7];
      p IN ring_carrier (poly_ring f (:1)) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ring_irreducible]),7,6,5,4;
      p IN ring_carrier (poly_ring f (:1))
      ==> ring_divides (poly_ring f (:1)) p
          (ring_sub (poly_ring f (:1))
           (ring_pow (poly_ring f (:1)) (poly_var f one)
           (CARD (ring_carrier f) EXP n))
          (poly_var f one)) [9]
      proof
        assume p IN ring_carrier (poly_ring f (:1)) [10];
        !R.
            poly_ring f (:1) = R
            ==> p IN ring_carrier R
            ==> num_divides (poly_deg f p) n
            ==> ring_irreducible R p
            ==> ring_divides R p
                (ring_sub R
                 (ring_pow R (poly_var f one)
                 (CARD (ring_carrier f) EXP n))
                (poly_var f one)) [11]
        proof
          let R be ((1->num)->A)ring;
          assume poly_ring f (:1) = R [12];
          assume p IN ring_carrier R [13];
          assume num_divides (poly_deg f p) n [14];
          assume ring_irreducible R p [15];
          !J.
              ideal_generated R {p} = J
              ==> ring_divides R p
                  (ring_sub R
                   (ring_pow R (poly_var f one)
                   (CARD (ring_carrier f) EXP n))
                  (poly_var f one)) [16]
          proof
            let J be ((1->num)->A)->bool;
            assume ideal_generated R {p} = J [17];
            !K.
                quotient_ring R J = K
                ==> ring_divides R p
                    (ring_sub R
                     (ring_pow R (poly_var f one)
                     (CARD (ring_carrier f) EXP n))
                    (poly_var f one)) [18]
            proof
              let K be (((1->num)->A)->bool)ring;
              assume quotient_ring R J = K [19];
              PID (poly_ring f (:1)) [20]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PID_POLY_RING]),7,6,15,14,13,12,17,19;
              PID R [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "R"),7,6,15,14,13,12,17,19,20;
              PID R
              ==> ring_divides R p
                  (ring_sub R
                   (ring_pow R (poly_var f one)
                   (CARD (ring_carrier f) EXP n))
                  (poly_var f one)) [22]
              proof
                assume PID R [23];
                maximal_ideal R (ideal_generated R {p}) /\
                ring_ideal R (ideal_generated R {p}) [24]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL; MAXIMAL_IMP_RING_IDEAL]),7,6,15,14,13,12,17,19,23;
                maximal_ideal R J /\ ring_ideal R J [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "J"),7,6,15,14,13,12,17,19,23,24;
                ring_ideal R J
                ==> maximal_ideal R J
                ==> ring_divides R p
                    (ring_sub R
                     (ring_pow R (poly_var f one)
                     (CARD (ring_carrier f) EXP n))
                    (poly_var f one)) [26]
                proof
                  assume ring_ideal R J [27];
                  assume maximal_ideal R J [28];
                  (field f /\
                   FINITE (ring_carrier f) /\
                   ring_irreducible (poly_ring f (:1)) p
                   ==> field
                       (quotient_ring (poly_ring f (:1))
                       (ideal_generated (poly_ring f (:1)) {p})) /\
                       FINITE
                       (ring_carrier
                       (quotient_ring (poly_ring f (:1))
                       (ideal_generated (poly_ring f (:1)) {p}))) /\
                       CARD
                       (ring_carrier
                       (quotient_ring (poly_ring f (:1))
                       (ideal_generated (poly_ring f (:1)) {p}))) =
                       CARD (ring_carrier f) EXP poly_deg f p)
                  ==> field K /\
                      FINITE (ring_carrier K) /\
                      CARD (ring_carrier K) =
                      CARD (ring_carrier f) EXP poly_deg f p [29]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,15,14,13,12,17,19,23,28,27;
                  field K /\
                  FINITE (ring_carrier K) /\
                  CARD (ring_carrier K) =
                  CARD (ring_carrier f) EXP poly_deg f p [30] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "f:A ring"; parse_term "p:(1->num)->A"]
     QUOTIENT_POLY_RING_FINITE_CARD)),7,6,15,14,13,12,17,19,23,28,27,29;
                  CARD (ring_carrier K) =
                  CARD (ring_carrier f) EXP poly_deg f p
                  ==> FINITE (ring_carrier K)
                  ==> field K
                  ==> ring_divides R p
                      (ring_sub R
                       (ring_pow R (poly_var f one)
                       (CARD (ring_carrier f) EXP n))
                      (poly_var f one)) [31]
                  proof
                    assume CARD (ring_carrier K) =
                           CARD (ring_carrier f) EXP poly_deg f p [32];
                    assume FINITE (ring_carrier K) [33];
                    assume field K [34];
                    ring_homomorphism (R,quotient_ring R J)
                    (ring_coset R J) [35]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RING_HOMOMORPHISM_RING_COSET]),7,6,15,14,13,12,17,19,23,28,27,34,33,32;
                    ring_homomorphism (R,K) (ring_coset R J) [36]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "K"),7,6,15,14,13,12,17,19,23,28,27,34,33,32,35;
                    ring_homomorphism (R,K) (ring_coset R J)
                    ==> ring_divides R p
                        (ring_sub R
                         (ring_pow R (poly_var f one)
                         (CARD (ring_carrier f) EXP n))
                        (poly_var f one)) [37]
                    proof
                      assume ring_homomorphism (R,K) (ring_coset R J) [38];
                      poly_var f one IN ring_carrier (poly_ring f (:1)) [39]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [POLY_VAR_UNIV]),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38;
                      poly_var f one IN ring_carrier R [40]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "R"),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,39;
                      poly_var f one IN ring_carrier R
                      ==> ring_divides R p
                          (ring_sub R
                           (ring_pow R (poly_var f one)
                           (CARD (ring_carrier f) EXP n))
                          (poly_var f one)) [41]
                      proof
                        assume poly_var f one IN ring_carrier R [42];
                        ring_coset R J (poly_var f one) IN
                        ring_carrier K [43]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ring_homomorphism; IN_IMAGE; SUBSET]),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42;
                        ring_coset R J (poly_var f one) IN
                        ring_carrier K
                        ==> ring_divides R p
                            (ring_sub R
                             (ring_pow R (poly_var f one)
                             (CARD (ring_carrier f) EXP n))
                            (poly_var f one)) [44]
                        proof
                          assume ring_coset R J (poly_var f one) IN
                                 ring_carrier K [45];
                          CARD (ring_carrier f) EXP poly_deg f p =
                          CARD (ring_carrier K) [46]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45;
                          (ring_coset R J (poly_var f one) IN
                           ring_carrier K
                           ==> ring_pow K
                               (ring_coset R J (poly_var f one))
                               (CARD (ring_carrier f) EXP poly_deg f p) =
                               ring_coset R J (poly_var f one))
                          ==> ring_pow K
                              (ring_coset R J (poly_var f one))
                              (CARD (ring_carrier f) EXP poly_deg f p) =
                              ring_coset R J (poly_var f one) [47]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45;
                          (!x.
                               x IN ring_carrier K
                               ==> ring_pow K x
                                   (CARD (ring_carrier f) EXP
                                    poly_deg f p) =
                                   x)
                          ==> ring_pow K
                              (ring_coset R J (poly_var f one))
                              (CARD (ring_carrier f) EXP poly_deg f p) =
                              ring_coset R J (poly_var f one) [48]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "ring_coset R (J:((1->num)->A)->bool) (poly_var (f:A ring) one)")))),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,47;
                          (field K /\ FINITE (ring_carrier K)
                           ==> (!x.
                                    x IN ring_carrier K
                                    ==> ring_pow K x
                                        (CARD (ring_carrier K)) =
                                        x))
                          ==> ring_pow K
                              (ring_coset R J (poly_var f one))
                              (CARD (ring_carrier K)) =
                              ring_coset R J (poly_var f one) [49]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,48;
                          ring_pow K (ring_coset R J (poly_var f one))
                          (CARD (ring_carrier K)) =
                          ring_coset R J (poly_var f one) [50]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPEC (parse_term "K:(((1->num)->A)->bool) ring") FINITE_FIELD_ELEMENT_POW)),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,49;
                          ring_pow K (ring_coset R J (poly_var f one))
                          (CARD (ring_carrier f) EXP poly_deg f p) =
                          ring_coset R J (poly_var f one) [51] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "CARD(ring_carrier(f:A ring)) EXP (poly_deg f (p:(1->num)->A)) =\n      CARD(ring_carrier(K:(((1->num)->A)->bool) ring))")
  SUBST1_TAC),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,46,50;
                          ring_pow K (ring_coset R J (poly_var f one))
                          (CARD (ring_carrier f) EXP poly_deg f p) =
                          ring_coset R J (poly_var f one)
                          ==> ring_divides R p
                              (ring_sub R
                               (ring_pow R (poly_var f one)
                               (CARD (ring_carrier f) EXP n))
                              (poly_var f one)) [52]
                          proof
                            assume ring_pow K
                                   (ring_coset R J (poly_var f one))
                                   (CARD (ring_carrier f) EXP
                                    poly_deg f p) =
                                   ring_coset R J (poly_var f one) [53];
                            ring_sub K
                            (ring_coset R J (poly_var f one))
                            (ring_coset R J (poly_var f one)) =
                            ring_0 K [54]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RING_SUB_REFL]),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53;
                            ring_coset R J
                            (ring_pow R (poly_var f one)
                            (CARD (ring_carrier f) EXP poly_deg f p)) =
                            ring_coset R J (poly_var f one)
                            ==> ring_sub K
                                (ring_coset R J
                                (ring_pow R (poly_var f one)
                                (CARD (ring_carrier f) EXP
                                 poly_deg f p)))
                                (ring_coset R J (poly_var f one)) =
                                ring_0 K [55]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,54;
                            (poly_var f one IN ring_carrier R
                             ==> ring_coset R J
                                 (ring_pow R (poly_var f one)
                                 (CARD (ring_carrier f) EXP
                                  poly_deg f p)) =
                                 ring_pow K
                                 (ring_coset R J (poly_var f one))
                                 (CARD (ring_carrier f) EXP
                                  poly_deg f p))
                            ==> ring_sub K
                                (ring_coset R J
                                (ring_pow R (poly_var f one)
                                (CARD (ring_carrier f) EXP
                                 poly_deg f p)))
                                (ring_coset R J (poly_var f one)) =
                                ring_0 K [56]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,55;
                            (!x n.
                                 x IN ring_carrier R
                                 ==> ring_coset R J (ring_pow R x n) =
                                     ring_pow K (ring_coset R J x) n)
                            ==> ring_sub K
                                (ring_coset R J
                                (ring_pow R (poly_var f one)
                                (CARD (ring_carrier f) EXP
                                 poly_deg f p)))
                                (ring_coset R J (poly_var f one)) =
                                ring_0 K [57] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     MP_TAC
       (SPECL
          [parse_term "poly_var (f:A ring) one";
          parse_term
            "CARD(ring_carrier(f:A ring)) EXP\n        (poly_deg f (p:(1->num)->A))"]
          th))),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,56;
                            ring_sub K
                            (ring_coset R J
                            (ring_pow R (poly_var f one)
                            (CARD (ring_carrier f) EXP poly_deg f p)))
                            (ring_coset R J (poly_var f one)) =
                            ring_0 K [58]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun hom -> MP_TAC (MATCH_MP RING_HOMOMORPHISM_POW hom))),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,57;
                            ring_coset R J
                            (ring_sub R
                             (ring_pow R (poly_var f one)
                             (CARD (ring_carrier f) EXP poly_deg f p))
                            (poly_var f one)) =
                            ring_sub K
                            (ring_coset R J
                            (ring_pow R (poly_var f one)
                            (CARD (ring_carrier f) EXP poly_deg f p)))
                            (ring_coset R J (poly_var f one))
                            ==> ring_sub K
                                (ring_coset R J
                                (ring_pow R (poly_var f one)
                                (CARD (ring_carrier f) EXP
                                 poly_deg f p)))
                                (ring_coset R J (poly_var f one)) =
                                ring_0 K [59]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,58;
                            (ring_pow R (poly_var f one)
                             (CARD (ring_carrier f) EXP poly_deg f p) IN
                             ring_carrier R /\
                             poly_var f one IN ring_carrier R
                             ==> ring_coset R J
                                 (ring_sub R
                                  (ring_pow R (poly_var f one)
                                  (CARD (ring_carrier f) EXP
                                   poly_deg f p))
                                 (poly_var f one)) =
                                 ring_sub K
                                 (ring_coset R J
                                 (ring_pow R (poly_var f one)
                                 (CARD (ring_carrier f) EXP
                                  poly_deg f p)))
                                 (ring_coset R J (poly_var f one)))
                            ==> ring_coset R J
                                (ring_sub R
                                 (ring_pow R (poly_var f one)
                                 (CARD (ring_carrier f) EXP
                                  poly_deg f p))
                                (poly_var f one)) =
                                ring_0 K [60]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RING_POW]),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,59;
                            (!x y.
                                 x IN ring_carrier R /\
                                 y IN ring_carrier R
                                 ==> ring_coset R J (ring_sub R x y) =
                                     ring_sub K (ring_coset R J x)
                                     (ring_coset R J y))
                            ==> ring_coset R J
                                (ring_sub R
                                 (ring_pow R (poly_var f one)
                                 (CARD (ring_carrier f) EXP
                                  poly_deg f p))
                                (poly_var f one)) =
                                ring_0 K [61]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     MP_TAC
       (SPECL
          [parse_term
             "ring_pow R (poly_var f one)\n        (CARD(ring_carrier(f:A ring)) EXP\n         (poly_deg f (p:(1->num)->A)))";
          parse_term "poly_var (f:A ring) one"] th))),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,60;
                            ring_coset R J
                            (ring_sub R
                             (ring_pow R (poly_var f one)
                             (CARD (ring_carrier f) EXP poly_deg f p))
                            (poly_var f one)) =
                            ring_0 K [62]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun hom -> MP_TAC (MATCH_MP RING_HOMOMORPHISM_SUB hom))),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,61;
                            ring_coset R J
                            (ring_sub R
                             (ring_pow R (poly_var f one)
                             (CARD (ring_carrier f) EXP poly_deg f p))
                            (poly_var f one)) =
                            ring_0 K
                            ==> ring_divides R p
                                (ring_sub R
                                 (ring_pow R (poly_var f one)
                                 (CARD (ring_carrier f) EXP n))
                                (poly_var f one)) [63]
                            proof
                              assume ring_coset R J
                                     (ring_sub R
                                      (ring_pow R (poly_var f one)
                                      (CARD (ring_carrier f) EXP
                                       poly_deg f p))
                                     (poly_var f one)) =
                                     ring_0 K [64];
                              ring_kernel (R,quotient_ring R J)
                              (ring_coset R J) =
                              J [65]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RING_KERNEL_RING_COSET]),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64;
                              ring_kernel (R,K) (ring_coset R J) = J [66]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "K"),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,65;
                              ring_sub R
                              (ring_pow R (poly_var f one)
                              (CARD (ring_carrier f) EXP poly_deg f p))
                              (poly_var f one) IN
                              ring_carrier R [67]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RING_SUB; RING_POW]),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64;
                              ring_sub R
                              (ring_pow R (poly_var f one)
                              (CARD (ring_carrier f) EXP poly_deg f p))
                              (poly_var f one) IN
                              ring_carrier R /\
                              ring_coset R J
                              (ring_sub R
                               (ring_pow R (poly_var f one)
                               (CARD (ring_carrier f) EXP poly_deg f p))
                              (poly_var f one)) =
                              ring_0 K [68]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,67,64;
                              ring_sub R
                              (ring_pow R (poly_var f one)
                              (CARD (ring_carrier f) EXP poly_deg f p))
                              (poly_var f one) IN
                              ring_kernel (R,K) (ring_coset R J) [69]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ring_kernel; IN_ELIM_THM]),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,68;
                              ring_sub R
                              (ring_pow R (poly_var f one)
                              (CARD (ring_carrier f) EXP poly_deg f p))
                              (poly_var f one) IN
                              J [70]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "ring_kernel(R,K) (ring_coset R (J:((1->num)->A)->bool)) = J")
  ((o) SUBST1_TAC SYM)),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,66,69;
                              ring_sub R
                              (ring_pow R (poly_var f one)
                              (CARD (ring_carrier f) EXP poly_deg f p))
                              (poly_var f one) IN
                              J
                              ==> ring_divides R p
                                  (ring_sub R
                                   (ring_pow R (poly_var f one)
                                   (CARD (ring_carrier f) EXP n))
                                  (poly_var f one)) [71]
                              proof
                                assume ring_sub R
                                       (ring_pow R (poly_var f one)
                                       (CARD (ring_carrier f) EXP
                                        poly_deg f p))
                                       (poly_var f one) IN
                                       J [72];
                                ring_sub R
                                (ring_pow R (poly_var f one)
                                (CARD (ring_carrier f) EXP
                                 poly_deg f p))
                                (poly_var f one) IN
                                ideal_generated R {p} [73]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72;
                                (ring_sub R
                                 (ring_pow R (poly_var f one)
                                 (CARD (ring_carrier f) EXP
                                  poly_deg f p))
                                 (poly_var f one) IN
                                 ideal_generated R {p}) =
                                ring_divides R p
                                (ring_sub R
                                 (ring_pow R (poly_var f one)
                                 (CARD (ring_carrier f) EXP
                                  poly_deg f p))
                                (poly_var f one))
                                ==> ring_divides R p
                                    (ring_sub R
                                     (ring_pow R (poly_var f one)
                                     (CARD (ring_carrier f) EXP
                                      poly_deg f p))
                                    (poly_var f one)) [74]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [GSYM th])),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,73;
                                (p IN ring_carrier R
                                 ==> (ring_sub R
                                      (ring_pow R (poly_var f one)
                                      (CARD (ring_carrier f) EXP
                                       poly_deg f p))
                                      (poly_var f one) IN
                                      ideal_generated R {p}) =
                                     ring_divides R p
                                     (ring_sub R
                                      (ring_pow R (poly_var f one)
                                      (CARD (ring_carrier f) EXP
                                       poly_deg f p))
                                     (poly_var f one)))
                                ==> ring_divides R p
                                    (ring_sub R
                                     (ring_pow R (poly_var f one)
                                     (CARD (ring_carrier f) EXP
                                      poly_deg f p))
                                    (poly_var f one)) [75]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,13,74;
                                ring_divides R p
                                (ring_sub R
                                 (ring_pow R (poly_var f one)
                                 (CARD (ring_carrier f) EXP
                                  poly_deg f p))
                                (poly_var f one)) [76]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "R:((1->num)->A)ring";
     parse_term "p:(1->num)->A";
     parse_term
       "ring_sub R (ring_pow R (poly_var f one) (CARD(ring_carrier(f:A ring)) EXP\n           (poly_deg f (p:(1->num)->A))))\n       (poly_var (f:A ring) one)"]
     IN_IDEAL_GENERATED_SING_EQ)),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,75;
                                ring_divides R p
                                (ring_sub R
                                 (ring_pow R (poly_var f one)
                                 (CARD (ring_carrier f) EXP
                                  poly_deg f p))
                                (poly_var f one))
                                ==> ring_divides R p
                                    (ring_sub R
                                     (ring_pow R (poly_var f one)
                                     (CARD (ring_carrier f) EXP n))
                                    (poly_var f one)) [77]
                                proof
                                  assume ring_divides R p
                                         (ring_sub R
                                          (ring_pow R (poly_var f one)
                                          (CARD (ring_carrier f) EXP
                                           poly_deg f p))
                                         (poly_var f one)) [78];
                                  !k.
                                      n = poly_deg f p * k
                                      ==> ring_divides R p
                                          (ring_sub R
                                           (ring_pow R (poly_var f one)
                                           (CARD (ring_carrier f) EXP
                                            n))
                                          (poly_var f one)) [79]
                                  proof
                                    let k be num;
                                    assume n = poly_deg f p * k [80];
                                    k = 0
                                    ==> ring_divides R p
                                        (ring_sub R
                                         (ring_pow R (poly_var f one)
                                         (CARD (ring_carrier f) EXP n))
                                        (poly_var f one)) [81]
                                    proof
                                      assume k = 0 [82];
                                      n = 0 [83]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES]),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,82;
                                      k = 0
                                      ==> 0 = poly_deg f p * k
                                      ==> ring_divides R p
                                          (ring_sub R
                                           (ring_pow R (poly_var f one)
                                           (CARD (ring_carrier f) EXP
                                            0))
                                          (poly_var f one)) [84]
                                      proof
                                        assume k = 0 [85];
                                        assume 0 = poly_deg f p * k [86];
                                        ring_sub R (poly_var f one)
                                        (poly_var f one) =
                                        ring_0 R [87]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RING_SUB_REFL]),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,86,85;
                                        ring_sub R
                                        (ring_pow R (poly_var f one) 1)
                                        (poly_var f one) =
                                        ring_0 R [88]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RING_POW_1]),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,86,85,87;
                                        ring_divides R p (ring_0 R) [89]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RING_DIVIDES_0]),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,86,85,13;
                                        ring_divides R p
                                        (ring_sub R
                                         (ring_pow R (poly_var f one)
                                         1)
                                        (poly_var f one)) [90]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_sub R (ring_pow R (poly_var (f:A ring) one) 1)\n        (poly_var f one) = ring_0 R")
  SUBST1_TAC),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,86,85,88,89;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP]),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,86,85,90;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "n = 0") SUBST_ALL_TAC),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,82,83,84;
                                    ~(k = 0)
                                    ==> ring_divides R p
                                        (ring_sub R
                                         (ring_pow R (poly_var f one)
                                         (CARD (ring_carrier f) EXP n))
                                        (poly_var f one)) [91]
                                    proof
                                      assume ~(k = 0) [92];
                                      CARD (ring_carrier f) EXP n =
                                      CARD (ring_carrier f) EXP
                                      (poly_deg f p * k) [93]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,80;
                                      CARD (ring_carrier f) EXP n =
                                      CARD (ring_carrier f) EXP
                                      poly_deg f p EXP
                                      k [94]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_EXP]),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,93;
                                      integral_domain R [95]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POLY_RING]),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92;
                                      (field f
                                       ==> ~(ring_1 f = ring_0 f))
                                      ==> ~(ring_1 f = ring_0 f) [96]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [TRIVIAL_RING_10]),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92;
                                      ~(ring_1 f = ring_0 f) [97]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "f:A ring") FIELD_NONTRIVIAL)),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,96;
                                      ~(ring_1 f = ring_0 f)
                                      ==> 2 <= CARD (ring_carrier f) [98]
                                      proof
                                        assume ~(ring_1 f = ring_0 f) [99];
                                        SUC (SUC 0) <=
                                        CARD (ring_carrier f)
                                        ==> 2 <= CARD (ring_carrier f) [100]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,99;
                                        (if ring_0 f = ring_1 f
                                         then SUC 0
                                         else SUC (SUC 0)) <=
                                        CARD (ring_carrier f)
                                        ==> 2 <= CARD (ring_carrier f) [101]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,99,100;
                                        CARD {ring_0 f, ring_1 f} <=
                                        CARD (ring_carrier f)
                                        ==> 2 <= CARD (ring_carrier f) [102]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY]),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,99,101;
                                        ({ring_0 f, ring_1 f} SUBSET
                                         ring_carrier f /\
                                         FINITE (ring_carrier f)
                                         ==> CARD {ring_0 f, ring_1 f} <=
                                             CARD (ring_carrier f))
                                        ==> 2 <= CARD (ring_carrier f) [103]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1]),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,99,102;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "{ring_0 f, ring_1 (f:A ring)}";
     parse_term "ring_carrier(f:A ring)"] CARD_SUBSET)),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,99,103;
                                      2 <= CARD (ring_carrier f) [104]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(ring_1 (f:A ring) = ring_0 f)") ASSUME_TAC),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,97,98;
                                      2 <= CARD (ring_carrier f)
                                      ==> 1 <=
                                          CARD (ring_carrier f) EXP
                                          poly_deg f p [105]
                                      proof
                                        assume 2 <=
                                               CARD (ring_carrier f) [106];
                                        ~(CARD (ring_carrier f) = 0 /\
                                          ~(poly_deg f p = 0)) [107]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,106;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)"); EXP_EQ_0]),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,106,107;
                                      1 <=
                                      CARD (ring_carrier f) EXP
                                      poly_deg f p [108]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "2 <= CARD(ring_carrier(f:A ring))") ASSUME_TAC),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,104,105;
                                      integral_domain R /\
                                      1 <=
                                      CARD (ring_carrier f) EXP
                                      poly_deg f p [109]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,95,108;
                                      (integral_domain R /\
                                       1 <=
                                       CARD (ring_carrier f) EXP
                                       poly_deg f p
                                       ==> ring_divides R p
                                           (ring_sub R
                                            (ring_pow R
                                             (poly_var f one)
                                            (CARD (ring_carrier f) EXP
                                             poly_deg f p EXP
                                             k))
                                           (poly_var f one)))
                                      ==> ring_divides R p
                                          (ring_sub R
                                           (ring_pow R (poly_var f one)
                                           (CARD (ring_carrier f) EXP
                                            poly_deg f p EXP
                                            k))
                                          (poly_var f one)) [110]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,109;
                                      (integral_domain R /\
                                       p IN ring_carrier R /\
                                       poly_var f one IN ring_carrier R /\
                                       ring_divides R p
                                       (ring_sub R
                                        (ring_pow R (poly_var f one)
                                        (CARD (ring_carrier f) EXP
                                         poly_deg f p))
                                       (poly_var f one)) /\
                                       ~(k = 0) /\
                                       1 <=
                                       CARD (ring_carrier f) EXP
                                       poly_deg f p
                                       ==> ring_divides R p
                                           (ring_sub R
                                            (ring_pow R
                                             (poly_var f one)
                                            (CARD (ring_carrier f) EXP
                                             poly_deg f p EXP
                                             k))
                                           (poly_var f one)))
                                      ==> ring_divides R p
                                          (ring_sub R
                                           (ring_pow R (poly_var f one)
                                           (CARD (ring_carrier f) EXP
                                            poly_deg f p EXP
                                            k))
                                          (poly_var f one)) [111]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,110;
                                      ring_divides R p
                                      (ring_sub R
                                       (ring_pow R (poly_var f one)
                                       (CARD (ring_carrier f) EXP
                                        poly_deg f p EXP
                                        k))
                                      (poly_var f one)) [112]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "R:((1->num)->A)ring";
     parse_term "p:(1->num)->A";
     parse_term "poly_var (f:A ring) one";
     parse_term "CARD(ring_carrier(f:A ring)) EXP poly_deg f (p:(1->num)->A)";
     parse_term "k:num"] RING_DIVIDES_POW_ITERATE)),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,111;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "CARD(ring_carrier(f:A ring)) EXP n =\n     (CARD(ring_carrier f) EXP (poly_deg f (p:(1->num)->A))) EXP k")
  SUBST1_TAC),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,92,94,112;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k = 0")),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,80,81,91;
                                  (?x. n = poly_deg f p * x)
                                  ==> ring_divides R p
                                      (ring_sub R
                                       (ring_pow R (poly_var f one)
                                       (CARD (ring_carrier f) EXP n))
                                      (poly_var f one)) [113]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "k:num"))),7,6,15,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,79;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [divides]))),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,78,113;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_divides R (p:(1->num)->A) (ring_sub R (ring_pow R (poly_var f one)\n             (CARD(ring_carrier(f:A ring)) EXP (poly_deg f (p:(1->num)->A))))\n          (poly_var f one))")
  ASSUME_TAC),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,72,76,77;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_sub R (ring_pow R (poly_var f one) (CARD(ring_carrier(f:A ring)) EXP\n           (poly_deg f (p:(1->num)->A))))\n       (poly_var (f:A ring) one) IN J")
  ASSUME_TAC),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,64,70,71;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_coset R (J:((1->num)->A)->bool) (ring_sub R\n          (ring_pow R (poly_var f one) (CARD(ring_carrier(f:A ring)) EXP\n              (poly_deg f (p:(1->num)->A)))) (poly_var f one)) =\n     ring_0 (K:(((1->num)->A)->bool) ring)")
  ASSUME_TAC),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,53,62,63;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_pow K\n       (ring_coset R (J:((1->num)->A)->bool) (poly_var (f:A ring) one))\n       (CARD(ring_carrier(f:A ring)) EXP (poly_deg f (p:(1->num)->A))) =\n     ring_coset R J (poly_var f one)")
  ASSUME_TAC),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,45,51,52;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_coset R (J:((1->num)->A)->bool)\n       (poly_var (f:A ring) one) IN ring_carrier K")
  ASSUME_TAC),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,42,43,44;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "poly_var f one IN ring_carrier(R:((1->num)->A)ring)")
  ASSUME_TAC),7,6,15,14,13,12,17,19,23,28,27,34,33,32,38,40,41;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_homomorphism(R,K)\n                  (ring_coset R (J:((1->num)->A)->bool))")
  ASSUME_TAC),7,6,15,14,13,12,17,19,23,28,27,34,33,32,36,37;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "field (K:(((1->num)->A)->bool) ring) /\\ FINITE(ring_carrier K) /\\\n     CARD(ring_carrier K) =\n     CARD(ring_carrier(f:A ring)) EXP (poly_deg f (p:(1->num)->A))")
  STRIP_ASSUME_TAC),7,6,15,14,13,12,17,19,23,28,27,30,31;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "maximal_ideal R (J:((1->num)->A)->bool) /\\\n                ring_ideal R (J:((1->num)->A)->bool)")
  STRIP_ASSUME_TAC),7,6,15,14,13,12,17,19,23,25,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "PID (R:((1->num)->A)ring)") ASSUME_TAC),7,6,15,14,13,12,17,19,21,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "K = quotient_ring R (J:((1->num)->A)->bool)")),7,6,15,14,13,12,17,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "J = ideal_generated R {p:(1->num)->A}")),7,6,15,14,13,12,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "R = poly_ring (f:A ring) (:1)")),7,6,5,4,10,11;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(p:(1->num)->A) IN ring_carrier(poly_ring f (:1))")
  ASSUME_TAC),7,6,5,4,8,9;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* Special case: p | x^(q^(deg p)) - x *)
let IRREDUCIBLE_DIVIDES_XQ_MINUS_X = Miz3_inline.prove
 (`!f:A ring p. field f /\ FINITE(ring_carrier f) /\
   ring_irreducible (poly_ring f (:1)) p
   ==> ring_divides (poly_ring f (:1)) p (ring_sub (poly_ring f (:1))
            (ring_pow (poly_ring f (:1)) (poly_var f one)
                      (CARD(ring_carrier f) EXP (poly_deg f p)))
            (poly_var f one))`, ("@binding:Library/rabin_test.ml:483:4:IRREDUCIBLE_DIVIDES_XQ_MINUS_X:0", {miz|!(f:(A)ring) p. (field f /\
FINITE (ring_carrier f) /\
ring_irreducible (poly_ring f (:1)) p
==> ring_divides (poly_ring f (:1)) p
    (ring_sub (poly_ring f (:1))
     (ring_pow (poly_ring f (:1)) (poly_var f one)
     (CARD (ring_carrier f) EXP poly_deg f p))
    (poly_var f one)))
proof
  let f be (A)ring;
  let p be (1->num)->A;
  assume field f /\
  FINITE (ring_carrier f) /\
  ring_irreducible (poly_ring f (:1)) p [hyp];
  (poly_deg f p divides poly_deg f p
   ==> ring_divides (poly_ring f (:1)) p
       (ring_sub (poly_ring f (:1))
        (ring_pow (poly_ring f (:1)) (poly_var f one)
        (CARD (ring_carrier f) EXP poly_deg f p))
       (poly_var f one)))
  ==> ring_divides (poly_ring f (:1)) p
      (ring_sub (poly_ring f (:1))
       (ring_pow (poly_ring f (:1)) (poly_var f one)
       (CARD (ring_carrier f) EXP poly_deg f p))
      (poly_var f one)) [sufficient2] by (DISCH_THEN MATCH_MP_TAC THEN MESON_TAC [divides; MULT_CLAUSES]), hyp;
  (field f /\
   FINITE (ring_carrier f) /\
   ring_irreducible (poly_ring f (:1)) p /\
   poly_deg f p divides poly_deg f p
   ==> ring_divides (poly_ring f (:1)) p
       (ring_sub (poly_ring f (:1))
        (ring_pow (poly_ring f (:1)) (poly_var f one)
        (CARD (ring_carrier f) EXP poly_deg f p))
       (poly_var f one)))
  ==> ring_divides (poly_ring f (:1)) p
      (ring_sub (poly_ring f (:1))
       (ring_pow (poly_ring f (:1)) (poly_var f one)
       (CARD (ring_carrier f) EXP poly_deg f p))
      (poly_var f one)) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (ISPECL
     [`f:A ring`;
     `p:(1->num)->A`;
     `poly_deg f (p:(1->num)->A)`]
     IRREDUCIBLE_DIVIDES_XQ_MINUS_X_GEN), hyp, sufficient;
|miz}));;

(* Helper: x^(q^r) = x for elements of GF(q), for any r *)
let FINITE_FIELD_POW_ITERATE = Miz3_inline.prove
 (`!f:A ring x r. field f /\ FINITE(ring_carrier f) /\ x IN ring_carrier f
     ==> ring_pow f x (CARD(ring_carrier f) EXP r) = x`,
  ("@binding:Library/rabin_test.ml:495:4:FINITE_FIELD_POW_ITERATE:0", {miz|!(f:(A)ring) x r. (field f /\ FINITE (ring_carrier f) /\ x IN ring_carrier f
==> ring_pow f x (CARD (ring_carrier f) EXP r) = x)
proof
  let f be (A)ring;
  let x be A;
  field f /\ FINITE (ring_carrier f) /\ x IN ring_carrier f
  ==> ring_pow f x (CARD (ring_carrier f) EXP 0) = x [base] by SIMP_TAC [EXP; RING_POW_1];
  now [step]
    let r be num;
    assume field f /\ FINITE (ring_carrier f) /\ x IN ring_carrier f
    ==> ring_pow f x (CARD (ring_carrier f) EXP r) = x [hyp];
    thus field f /\ FINITE (ring_carrier f) /\ x IN ring_carrier f
    ==> ring_pow f x (CARD (ring_carrier f) EXP SUC r) = x
    proof
      assume field f /\ FINITE (ring_carrier f) /\ x IN ring_carrier f [hyp2];
    qed by (REWRITE_TAC [EXP] THEN ASM_SIMP_TAC [RING_POW_MUL; FINITE_FIELD_ELEMENT_POW]), hyp, hyp2;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* Helper: iterated Frobenius x -> x^(p^k) is a ring endomorphism *)
let RING_ENDOMORPHISM_FROBENIUS_ITERATE = Miz3_inline.prove
 (`!r:A ring k. prime(ring_char r)
     ==> ring_endomorphism r (\x. ring_pow r x (ring_char r EXP k))`,
  ("@binding:Library/rabin_test.ml:504:4:RING_ENDOMORPHISM_FROBENIUS_ITERATE:0", {miz|!(r:(A)ring) k. (prime (ring_char r)
==> ring_endomorphism r (\x. ring_pow r x (ring_char r EXP k)))
proof
  let r be (A)ring;
  prime (ring_char r)
  ==> ring_endomorphism r (\x. ring_pow r x (ring_char r EXP 0)) [base]
  proof
    assume prime (ring_char r) [hyp];
    (ring_endomorphism r (\x. x) /\
     (forall x. x IN ring_carrier r ==> (\x. ring_pow r x 1) x = (\x. x) x)
     ==> ring_endomorphism r (\x. ring_pow r x 1))
    ==> ring_endomorphism r (\x. ring_pow r x 1) [sufficient2] by SIMP_TAC [ring_endomorphism; RING_HOMOMORPHISM_ID; RING_POW_1];
    ring_endomorphism r (\x. ring_pow r x 1) [sufficient] by MP_TAC
      (ISPECL
         [`r:A ring`;
         `\x:A. x`;
         `\x:A. ring_pow r x 1`] RING_ENDOMORPHISM_EQ), hyp, sufficient2;
  qed by REWRITE_TAC [EXP], sufficient;
  now [step]
    let k be num;
    assume prime (ring_char r)
    ==> ring_endomorphism r (\x. ring_pow r x (ring_char r EXP k)) [hyp2];
    thus prime (ring_char r)
    ==> ring_endomorphism r (\x. ring_pow r x (ring_char r EXP SUC k))
    proof
      assume prime (ring_char r) [hyp3];
      ring_endomorphism r
      ((\x. ring_pow r x (ring_char r)) o
       (\x. ring_pow r x (ring_char r EXP k))) [fact]
      proof
        exists r2.
            ring_homomorphism (r,r2) (\x. ring_pow r x (ring_char r EXP k)) /\
            ring_homomorphism (r2,r) (\x. ring_pow r x (ring_char r)) [sufficient8]
        proof
          take r;
          ring_endomorphism r (\x. ring_pow r x (ring_char r EXP k)) /\
          ring_endomorphism r (\x. ring_pow r x (ring_char r)) [sufficient9]
          proof
            thus ring_endomorphism r (\x. ring_pow r x (ring_char r EXP k)) by FIRST_X_ASSUM MATCH_MP_TAC, hyp2, hyp3, hyp3;
            thus ring_endomorphism r (\x. ring_pow r x (ring_char r)) by ASM_SIMP_TAC [RING_ENDOMORPHISM_FROBENIUS], hyp3;
          end;
        qed by REWRITE_TAC [GSYM ring_endomorphism], sufficient9;
        ring_homomorphism (r,r)
        ((\x. ring_pow r x (ring_char r)) o
         (\x. ring_pow r x (ring_char r EXP k))) [sufficient7] by MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE, sufficient8;
      qed by REWRITE_TAC [ring_endomorphism], sufficient7;
      forall x.
          x IN ring_carrier r
          ==> ring_pow r x (ring_char r EXP SUC k) =
              ((\x. ring_pow r x (ring_char r)) o
               (\x. ring_pow r x (ring_char r EXP k)))
              x [sufficient5]
      proof
        let x be A;
        assume x IN ring_carrier r [hyp4];
        ring_pow r x (ring_char r * ring_char r EXP k) =
        ring_pow r (ring_pow r x (ring_char r EXP k)) (ring_char r) [sufficient6] by (ONCE_REWRITE_TAC [MULT_SYM] THEN ASM_SIMP_TAC [RING_POW_POW]), hyp2, hyp3, fact, hyp4;
      qed by REWRITE_TAC [o_THM; EXP], sufficient6;
      ((forall x.
            x IN ring_carrier r
            ==> ring_pow r x (ring_char r EXP SUC k) =
                ((\x. ring_pow r x (ring_char r)) o
                 (\x. ring_pow r x (ring_char r EXP k)))
                x)
       ==> ring_endomorphism r (\x. ring_pow r x (ring_char r EXP SUC k)))
      ==> ring_endomorphism r (\x. ring_pow r x (ring_char r EXP SUC k)) [sufficient4] by DISCH_THEN MATCH_MP_TAC, hyp2, hyp3, fact, sufficient5;
      (ring_endomorphism r
       ((\x. ring_pow r x (ring_char r)) o
        (\x. ring_pow r x (ring_char r EXP k))) /\
       (forall x.
            x IN ring_carrier r
            ==> (\x. ring_pow r x (ring_char r EXP SUC k)) x =
                ((\x. ring_pow r x (ring_char r)) o
                 (\x. ring_pow r x (ring_char r EXP k)))
                x)
       ==> ring_endomorphism r (\x. ring_pow r x (ring_char r EXP SUC k)))
      ==> ring_endomorphism r (\x. ring_pow r x (ring_char r EXP SUC k)) [sufficient3] by ASM_REWRITE_TAC [], hyp2, hyp3, fact, sufficient4;
    qed by MP_TAC
      (ISPECL
         [`r:A ring`;
         `(\x:A. ring_pow r x (ring_char r)) o
          (\x. ring_pow r x (ring_char r EXP k))`;
         `\x:A. ring_pow r x (ring_char r EXP (SUC k))`]
         RING_ENDOMORPHISM_EQ), hyp2, hyp3, fact, sufficient3;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* Helper: in a field, if every element satisfies x^n = x, then |field| <= n *)
let FIELD_ROOTS_BOUND = Miz3_inline.prove
 (`!r:A ring n. field r /\ FINITE(ring_carrier r) /\ 2 <= n /\
     (!a. a IN ring_carrier r ==> ring_pow r a n = a)
     ==> CARD(ring_carrier r) <= n`, ("@binding:Library/rabin_test.ml:528:4:FIELD_ROOTS_BOUND:0", {miz|!(r:(A)ring) n. (field r /\
FINITE (ring_carrier r) /\
2 <= n /\
(forall a. a IN ring_carrier r ==> ring_pow r a n = a)
==> CARD (ring_carrier r) <= n)
proof
  let r be (A)ring;
  let n be num;
  assume field r /\
  FINITE (ring_carrier r) /\
  2 <= n /\
  (forall a. a IN ring_carrier r ==> ring_pow r a n = a) [hyp];
  ~(ring_1 r = ring_0 r) [fact] by ASM_MESON_TAC [FIELD_NONTRIVIAL; TRIVIAL_RING_10], hyp;
  set P = poly_ring r (:1) [definition];
  poly_ring r (:1) = P [fold] by SYM, definition;
  set g = ring_sub P (ring_pow P (poly_var r one) n) (poly_var r one) [definition2];
  ring_sub P (ring_pow P (poly_var r one) n) (poly_var r one) = g [fold2] by SYM, definition2;
  g IN ring_carrier P [fact2]
  proof
    ring_sub P (ring_pow P (poly_var r one) n) (poly_var r one) IN
    ring_carrier P [sufficient19] by (EXPAND_TAC "P" THEN SIMP_TAC [RING_SUB; RING_POW; POLY_VAR_UNIV]), hyp, fact, fold, fold2;
  qed by EXPAND_TAC "g", hyp, fact, fold, fold2, sufficient19;
  ~(g = ring_0 P) [fact3]
  proof
    now [sufficient15]
      assume g = ring_0 P [hyp4];
      thus false
      proof
        ring_pow P (poly_var r one) n = poly_var r one [first3]
        proof
          ring_sub P (ring_pow P (poly_var r one) n) (poly_var r one) = ring_0 P [first4] by ASM_MESON_TAC [], hyp, fact, fold, fold2, fact2, hyp4;
          ring_sub P (ring_pow P (poly_var r one) n) (poly_var r one) = ring_0 P
          ==> ring_pow P (poly_var r one) n = poly_var r one [second3] by (EXPAND_TAC "P" THEN SIMP_TAC [RING_SUB_EQ_0; RING_POW; POLY_VAR_UNIV]), hyp, fact, fold, fold2, fact2, hyp4;
        qed by SUBGOAL_THEN
          `ring_sub P (ring_pow P (poly_var r one:(1->num)->A) n)
                            (poly_var r one) = ring_0 P`
          MP_TAC, hyp, fact, fold, fold2, fact2, hyp4, first4, second3;
        ring_pow P (poly_var r one) n = poly_var r one ==> false [second4]
        proof
          ~((if ring_1 r = ring_0 r then 0 else n) =
            (if ring_1 r = ring_0 r then 0 else 1)) [sufficient18] by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), hyp, fact, fold, fold2, fact2, hyp4;
          poly_deg r (ring_pow (poly_ring r (:1)) (poly_var r one) n) =
          poly_deg r (poly_var r one)
          ==> false [sufficient17] by REWRITE_TAC [POLY_DEG_VAR_POW; POLY_DEG_VAR], sufficient18;
          poly_deg r (ring_pow P (poly_var r one) n) =
          poly_deg r (poly_var r one)
          ==> false [sufficient16] by EXPAND_TAC "P", hyp, fact, fold, fold2, fact2, hyp4, sufficient17;
        qed by DISCH_THEN
          ((o) MP_TAC (AP_TERM `poly_deg (r:A ring):((1->num)->A)->num`)), hyp, fact, fold, fold2, fact2, hyp4, sufficient16;
      qed by SUBGOAL_THEN
        `ring_pow P (poly_var r one:(1->num)->A) n =
                        poly_var r one`
        MP_TAC, hyp, fact, fold, fold2, fact2, hyp4, first3, second4;
    end;
  qed by DISCH_TAC, hyp, fact, fold, fold2, fact2, sufficient15;
  poly_deg r g <= n [fact4]
  proof
    ring_polynomial r (ring_pow (poly_ring r (:1)) (poly_var r one) n) /\
    ring_polynomial r (poly_var r one) [first2]
    proof
      ring_polynomial r (poly_var r one) [sufficient13] by REWRITE_TAC [RING_POLYNOMIAL_VAR; IN_UNIV];
      ring_polynomial r (poly_pow r (poly_var r one) n) [sufficient12] by MATCH_MP_TAC RING_POLYNOMIAL_POW, sufficient13;
    qed by REWRITE_TAC [POLY_RING_CLAUSES; RING_POLYNOMIAL_VAR; IN_UNIV], sufficient12;
    poly_deg r
    (poly_sub r (ring_pow (poly_ring r (:1)) (poly_var r one) n)
    (poly_var r one)) <=
    MAX (poly_deg r (ring_pow (poly_ring r (:1)) (poly_var r one) n))
    (poly_deg r (poly_var r one))
    ==> poly_deg r
        (ring_sub (poly_ring r (:1))
         (ring_pow (poly_ring r (:1)) (poly_var r one) n)
        (poly_var r one)) <=
        n [second2]
    proof
      poly_deg r
      (poly_sub r (poly_pow r (poly_var r one) n) (poly_var r one)) <=
      MAX (if ring_1 r = ring_0 r then 0 else n)
      (if ring_1 r = ring_0 r then 0 else 1)
      ==> poly_deg r
          (poly_sub r (poly_pow r (poly_var r one) n) (poly_var r one)) <=
          n [sufficient14] by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), hyp, fact, fold, fold2, fact2, fact3;
    qed by REWRITE_TAC [POLY_RING_CLAUSES; POLY_DEG_VAR_POW; POLY_DEG_VAR], sufficient14;
    (ring_polynomial r (ring_pow (poly_ring r (:1)) (poly_var r one) n) /\
     ring_polynomial r (poly_var r one)
     ==> poly_deg r
         (poly_sub r (ring_pow (poly_ring r (:1)) (poly_var r one) n)
         (poly_var r one)) <=
         MAX (poly_deg r (ring_pow (poly_ring r (:1)) (poly_var r one) n))
         (poly_deg r (poly_var r one)))
    ==> poly_deg r
        (ring_sub (poly_ring r (:1))
         (ring_pow (poly_ring r (:1)) (poly_var r one) n)
        (poly_var r one)) <=
        n [sufficient11] by ANTS_TAC, hyp, fact, fold, fold2, fact2, fact3, first2, second2;
    poly_deg r
    (ring_sub (poly_ring r (:1))
     (ring_pow (poly_ring r (:1)) (poly_var r one) n)
    (poly_var r one)) <=
    n [sufficient10] by MP_TAC
      (ISPECL
         [`r:A ring`;
         `ring_pow (poly_ring r (:1))
         (poly_var r one:(1->num)->A) n`;
         `poly_var (r:A ring) one`] POLY_DEG_SUB_LE), hyp, fact, fold, fold2, fact2, fact3, sufficient11;
    poly_deg r
    (ring_sub P (ring_pow P (poly_var r one) n) (poly_var r one)) <=
    n [sufficient9] by EXPAND_TAC "P", hyp, fact, fold, fold2, fact2, fact3, sufficient10;
  qed by EXPAND_TAC "g", hyp, fact, fold, fold2, fact2, fact3, sufficient9;
  ring_carrier r SUBSET
  {x | x IN ring_carrier r /\ poly_eval r g x = ring_0 r} [fact5]
  proof
    now [sufficient4]
      let a be A;
      thus a IN ring_carrier r
      ==> a IN ring_carrier r /\ poly_eval r g a = ring_0 r
      proof
        assume a IN ring_carrier r [hyp3];
        poly_eval r
        (poly_sub r (poly_pow r (poly_var r one) n) (poly_var r one))
        a =
        ring_0 r [sufficient8] by ASM_SIMP_TAC [POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; IN_UNIV; RING_POLYNOMIAL_POW; POLY_EVAL_POW; POLY_EVAL_VAR; RING_SUB_EQ_0; RING_POW], hyp, fact, fold, fold2, fact2, fact3, fact4, hyp3;
        poly_eval r
        (ring_sub (poly_ring r (:1))
         (ring_pow (poly_ring r (:1)) (poly_var r one) n)
        (poly_var r one))
        a =
        ring_0 r [sufficient7] by REWRITE_TAC [POLY_RING_CLAUSES], sufficient8;
        poly_eval r
        (ring_sub P (ring_pow P (poly_var r one) n) (poly_var r one))
        a =
        ring_0 r [sufficient6] by EXPAND_TAC "P", hyp, fact, fold, fold2, fact2, fact3, fact4, hyp3, sufficient7;
        poly_eval r g a = ring_0 r [sufficient5] by EXPAND_TAC "g", hyp, fact, fold, fold2, fact2, fact3, fact4, hyp3, sufficient6;
      qed by ASM_REWRITE_TAC [], hyp, fact, fold, fold2, fact2, fact3, fact4, hyp3, sufficient5;
    end;
    forall x.
        x IN ring_carrier r
        ==> x IN ring_carrier r /\ poly_eval r g x = ring_0 r [sufficient3] by X_GEN_TAC `a:A`, hyp, fact, fold, fold2, fact2, fact3, fact4, sufficient4;
  qed by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient3;
  integral_domain r /\
  g IN ring_carrier (poly_ring r (:1)) /\
  ~(g = ring_0 (poly_ring r (:1))) [first] by ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN], hyp, fact, fold, fold2, fact2, fact3, fact4, fact5;
  FINITE {x | x IN ring_carrier r /\ poly_eval r g x = ring_0 r} /\
  CARD {x | x IN ring_carrier r /\ poly_eval r g x = ring_0 r} <=
  poly_deg r g
  ==> CARD (ring_carrier r) <= n [second]
  proof
    assume FINITE {x | x IN ring_carrier r /\ poly_eval r g x = ring_0 r} /\
    CARD {x | x IN ring_carrier r /\ poly_eval r g x = ring_0 r} <=
    poly_deg r g [hyp2];
    (ring_carrier r SUBSET
     {x | x IN ring_carrier r /\ poly_eval r g x = ring_0 r} /\
     FINITE {x | x IN ring_carrier r /\ poly_eval r g x = ring_0 r}
     ==> CARD (ring_carrier r) <=
         CARD {x | x IN ring_carrier r /\ poly_eval r g x = ring_0 r})
    ==> CARD (ring_carrier r) <= n [sufficient2] by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), hyp, fact, fold, fold2, fact2, fact3, fact4, fact5, hyp2;
  qed by MP_TAC
    (ISPECL
       [`ring_carrier r:A->bool`;
       `{x:A | x IN ring_carrier r /\ poly_eval r g x = ring_0 r}`]
       CARD_SUBSET), hyp, fact, fold, fold2, fact2, fact3, fact4, fact5, hyp2, sufficient2;
  (integral_domain r /\
   g IN ring_carrier (poly_ring r (:1)) /\
   ~(g = ring_0 (poly_ring r (:1)))
   ==> FINITE {x | x IN ring_carrier r /\ poly_eval r g x = ring_0 r} /\
       CARD {x | x IN ring_carrier r /\ poly_eval r g x = ring_0 r} <=
       poly_deg r g)
  ==> CARD (ring_carrier r) <= n [sufficient] by ANTS_TAC, hyp, fact, fold, fold2, fact2, fact3, fact4, fact5, first, second;
qed by MP_TAC
  (ISPECL [`r:A ring`; `g:(1->num)->A`] POLY_ROOT_BOUND), hyp, fact, fold, fold2, fact2, fact3, fact4, fact5, sufficient;
|miz}));;

(* Helper: CARD(ring_carrier f) = ring_char(f)^e for some e >= 1 *)
let FINITE_FIELD_CARD_CHAR_POWER = Miz3_inline.prove
 (`!f:A ring. field f /\ FINITE(ring_carrier f)
   ==> ?e. ~(e = 0) /\ CARD(ring_carrier f) = ring_char f EXP e`,
  ("@binding:Library/rabin_test.ml:575:4:FINITE_FIELD_CARD_CHAR_POWER:0", {miz|!(f:(A)ring). (field f /\ FINITE (ring_carrier f)
==> (exists e. ~(e = 0) /\ CARD (ring_carrier f) = ring_char f EXP e))
proof
  let f be (A)ring;
  assume field f /\ FINITE (ring_carrier f) [hyp];
  prime (ring_char f) [fact]
  proof
    integral_domain f /\ FINITE (ring_carrier f) [sufficient9] by ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN], hyp;
  qed by MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR, sufficient9;
  now [sufficient3]
    let ee pp be num;
    assume prime pp [hyp2];
    assume ~(ee = 0) [hyp3];
    assume CARD (ring_carrier f) = pp EXP ee [hyp4];
    thus exists e. ~(e = 0) /\ CARD (ring_carrier f) = ring_char f EXP e
    proof
      take ee;
      ring_char f divides pp ==> pp = ring_char f [sufficient8] by ASM_SIMP_TAC [DIVIDES_PRIME_PRIME], hyp, fact, hyp2, hyp3, hyp4;
      ring_char f divides pp EXP ee ==> pp = ring_char f [sufficient7] by DISCH_THEN
        (fun th ->
           MP_TAC
             (MATCH_MP PRIME_DIVEXP
                (CONJ (ASSUME `prime(ring_char(f:A ring))`) th))), hyp, fact, hyp2, hyp3, hyp4, sufficient8;
      (FINITE (ring_carrier f) ==> ring_char f divides CARD (ring_carrier f))
      ==> pp = ring_char f [sufficient6] by ASM_REWRITE_TAC [], hyp, fact, hyp2, hyp3, hyp4, sufficient7;
      pp = ring_char f [sufficient5] by MP_TAC (ISPEC `f:A ring` RING_CHAR_DIVIDES_ORDER), hyp, fact, hyp2, hyp3, hyp4, sufficient6;
      pp EXP ee = ring_char f EXP ee [sufficient4] by SUBGOAL_THEN `(pp:num) = ring_char(f:A ring)`
        (fun th -> ASM_REWRITE_TAC [th]), hyp, fact, hyp2, hyp3, hyp4, sufficient5;
    qed by ASM_REWRITE_TAC [], hyp, fact, hyp2, hyp3, hyp4, sufficient4;
  end;
  (exists p n. prime p /\ ~(n = 0) /\ CARD (ring_carrier f) = p EXP n)
  ==> (exists e. ~(e = 0) /\ CARD (ring_carrier f) = ring_char f EXP e) [sufficient2] by DISCH_THEN
    (X_CHOOSE_THEN `pp:num`
       (X_CHOOSE_THEN `ee:num` STRIP_ASSUME_TAC)), hyp, fact, sufficient3;
  (integral_domain f /\ FINITE (ring_carrier f)
   ==> (exists p n.
            prime p /\ ~(n = 0) /\ CARD (ring_carrier f) = p EXP n))
  ==> (exists e. ~(e = 0) /\ CARD (ring_carrier f) = ring_char f EXP e) [sufficient] by ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN], hyp, fact, sufficient2;
qed by MP_TAC (ISPEC `f:A ring` FINITE_INTEGRAL_DOMAIN_SIZE), hyp, fact, sufficient;
|miz}));;

(* Degree bound: if p | x^(q^n) - x with n >= 1, then deg(p) <= n *)
let IRREDUCIBLE_DIVIDES_DEGREE_BOUND = Miz3_inline.prove
 (`!f:A ring p n. field f /\ FINITE(ring_carrier f) /\
   ring_irreducible (poly_ring f (:1)) p /\ ring_divides (poly_ring f (:1)) p
     (ring_sub (poly_ring f (:1)) (ring_pow (poly_ring f (:1)) (poly_var f one)
                  (CARD(ring_carrier f) EXP n)) (poly_var f one)) /\
   1 <= n ==> poly_deg f p <= n`, ("@binding:Library/rabin_test.ml:594:4:IRREDUCIBLE_DIVIDES_DEGREE_BOUND:0", {miz|!(f :(A)ring) p n.
    field (f :(A)ring) /\
    FINITE (ring_carrier (f :(A)ring)) /\
    ring_irreducible (poly_ring (f :(A)ring) (:1)) p /\
    ring_divides (poly_ring (f :(A)ring) (:1)) p
    (ring_sub (poly_ring (f :(A)ring) (:1))
     (ring_pow (poly_ring (f :(A)ring) (:1))
      (poly_var (f :(A)ring) one)
     (CARD (ring_carrier (f :(A)ring)) EXP n))
    (poly_var (f :(A)ring) one)) /\
    1 <= n
    ==> poly_deg (f :(A)ring) p <= n [1]
proof
  let f be (A)ring;
  let p be (1->num)->A;
  let n be num;
  1 <= n
  ==> ring_divides (poly_ring f (:1)) p
      (ring_sub (poly_ring f (:1))
       (ring_pow (poly_ring f (:1)) (poly_var f one)
       (CARD (ring_carrier f) EXP n))
      (poly_var f one))
  ==> ring_irreducible (poly_ring f (:1)) p
  ==> FINITE (ring_carrier f)
  ==> field f
  ==> poly_deg f p <= n [2]
  proof
    assume 1 <= n [3];
    assume ring_divides (poly_ring f (:1)) p
           (ring_sub (poly_ring f (:1))
            (ring_pow (poly_ring f (:1)) (poly_var f one)
            (CARD (ring_carrier f) EXP n))
           (poly_var f one)) [4];
    assume ring_irreducible (poly_ring f (:1)) p [5];
    assume FINITE (ring_carrier f) [6];
    assume field f [7];
    p IN ring_carrier (poly_ring f (:1)) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ring_irreducible]),7,6,5,4,3;
    p IN ring_carrier (poly_ring f (:1)) ==> poly_deg f p <= n [9]
    proof
      assume p IN ring_carrier (poly_ring f (:1)) [10];
      !R.
          poly_ring f (:1) = R
          ==> p IN ring_carrier R
          ==> 1 <= n
          ==> ring_divides R p
              (ring_sub R
               (ring_pow R (poly_var f one)
               (CARD (ring_carrier f) EXP n))
              (poly_var f one))
          ==> ring_irreducible R p
          ==> poly_deg f p <= n [11]
      proof
        let R be ((1->num)->A)ring;
        assume poly_ring f (:1) = R [12];
        assume p IN ring_carrier R [13];
        assume 1 <= n [14];
        assume ring_divides R p
               (ring_sub R
                (ring_pow R (poly_var f one)
                (CARD (ring_carrier f) EXP n))
               (poly_var f one)) [15];
        assume ring_irreducible R p [16];
        !q.
            CARD (ring_carrier f) = q
            ==> poly_ring f (:1) = R
            ==> p IN ring_carrier R
            ==> 1 <= n
            ==> ring_divides R p
                (ring_sub R (ring_pow R (poly_var f one) (q EXP n))
                (poly_var f one))
            ==> poly_deg f p <= n [17]
        proof
          let q be num;
          assume CARD (ring_carrier f) = q [18];
          assume poly_ring f (:1) = R [19];
          assume p IN ring_carrier R [20];
          assume 1 <= n [21];
          assume ring_divides R p
                 (ring_sub R (ring_pow R (poly_var f one) (q EXP n))
                 (poly_var f one)) [22];
          !d. poly_deg f p = d ==> d <= n [23]
          proof
            let d be num;
            assume poly_deg f p = d [24];
            !J. ideal_generated R {p} = J ==> d <= n [25]
            proof
              let J be ((1->num)->A)->bool;
              assume ideal_generated R {p} = J [26];
              !K. quotient_ring R J = K ==> d <= n [27]
              proof
                let K be (((1->num)->A)->bool)ring;
                assume quotient_ring R J = K [28];
                PID (poly_ring f (:1)) [29]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PID_POLY_RING]),7,6,16,22,21,20,19,18,24,26,28;
                PID R [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "R"),7,6,16,22,21,20,19,18,24,26,28,29;
                PID R ==> d <= n [31]
                proof
                  assume PID R [32];
                  maximal_ideal R (ideal_generated R {p}) /\
                  ring_ideal R (ideal_generated R {p}) [33]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL; MAXIMAL_IMP_RING_IDEAL]),7,6,16,22,21,20,19,18,24,26,28,32;
                  maximal_ideal R J /\ ring_ideal R J [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "J"),7,6,16,22,21,20,19,18,24,26,28,32,33;
                  ring_ideal R J ==> maximal_ideal R J ==> d <= n [35]
                  proof
                    assume ring_ideal R J [36];
                    assume maximal_ideal R J [37];
                    (field f /\
                     FINITE (ring_carrier f) /\
                     ring_irreducible (poly_ring f (:1)) p
                     ==> field
                         (quotient_ring (poly_ring f (:1))
                         (ideal_generated (poly_ring f (:1)) {p})) /\
                         FINITE
                         (ring_carrier
                         (quotient_ring (poly_ring f (:1))
                         (ideal_generated (poly_ring f (:1)) {p}))) /\
                         CARD
                         (ring_carrier
                         (quotient_ring (poly_ring f (:1))
                         (ideal_generated (poly_ring f (:1)) {p}))) =
                         CARD (ring_carrier f) EXP poly_deg f p)
                    ==> field K /\
                        FINITE (ring_carrier K) /\
                        CARD (ring_carrier K) =
                        CARD (ring_carrier f) EXP poly_deg f p [38]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,16,22,21,20,19,18,24,26,28,32,37,36;
                    field K /\
                    FINITE (ring_carrier K) /\
                    CARD (ring_carrier K) =
                    CARD (ring_carrier f) EXP poly_deg f p [39]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "f:A ring"; parse_term "p:(1->num)->A"]
     QUOTIENT_POLY_RING_FINITE_CARD)),7,6,16,22,21,20,19,18,24,26,28,32,37,36,38;
                    CARD (ring_carrier K) =
                    CARD (ring_carrier f) EXP poly_deg f p
                    ==> FINITE (ring_carrier K)
                    ==> field K
                    ==> d <= n [40]
                    proof
                      assume CARD (ring_carrier K) =
                             CARD (ring_carrier f) EXP poly_deg f p [41];
                      assume FINITE (ring_carrier K) [42];
                      assume field K [43];
                      CARD (ring_carrier K) = q EXP d [44]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41;
                      CARD (ring_carrier K) = q EXP d ==> d <= n [45]
                      proof
                        assume CARD (ring_carrier K) = q EXP d [46];
                        integral_domain f /\ FINITE (ring_carrier f) [47]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46;
                        prime (ring_char f) [48]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,47;
                        prime (ring_char f) ==> d <= n [49]
                        proof
                          assume prime (ring_char f) [50];
                          ring_homomorphism (R,quotient_ring R J)
                          (ring_coset R J) [51]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RING_HOMOMORPHISM_RING_COSET]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50;
                          ring_homomorphism (R,K) (ring_coset R J) [52]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "K"),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,51;
                          ring_homomorphism (R,K) (ring_coset R J)
                          ==> d <= n [53]
                          proof
                            assume ring_homomorphism (R,K)
                                   (ring_coset R J) [54];
                            ring_char f = ring_char (poly_ring f (:1))
                            ==> ring_char (poly_ring f (:1)) =
                                ring_char f [55]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54;
                            ring_monomorphism (f,poly_ring f (:1))
                            (poly_const f)
                            ==> ring_char (poly_ring f (:1)) =
                                ring_char f [56]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> MP_TAC (MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE th))),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,55;
                            ring_monomorphism (f,poly_ring f (:1))
                            (poly_const f)
                            ==> ring_char R = ring_char f [57]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "R"),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,56;
                            ring_char R = ring_char f [58]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "f:A ring"; parse_term "(:1)"]
     RING_MONOMORPHISM_POLY_CONST)),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,57;
                            ring_char R = ring_char f ==> d <= n [59]
                            proof
                              assume ring_char R = ring_char f [60];
                              num_divides (ring_char K) (ring_char f)
                              ==> ring_char K = ring_char f [61]
                              proof
                                assume num_divides (ring_char K)
                                       (ring_char f) [62];
                                (integral_domain K \/ field K) /\
                                prime (ring_char f) [63]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FIELD_IMP_INTEGRAL_DOMAIN]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,62;
                                num_divides (ring_char K) (ring_char f) =
                                ring_char K =
                                ring_char f
                                ==> ring_char K = ring_char f [64]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [GSYM th])),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,62,62;
                                ((integral_domain K \/ field K) /\
                                 prime (ring_char f)
                                 ==> num_divides (ring_char K)
                                     (ring_char f) =
                                     ring_char K =
                                     ring_char f)
                                ==> ring_char K = ring_char f [65]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,62,63,64;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "K:(((1->num)->A)->bool) ring";
     parse_term "ring_char(f:A ring)"] RING_CHAR_DIVIDES_PRIME)),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,62,65;
                              (ring_homomorphism (R,K) (ring_coset R J)
                               ==> num_divides (ring_char K)
                                   (ring_char R))
                              ==> ring_char K = ring_char f [66]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,61;
                              ring_char K = ring_char f [67]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "R:((1->num)->A)ring";
     parse_term "K:(((1->num)->A)->bool) ring";
     parse_term "ring_coset R (J:((1->num)->A)->bool)"]
     RING_CHAR_HOMOMORPHIC_IMAGE)),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,66;
                              ring_char K = ring_char f ==> d <= n [68]
                              proof
                                assume ring_char K = ring_char f [69];
                                (field f /\ FINITE (ring_carrier f)
                                 ==> (?e.
                                          ~(e = 0) /\
                                          CARD (ring_carrier f) =
                                          ring_char f EXP e))
                                ==> (?e.
                                         ~(e = 0) /\
                                         q = ring_char f EXP e) [70]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,69;
                                ?e. ~(e = 0) /\ q = ring_char f EXP e [71]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "f:A ring") FINITE_FIELD_CARD_CHAR_POWER)),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,69,70;
                                !e.
                                    q = ring_char f EXP e
                                    ==> ~(e = 0)
                                    ==> d <= n [72]
                                proof
                                  let e be num;
                                  assume q = ring_char f EXP e [73];
                                  assume ~(e = 0) [74];
                                  q EXP n = ring_char K EXP (e * n) [75]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [EXP_EXP]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,69,74,73;
                                  q EXP n = ring_char K EXP (e * n)
                                  ==> d <= n [76]
                                  proof
                                    assume q EXP n =
                                           ring_char K EXP (e * n) [77];
                                    !frob.
                                        (\y. ring_pow K y (q EXP n)) =
                                        frob
                                        ==> d <= n [78]
                                    proof
                                      let frob be (((1->num)->A)->bool)->((1->num)->A)->bool;
                                      assume (\y.
                                                  ring_pow K y
                                                  (q EXP n)) =
                                             frob [79];
                                      (\y. ring_pow K y (q EXP n)) =
                                      (\y.
                                           ring_pow K y
                                           (ring_char K EXP (e * n))) [80]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC
  [ASSUME
     (parse_term
        "q EXP n = ring_char(K:(((1->num)->A)->bool) ring) EXP (e * n)")]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,69,74,73,77,79;
                                      frob =
                                      (\y.
                                           ring_pow K y
                                           (ring_char K EXP (e * n))) [81]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "frob"),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,69,74,73,77,79,80;
                                      prime (ring_char K) [82]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,69,74,73,77,79;
                                      ring_endomorphism K
                                      (\y.
                                           ring_pow K y
                                           (ring_char K EXP (e * n))) [83]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RING_ENDOMORPHISM_FROBENIUS_ITERATE),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,69,74,73,77,79,82;
                                      ring_endomorphism K frob [84]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "frob = (\\y:(((1->num)->A)->bool).\n     ring_pow K y (ring_char K EXP (e * n)))")
  SUBST1_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,69,74,73,77,79,81,83;
                                      ring_endomorphism K frob
                                      ==> d <= n [85]
                                      proof
                                        assume ring_endomorphism K frob [86];
                                        !proj.
                                            ring_coset R J = proj
                                            ==> ring_endomorphism K
                                                frob
                                            ==> (\y.
                                                     ring_pow K y
                                                     (q EXP n)) =
                                                frob
                                            ==> q EXP n =
                                                ring_char K EXP (e * n)
                                            ==> q = ring_char f EXP e
                                            ==> ~(e = 0)
                                            ==> ring_char K =
                                                ring_char f
                                            ==> ring_char R =
                                                ring_char f
                                            ==> ring_homomorphism (R,K)
                                                proj
                                            ==> d <= n [87]
                                        proof
                                          let proj be ((1->num)->A)->((1->num)->A)->bool;
                                          assume ring_coset R J = proj [88];
                                          assume ring_endomorphism K
                                                 frob [89];
                                          assume (\y.
                                                      ring_pow K y
                                                      (q EXP n)) =
                                                 frob [90];
                                          assume q EXP n =
                                                 ring_char K EXP
                                                 (e * n) [91];
                                          assume q = ring_char f EXP e [92];
                                          assume ~(e = 0) [93];
                                          assume ring_char K =
                                                 ring_char f [94];
                                          assume ring_char R =
                                                 ring_char f [95];
                                          assume ring_homomorphism
                                                 (R,K)
                                                 proj [96];
                                          ring_epimorphism
                                          (R,quotient_ring R J)
                                          (ring_coset R J) [97]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RING_EPIMORPHISM_RING_COSET),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,36;
                                          ring_epimorphism
                                          (R,quotient_ring R J)
                                          proj [98]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "proj"),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,97;
                                          ring_epimorphism (R,K) proj [99]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "K"),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,98;
                                          ring_epimorphism (R,K) proj
                                          ==> d <= n [100]
                                          proof
                                            assume ring_epimorphism
                                                   (R,K)
                                                   proj [101];
                                            ring_homomorphism (K,K)
                                            frob [102]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM ring_endomorphism]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101;
                                            ring_homomorphism (R,K)
                                            proj /\
                                            ring_homomorphism (K,K)
                                            frob [103]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,96,102;
                                            ?r2.
                                                ring_homomorphism
                                                (R,r2)
                                                proj /\
                                                ring_homomorphism
                                                (r2,K)
                                                frob [104]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "K:(((1->num)->A)->bool) ring")),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,103;
                                            ring_homomorphism (R,K)
                                            (frob o proj) [105]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,104;
                                            ring_homomorphism (R,K)
                                            (frob o proj)
                                            ==> d <= n [106]
                                            proof
                                              assume ring_homomorphism
                                                     (R,K)
                                                     (frob o proj) [107];
                                              !c.
                                                  c IN ring_carrier f
                                                  ==> (frob o proj)
                                                      (poly_const f c) =
                                                      proj
                                                      (poly_const f c) [108]
                                              proof
                                                let c be A;
                                                c IN ring_carrier f
                                                ==> (frob o proj)
                                                    (poly_const f c) =
                                                    proj
                                                    (poly_const f c) [109]
                                                proof
                                                  assume c IN
                                                         ring_carrier f [110];
                                                  ring_pow K
                                                  (proj
                                                  (poly_const f c))
                                                  (q EXP n) =
                                                  ring_pow K
                                                  (proj
                                                  (poly_const f c))
                                                  (q EXP n) [111]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110;
                                                  frob
                                                  (proj
                                                  (poly_const f c)) =
                                                  ring_pow K
                                                  (proj
                                                  (poly_const f c))
                                                  (q EXP n) [112]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "frob"),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,111;
                                                  poly_const f c IN
                                                  ring_carrier
                                                  (poly_ring f (:1)) [113]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [POLY_CONST]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,110;
                                                  poly_const f c IN
                                                  ring_carrier R [114]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "R"),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,113;
                                                  poly_const f c IN
                                                  ring_carrier R
                                                  ==> ring_pow K
                                                      (proj
                                                      (poly_const f c))
                                                      (q EXP n) =
                                                      proj
                                                      (poly_const f c) [115]
                                                  proof
                                                    assume poly_const f
                                                           c IN
                                                           ring_carrier
                                                           R [116];
                                                    field f /\
                                                    FINITE
                                                    (ring_carrier f) /\
                                                    c IN ring_carrier f [117]
                                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116;
                                                    ring_pow f c
                                                    (CARD
                                                     (ring_carrier f) EXP
                                                     n) =
                                                    c [118]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_FIELD_POW_ITERATE),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,117;
                                                    ring_pow f c
                                                    (q EXP n) =
                                                    c [119]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (ASSUME (parse_term "CARD(ring_carrier(f:A ring)) = q"))]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,118;
                                                    (poly_const :(A)ring->A->(1->num)->A)
                                                    f
                                                    (ring_pow f c
                                                    (q EXP n)) =
                                                    (poly_const :(A)ring->A->(1->num)->A)
                                                    f
                                                    c [120]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,119;
                                                    proj
                                                    (poly_const f
                                                    (ring_pow f c
                                                    (q EXP n))) =
                                                    proj
                                                    (poly_const f c) [121]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,120;
                                                    poly_const f
                                                    (ring_pow f c
                                                    (q EXP n)) =
                                                    ring_pow
                                                    (poly_ring f (:1))
                                                    (poly_const f c)
                                                    (q EXP n)
                                                    ==> proj
                                                        (ring_pow
                                                         (poly_ring f
                                                         (:1))
                                                         (poly_const f
                                                         c)
                                                        (q EXP n)) =
                                                        proj
                                                        (poly_const f
                                                        c) [122]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,121;
                                                    (c IN
                                                     ring_carrier f
                                                     ==> poly_const f
                                                         (ring_pow f c
                                                         (q EXP n)) =
                                                         ring_pow
                                                         (poly_ring f
                                                         (:1))
                                                         (poly_const f
                                                         c)
                                                         (q EXP n))
                                                    ==> proj
                                                        (ring_pow
                                                         (poly_ring f
                                                         (:1))
                                                         (poly_const f
                                                         c)
                                                        (q EXP n)) =
                                                        proj
                                                        (poly_const f
                                                        c) [123]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ASSUME (parse_term "(c:A) IN ring_carrier (f:A ring)")]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,122;
                                                    (!x n.
                                                         x IN
                                                         ring_carrier f
                                                         ==> poly_const
                                                             f
                                                             (ring_pow
                                                              f
                                                              x
                                                             n) =
                                                             ring_pow
                                                             (poly_ring
                                                              f
                                                             (:1))
                                                             (poly_const
                                                              f
                                                             x)
                                                             n)
                                                    ==> proj
                                                        (ring_pow
                                                         (poly_ring f
                                                         (:1))
                                                         (poly_const f
                                                         c)
                                                        (q EXP n)) =
                                                        proj
                                                        (poly_const f
                                                        c) [124]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th -> MP_TAC (SPECL [parse_term "c:A"; parse_term "q EXP n"] th))),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,123;
                                                    ring_homomorphism
                                                    (f,
                                                     poly_ring f (:1))
                                                    (poly_const f)
                                                    ==> proj
                                                        (ring_pow
                                                         (poly_ring f
                                                         (:1))
                                                         (poly_const f
                                                         c)
                                                        (q EXP n)) =
                                                        proj
                                                        (poly_const f
                                                        c) [125]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun hom -> MP_TAC (MATCH_MP RING_HOMOMORPHISM_POW hom))),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,124;
                                                    ring_homomorphism
                                                    (f,
                                                     poly_ring f (:1))
                                                    (poly_const f)
                                                    ==> proj
                                                        (ring_pow R
                                                         (poly_const f
                                                         c)
                                                        (q EXP n)) =
                                                        proj
                                                        (poly_const f
                                                        c) [126]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "R"),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,125;
                                                    proj
                                                    (ring_pow R
                                                     (poly_const f c)
                                                    (q EXP n)) =
                                                    proj
                                                    (poly_const f c) [127]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "f:A ring"; parse_term "(:1)"]
     RING_HOMOMORPHISM_POLY_CONST)),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,126;
                                                    proj
                                                    (ring_pow R
                                                     (poly_const f c)
                                                    (q EXP n)) =
                                                    ring_pow K
                                                    (proj
                                                    (poly_const f c))
                                                    (q EXP n)
                                                    ==> ring_pow K
                                                        (proj
                                                        (poly_const f
                                                        c))
                                                        (q EXP n) =
                                                        proj
                                                        (poly_const f
                                                        c) [128]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,127;
                                                    (poly_const f c IN
                                                     ring_carrier R
                                                     ==> proj
                                                         (ring_pow R
                                                          (poly_const f
                                                          c)
                                                         (q EXP n)) =
                                                         ring_pow K
                                                         (proj
                                                         (poly_const f
                                                         c))
                                                         (q EXP n))
                                                    ==> ring_pow K
                                                        (proj
                                                        (poly_const f
                                                        c))
                                                        (q EXP n) =
                                                        proj
                                                        (poly_const f
                                                        c) [129]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ASSUME
     (parse_term
        "poly_const (f:A ring) c IN ring_carrier (R:((1->num)->A)ring)")]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,128;
                                                    (!x n.
                                                         x IN
                                                         ring_carrier R
                                                         ==> proj
                                                             (ring_pow
                                                              R
                                                              x
                                                             n) =
                                                             ring_pow K
                                                             (proj x)
                                                             n)
                                                    ==> ring_pow K
                                                        (proj
                                                        (poly_const f
                                                        c))
                                                        (q EXP n) =
                                                        proj
                                                        (poly_const f
                                                        c) [130]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     MP_TAC
       (SPECL
          [parse_term "(poly_const (f:A ring) c):(1->num)->A";
          parse_term "q EXP n"] th))),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,129;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun hom -> MP_TAC (MATCH_MP RING_HOMOMORPHISM_POW hom))),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,116,130;
                                                  ring_pow K
                                                  (proj
                                                  (poly_const f c))
                                                  (q EXP n) =
                                                  proj (poly_const f c) [131]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "poly_const (f:A ring) c IN ring_carrier (R:((1->num)->A)ring)")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,114,115;
                                                  frob
                                                  (proj
                                                  (poly_const f c)) =
                                                  proj (poly_const f c) [132]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(frob:(((1->num)->A)->bool) -> ((1->num)->A)->bool)\n        ((proj:((1->num)->A) -> ((1->num)->A)->bool) (poly_const (f:A ring) c)) =\n      ring_pow K (proj (poly_const f c)) (q EXP n)")
  SUBST1_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,112,131;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,110,132;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,109;
                                              (!c.
                                                   c IN ring_carrier f
                                                   ==> (frob o proj)
                                                       (poly_const f c) =
                                                       proj
                                                       (poly_const f c))
                                              ==> d <= n [133]
                                              proof
                                                assume !c.
                                                           c IN
                                                           ring_carrier
                                                           f
                                                           ==> (frob o
                                                               proj)
                                                               (
                                                               poly_const
                                                               f
                                                               c) =
                                                               proj
                                                               (
                                                               poly_const
                                                               f
                                                               c) [134];
                                                ring_pow K
                                                (proj (poly_var f one))
                                                (q EXP n) =
                                                ring_pow K
                                                (proj (poly_var f one))
                                                (q EXP n) [135]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134;
                                                frob
                                                (proj (poly_var f one)) =
                                                ring_pow K
                                                (proj (poly_var f one))
                                                (q EXP n) [136]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "frob"),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,135;
                                                poly_var f one IN
                                                ring_carrier
                                                (poly_ring f (:1)) [137]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [POLY_VAR_UNIV]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134;
                                                poly_var f one IN
                                                ring_carrier R [138]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "R"),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,137;
                                                poly_var f one IN
                                                ring_carrier R
                                                ==> ring_pow K
                                                    (proj
                                                    (poly_var f one))
                                                    (q EXP n) =
                                                    proj
                                                    (poly_var f one) [139]
                                                proof
                                                  assume poly_var f one IN
                                                         ring_carrier R [140];
                                                  (ring_ideal R J \/
                                                   J subring_of R) /\
                                                  ring_pow R
                                                  (poly_var f one)
                                                  (q EXP n) IN
                                                  ring_carrier R /\
                                                  poly_var f one IN
                                                  ring_carrier R [141]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [RING_POW]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,140;
                                                  ring_sub R
                                                  (ring_pow R
                                                   (poly_var f one)
                                                  (q EXP n))
                                                  (poly_var f one) IN
                                                  ideal_generated R {p} [142]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC IN_IDEAL_GENERATED_SING),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,140,22;
                                                  ring_sub R
                                                  (ring_pow R
                                                   (poly_var f one)
                                                  (q EXP n))
                                                  (poly_var f one) IN
                                                  J [143]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "J"),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,140,142;
                                                  (ring_coset R J
                                                   (ring_pow R
                                                    (poly_var f one)
                                                   (q EXP n)) =
                                                   ring_coset R J
                                                   (poly_var f one)) =
                                                  (ring_sub R
                                                   (ring_pow R
                                                    (poly_var f one)
                                                   (q EXP n))
                                                   (poly_var f one) IN
                                                   J)
                                                  ==> ring_coset R J
                                                      (ring_pow R
                                                       (poly_var f one)
                                                      (q EXP n)) =
                                                      ring_coset R J
                                                      (poly_var f one) [144]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [th])),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,140,143;
                                                  ((ring_ideal R J \/
                                                    J subring_of R) /\
                                                   ring_pow R
                                                   (poly_var f one)
                                                   (q EXP n) IN
                                                   ring_carrier R /\
                                                   poly_var f one IN
                                                   ring_carrier R
                                                   ==> (ring_coset R J
                                                        (ring_pow R
                                                         (poly_var f
                                                         one)
                                                        (q EXP n)) =
                                                        ring_coset R J
                                                        (poly_var f
                                                        one)) =
                                                       (ring_sub R
                                                        (ring_pow R
                                                         (poly_var f
                                                         one)
                                                        (q EXP n))
                                                        (poly_var f
                                                        one) IN
                                                        J))
                                                  ==> ring_coset R J
                                                      (ring_pow R
                                                       (poly_var f one)
                                                      (q EXP n)) =
                                                      ring_coset R J
                                                      (poly_var f one) [145]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,140,141,144;
                                                  ring_coset R J
                                                  (ring_pow R
                                                   (poly_var f one)
                                                  (q EXP n)) =
                                                  ring_coset R J
                                                  (poly_var f one) [146]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "R:((1->num)->A)ring";
     parse_term "J:((1->num)->A)->bool";
     parse_term
       "ring_pow (R:((1->num)->A)ring) (poly_var (f:A ring) one) (q EXP n)";
     parse_term "poly_var (f:A ring) one"] RING_COSET_EQ)),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,140,145;
                                                  proj
                                                  (ring_pow R
                                                   (poly_var f one)
                                                  (q EXP n)) =
                                                  proj (poly_var f one) [147]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "proj"),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,140,146;
                                                  proj
                                                  (ring_pow R
                                                   (poly_var f one)
                                                  (q EXP n)) =
                                                  ring_pow K
                                                  (proj
                                                  (poly_var f one))
                                                  (q EXP n)
                                                  ==> ring_pow K
                                                      (proj
                                                      (poly_var f one))
                                                      (q EXP n) =
                                                      proj
                                                      (poly_var f one) [148]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,140,147;
                                                  (poly_var f one IN
                                                   ring_carrier R
                                                   ==> proj
                                                       (ring_pow R
                                                        (poly_var f
                                                        one)
                                                       (q EXP n)) =
                                                       ring_pow K
                                                       (proj
                                                       (poly_var f one))
                                                       (q EXP n))
                                                  ==> ring_pow K
                                                      (proj
                                                      (poly_var f one))
                                                      (q EXP n) =
                                                      proj
                                                      (poly_var f one) [149]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ASSUME
     (parse_term
        "poly_var (f:A ring) one IN ring_carrier (R:((1->num)->A)ring)")]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,140,148;
                                                  (!x n.
                                                       x IN
                                                       ring_carrier R
                                                       ==> proj
                                                           (ring_pow R
                                                            x
                                                           n) =
                                                           ring_pow K
                                                           (proj x)
                                                           n)
                                                  ==> ring_pow K
                                                      (proj
                                                      (poly_var f one))
                                                      (q EXP n) =
                                                      proj
                                                      (poly_var f one) [150]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     MP_TAC
       (SPECL [parse_term "poly_var (f:A ring) one"; parse_term "q EXP n"] th))),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,140,149;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun hom -> MP_TAC (MATCH_MP RING_HOMOMORPHISM_POW hom))),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,140,150;
                                                ring_pow K
                                                (proj (poly_var f one))
                                                (q EXP n) =
                                                proj (poly_var f one) [151]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "poly_var (f:A ring) one IN ring_carrier (R:((1->num)->A)ring)")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,138,139;
                                                frob
                                                (proj (poly_var f one)) =
                                                proj (poly_var f one) [152]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(frob:(((1->num)->A)->bool) -> ((1->num)->A)->bool)\n        ((proj:((1->num)->A) -> ((1->num)->A)->bool) (poly_var (f:A ring) one)) =\n      ring_pow K (proj (poly_var f one)) (q EXP n)")
  SUBST1_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,136,151;
                                                (frob o proj)
                                                (poly_var f one) =
                                                proj (poly_var f one) [153]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,152;
                                                (frob o proj)
                                                (poly_var f one) =
                                                proj (poly_var f one)
                                                ==> d <= n [154]
                                                proof
                                                  assume (frob o proj)
                                                         (poly_var f
                                                         one) =
                                                         proj
                                                         (poly_var f
                                                         one) [155];
                                                  ring_homomorphism
                                                  (R,K)
                                                  (frob o proj) /\
                                                  ring_homomorphism
                                                  (R,K)
                                                  proj /\
                                                  (!c.
                                                       c IN
                                                       ring_carrier f
                                                       ==> (frob o
                                                            proj)
                                                           (poly_const
                                                            f
                                                           c) =
                                                           proj
                                                           (poly_const
                                                            f
                                                           c)) /\
                                                  (!x.
                                                       x IN (:1)
                                                       ==> (frob o
                                                            proj)
                                                           (poly_var f
                                                           x) =
                                                           proj
                                                           (poly_var f
                                                           x)) [156]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [UNIV_1; FORALL_IN_INSERT; NOT_IN_EMPTY]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155;
                                                  (!p.
                                                       p IN
                                                       ring_carrier R
                                                       ==> (frob o
                                                            proj)
                                                           p =
                                                           proj p)
                                                  ==> d <= n [157]
                                                  proof
                                                    assume !p.
                                                               p IN
                                                               ring_carrier
                                                               R
                                                               ==> 
                                                               (frob o
                                                                proj)
                                                               p =
                                                               proj p [158];
                                                    !y.
                                                        y IN
                                                        ring_carrier K
                                                        ==> ring_pow K
                                                            y
                                                            (q EXP n) =
                                                            y [159]
                                                    proof
                                                      let y be ((1->num)->A)->bool;
                                                      y IN
                                                      ring_carrier K
                                                      ==> ring_pow K y
                                                          (q EXP n) =
                                                          y [160]
                                                      proof
                                                        assume y IN
                                                               ring_carrier
                                                               K [161];
                                                        ring_homomorphism
                                                        (R,K)
                                                        proj /\
                                                        IMAGE proj
                                                        (ring_carrier
                                                        R) =
                                                        ring_carrier K
                                                        ==> (?x.
                                                                x IN
                                                                ring_carrier
                                                                R /\
                                                                proj x =
                                                                y) [162]
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,161;
                                                        ring_epimorphism
                                                        (R,K)
                                                        proj
                                                        ==> (?x.
                                                                x IN
                                                                ring_carrier
                                                                R /\
                                                                proj x =
                                                                y) [163]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ring_epimorphism]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,161,162;
                                                        ?x.
                                                            x IN
                                                            ring_carrier
                                                            R /\
                                                            proj x = y [164]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME
     (parse_term
        "ring_epimorphism (R:((1->num)->A)ring,\n      K:(((1->num)->A)->bool) ring)\n      (proj:((1->num)->A) -> ((1->num)->A)->bool)"))),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,161,163;
                                                        !x.
                                                            proj x = y
                                                            ==> x IN
                                                                ring_carrier
                                                                R
                                                            ==> ring_pow
                                                                K
                                                                y
                                                                (q EXP
                                                                n) =
                                                                y [165]
                                                        proof
                                                          let x be (1->num)->A;
                                                          assume proj x =
                                                                 y [166];
                                                          assume x IN
                                                                 ring_carrier
                                                                 R [167];
                                                          x IN
                                                          ring_carrier
                                                          R
                                                          ==> proj x IN
                                                              ring_carrier
                                                              K
                                                          ==> ring_pow
                                                              K
                                                              (proj x)
                                                              (q EXP n) =
                                                              proj x [168]
                                                          proof
                                                            assume x IN
                                                                   ring_carrier
                                                                   R [169];
                                                            assume proj
                                                                   x IN
                                                                   ring_carrier
                                                                   K [170];
                                                            ring_pow K
                                                            (proj x)
                                                            (q EXP n) =
                                                            ((\y.
                                                                  ring_pow
                                                                  K
                                                                  y
                                                                  (q EXP
                                                                  n)) o
                                                             proj)
                                                            x [171]
                                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [o_THM]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,170,169;
                                                            ring_pow K
                                                            (proj x)
                                                            (q EXP n) =
                                                            (frob o
                                                             proj)
                                                            x [172]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "frob"),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,170,169,171;
                                                            (frob o
                                                             proj)
                                                            x =
                                                            proj x [173]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,170,169,169;
                                                          qed
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_pow K ((proj:((1->num)->A) -> ((1->num)->A)->bool) (x:(1->num)->A))\n        (q EXP n) =\n      ((frob:(((1->num)->A)->bool) -> ((1->num)->A)->bool) o proj) x")
  SUBST1_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,170,169,172,173;
                                                        qed
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,161,167,166,168;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?x:(1->num)->A. x IN ring_carrier R /\\\n     (proj:((1->num)->A) -> ((1->num)->A)->bool) x = y")
  STRIP_ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,161,164,165;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,160;
                                                    (!y.
                                                         y IN
                                                         ring_carrier K
                                                         ==> ring_pow K
                                                             y
                                                             (q EXP n) =
                                                             y)
                                                    ==> d <= n [174]
                                                    proof
                                                      assume !y.
                                                                 y IN
                                                                 ring_carrier
                                                                 K
                                                                 ==> 
                                                                 ring_pow
                                                                 K
                                                                 y
                                                                 (q EXP
                                                                  n) =
                                                                 y [175];
                                                      2 <= ring_char f [176]
                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_GE_2]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175;
                                                      2 <= ring_char f
                                                      ==> 2 <= q [177]
                                                      proof
                                                        assume 2 <=
                                                               ring_char
                                                               f [178];
                                                        2 <=
                                                        ring_char f EXP
                                                        1 [179]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_1]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,178,178;
                                                        ring_char f = 0
                                                        ==> 1 = 0
                                                        ==> e = 0 [180]
                                                        proof
                                                          assume ring_char
                                                                 f =
                                                                 0 [181];
                                                        qed
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,178,181;
                                                        ~(ring_char f =
                                                          0)
                                                        ==> ring_char f =
                                                            1 \/
                                                            1 <= e [182]
                                                        proof
                                                          assume ~(ring_char
                                                                   f =
                                                                   0) [183];
                                                        qed
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,178,183;
                                                        if ring_char f =
                                                           0
                                                         then 1 = 0
                                                             ==> 
                                                             e = 0
                                                         else ring_char
                                                             f =
                                                             1 \/
                                                             1 <= e [184]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,178,180,182;
                                                        ring_char f EXP
                                                        1 <=
                                                        q [185]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ASSUME (parse_term "q = ring_char(f:A ring) EXP e"); LE_EXP]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,178,184;
                                                        2 <=
                                                        ring_char f EXP
                                                        1 /\
                                                        ring_char f EXP
                                                        1 <=
                                                        q [186]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,178,179,185;
                                                        ?n.
                                                            2 <= n /\
                                                            n <= q [187]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ring_char(f:A ring) EXP 1")),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,178,186;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,178,187;
                                                      2 <= q [188]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "2 <= ring_char(f:A ring)") ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,176,177;
                                                      2 <= q ==> d <= n [189]
                                                      proof
                                                        assume 2 <= q [190];
                                                        q = 0
                                                        ==> 1 = 0
                                                        ==> n = 0 [191]
                                                        proof
                                                          assume q = 0 [192];
                                                        qed
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,192;
                                                        ~(q = 0)
                                                        ==> q = 1 \/
                                                            1 <= n [193]
                                                        proof
                                                          assume ~(q =
                                                                   0) [194];
                                                        qed
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,194;
                                                        if q = 0
                                                         then 1 = 0
                                                             ==> 
                                                             n = 0
                                                         else q = 1 \/
                                                             1 <= n [195]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,191,193;
                                                        2 <= q /\
                                                        (if q = 0
                                                         then 1 = 0
                                                              ==> 
                                                              n = 0
                                                         else q = 1 \/
                                                              1 <= n) [196]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,190,195;
                                                        2 <= q EXP 1 /\
                                                        q EXP 1 <=
                                                        q EXP n [197]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_1; LE_EXP]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,196;
                                                        ?n'.
                                                            2 <= n' /\
                                                            n' <=
                                                            q EXP n [198]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "q EXP 1")),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,197;
                                                        2 <= q EXP n [199]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,198;
                                                        2 <= q EXP n
                                                        ==> d <= n [200]
                                                        proof
                                                          assume 2 <=
                                                                 q EXP
                                                                 n [201];
                                                          (field K /\
                                                           FINITE
                                                           (ring_carrier
                                                           K) /\
                                                           2 <= q EXP n /\
                                                           (!a.
                                                                a IN
                                                                ring_carrier
                                                                K
                                                                ==> 
                                                                ring_pow
                                                                K
                                                                a
                                                                (q EXP
                                                                 n) =
                                                                a)
                                                           ==> CARD
                                                               (ring_carrier
                                                               K) <=
                                                               q EXP n)
                                                          ==> CARD
                                                              (ring_carrier
                                                              K) <=
                                                              q EXP n [202]
                                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,201;
                                                          CARD
                                                          (ring_carrier
                                                          K) <=
                                                          q EXP n [203]
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "K:(((1->num)->A)->bool) ring"; parse_term "q EXP n"]
     FIELD_ROOTS_BOUND)),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,201,202;
                                                          CARD
                                                          (ring_carrier
                                                          K) <=
                                                          q EXP n
                                                          ==> d <= n [204]
                                                          proof
                                                            assume CARD
                                                                   (ring_carrier
                                                                   K) <=
                                                                   q EXP
                                                                   n [205];
                                                            q EXP d <=
                                                            q EXP n [206]
                                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,201,205;
                                                            q = 0
                                                            ==> (d = 0
                                                                 ==> 
                                                                 n =
                                                                 0)
                                                            ==> d <= n [207]
                                                            proof
                                                              assume q = 0 [208];
                                                            qed
                                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,201,205,208;
                                                            ~(q = 0)
                                                            ==> q = 1 \/
                                                                d <= n
                                                            ==> d <= n [209]
                                                            proof
                                                              assume ~(q = 0) [210];
                                                            qed
                                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,201,205,210;
                                                            (if q = 0
                                                             then d = 0
                                                                  ==> 
                                                                  n =
                                                                  0
                                                             else q = 1 \/
                                                                  d <=
                                                                  n)
                                                            ==> d <= n [211]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,201,205,207,209;
                                                            q EXP d <=
                                                            q EXP n
                                                            ==> d <= n [212]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_EXP]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,201,205,211;
                                                          qed
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "q EXP d <= q EXP n") MP_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,201,205,206,212;
                                                        qed
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "CARD(ring_carrier(K:(((1->num)->A)->bool) ring)) <= q EXP n")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,201,203,204;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "2 <= q EXP n") ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,190,199,200;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "2 <= q") ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,175,188,189;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!y:(((1->num)->A)->bool). y IN ring_carrier K\n     ==> ring_pow K y (q EXP n) = y")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,158,159,174;
                                                  (ring_homomorphism
                                                   (R,K)
                                                   (frob o proj) /\
                                                   ring_homomorphism
                                                   (R,K)
                                                   proj /\
                                                   (!c.
                                                        c IN
                                                        ring_carrier f
                                                        ==> (frob o
                                                             proj)
                                                            (poly_const
                                                             f
                                                            c) =
                                                            proj
                                                            (poly_const
                                                             f
                                                            c)) /\
                                                   (!x.
                                                        x IN (:1)
                                                        ==> (frob o
                                                             proj)
                                                            (poly_var f
                                                            x) =
                                                            proj
                                                            (poly_var f
                                                            x))
                                                   ==> (!p.
                                                            p IN
                                                            ring_carrier
                                                            R
                                                            ==> 
                                                            (frob o
                                                             proj)
                                                            p =
                                                            proj p))
                                                  ==> d <= n [213]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,156,157;
                                                  (ring_homomorphism
                                                   (poly_ring f (:1),K)
                                                   (frob o proj) /\
                                                   ring_homomorphism
                                                   (poly_ring f (:1),K)
                                                   proj /\
                                                   (!c.
                                                        c IN
                                                        ring_carrier f
                                                        ==> (frob o
                                                             proj)
                                                            (poly_const
                                                             f
                                                            c) =
                                                            proj
                                                            (poly_const
                                                             f
                                                            c)) /\
                                                   (!x.
                                                        x IN (:1)
                                                        ==> (frob o
                                                             proj)
                                                            (poly_var f
                                                            x) =
                                                            proj
                                                            (poly_var f
                                                            x))
                                                   ==> (!p.
                                                            p IN
                                                            ring_carrier
                                                            (poly_ring
                                                             f
                                                            (:1))
                                                            ==> 
                                                            (frob o
                                                             proj)
                                                            p =
                                                            proj p))
                                                  ==> d <= n [214]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ASSUME (parse_term "poly_ring (f:A ring) (:1) = R")]),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,213;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term
        "(frob:(((1->num)->A)->bool) -> ((1->num)->A)->bool) o\n     (proj:((1->num)->A) -> ((1->num)->A)->bool)";
     parse_term "proj:((1->num)->A) -> ((1->num)->A)->bool";
     parse_term "f:A ring";
     parse_term "(:1)";
     parse_term "K:(((1->num)->A)->bool) ring"]
     RING_HOMOMORPHISMS_EQ_FROM_POLY_RING)),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,155,214;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "((frob:(((1->num)->A)->bool) -> ((1->num)->A)->bool) o\n     (proj:((1->num)->A) -> ((1->num)->A)->bool))\n      (poly_var (f:A ring) one) = proj (poly_var f one)")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,134,153,154;
                                              d <= n [215]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!c:A. c IN ring_carrier f\n     ==> ((frob:(((1->num)->A)->bool) -> ((1->num)->A)->bool) o\n          (proj:((1->num)->A) -> ((1->num)->A)->bool)) (poly_const f c) =\n          proj (poly_const f c)")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,108,133;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_homomorphism(R,K)\n    (proj:((1->num)->A) -> ((1->num)->A)->bool)")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,107,96,215;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_homomorphism(R,K)\n    ((frob:(((1->num)->A)->bool) -> ((1->num)->A)->bool) o\n     (proj:((1->num)->A) -> ((1->num)->A)->bool))")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,101,105,106;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_epimorphism(R,K)\n    (proj:((1->num)->A) -> ((1->num)->A)->bool)")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,96,95,94,93,92,91,90,89,88,99,100;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "proj = ring_coset R (J:((1->num)->A)->bool)")),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,69,74,73,77,79,86,87;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "ring_endomorphism (K:(((1->num)->A)->bool) ring) frob")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,69,74,73,77,79,84,85;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term "frob = \\y:(((1->num)->A)->bool). ring_pow K y (q EXP n)")),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,69,74,73,77,78;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "q EXP n = ring_char(K:(((1->num)->A)->bool) ring) EXP (e * n)")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,69,74,73,75,76;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?e. ~(e = 0) /\\ q = ring_char(f:A ring) EXP e")
  STRIP_ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,69,71,72;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_char(K:(((1->num)->A)->bool) ring) =\n                ring_char(f:A ring)")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,60,67,68;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "ring_char(R:((1->num)->A)ring) = ring_char(f:A ring)")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,54,58,59;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ring_homomorphism(R,K)\n                  (ring_coset R (J:((1->num)->A)->bool))")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,50,52,53;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "prime(ring_char(f:A ring))") ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,46,48,49;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "CARD(ring_carrier(K:(((1->num)->A)->bool) ring)) = q EXP d")
  ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,43,42,41,44,45;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "field (K:(((1->num)->A)->bool) ring) /\\ FINITE(ring_carrier K) /\\\n     CARD(ring_carrier K) =\n     CARD(ring_carrier(f:A ring)) EXP (poly_deg f (p:(1->num)->A))")
  STRIP_ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,37,36,39,40;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "maximal_ideal R (J:((1->num)->A)->bool) /\\\n                ring_ideal R (J:((1->num)->A)->bool)")
  STRIP_ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,32,34,35;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "PID (R:((1->num)->A)ring)") ASSUME_TAC),7,6,16,22,21,20,19,18,24,26,28,30,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "K = quotient_ring R (J:((1->num)->A)->bool)")),7,6,16,22,21,20,19,18,24,26,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "J = ideal_generated R {p:(1->num)->A}")),7,6,16,22,21,20,19,18,24,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "d = poly_deg f (p:(1->num)->A)")),7,6,16,22,21,20,19,18,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "q = CARD(ring_carrier(f:A ring))")),7,6,16,15,14,13,12,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "R = poly_ring (f:A ring) (:1)")),7,6,5,4,3,10,11;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(p:(1->num)->A) IN ring_carrier(poly_ring f (:1))")
  ASSUME_TAC),7,6,5,4,3,8,9;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;



(* Converse: if p is monic irreducible of degree d over GF(q) and
   p divides x^(q^n) - x, then d divides n.
   Proof: Write n = k*d + r with 0 <= r < d. Show p | x^(q^(k*d))-x
   via IRREDUCIBLE_DIVIDES_XQ_MINUS_X_GEN, let u = x^(q^(k*d)),
   then u^(q^r) = x^(q^n), so p | u^(q^r)-x. By RING_DIVIDES_REDUCE,
   p | x^(q^r)-x. If r > 0, IRREDUCIBLE_DIVIDES_DEGREE_BOUND gives
   d <= r < d, contradiction. So r = 0 and d | n. *)
let IRREDUCIBLE_DIVIDES_DEGREE = Miz3_inline.prove
 (`!f:A ring p n. field f /\ FINITE(ring_carrier f) /\
   ring_irreducible (poly_ring f (:1)) p /\ ring_divides (poly_ring f (:1)) p
     (ring_sub (poly_ring f (:1)) (ring_pow (poly_ring f (:1)) (poly_var f one)
                  (CARD(ring_carrier f) EXP n)) (poly_var f one))
   ==> (poly_deg f p) divides n`, ("@binding:Library/rabin_test.ml:777:4:IRREDUCIBLE_DIVIDES_DEGREE:0", {miz|!(f:(A)ring) p n. (field f /\
FINITE (ring_carrier f) /\
ring_irreducible (poly_ring f (:1)) p /\
ring_divides (poly_ring f (:1)) p
(ring_sub (poly_ring f (:1))
 (ring_pow (poly_ring f (:1)) (poly_var f one)
 (CARD (ring_carrier f) EXP n))
(poly_var f one))
==> poly_deg f p divides n)
proof
  let f be (A)ring;
  let p be (1->num)->A;
  let n be num;
  assume field f /\
  FINITE (ring_carrier f) /\
  ring_irreducible (poly_ring f (:1)) p /\
  ring_divides (poly_ring f (:1)) p
  (ring_sub (poly_ring f (:1))
   (ring_pow (poly_ring f (:1)) (poly_var f one)
   (CARD (ring_carrier f) EXP n))
  (poly_var f one)) [hyp];
  field f [part] by MESON_TAC, hyp;
  FINITE (ring_carrier f) [part2] by MESON_TAC, hyp;
  ring_irreducible (poly_ring f (:1)) p [part3] by MESON_TAC, hyp;
  ring_divides (poly_ring f (:1)) p
  (ring_sub (poly_ring f (:1))
   (ring_pow (poly_ring f (:1)) (poly_var f one)
   (CARD (ring_carrier f) EXP n))
  (poly_var f one)) [part4] by MESON_TAC, hyp;
  p IN ring_carrier (poly_ring f (:1)) [fact] by ASM_MESON_TAC [ring_irreducible], part, part2, part3, part4;
  set R = poly_ring f (:1) [definition];
  poly_ring f (:1) = R [fold] by SYM, definition;
  ring_irreducible R p [given] by SUBS, fold, part3;
  ring_divides R p
  (ring_sub R (ring_pow R (poly_var f one) (CARD (ring_carrier f) EXP n))
  (poly_var f one)) [given2] by SUBS, fold, part4;
  p IN ring_carrier R [given3] by SUBS, fold, fact;
  set q = CARD (ring_carrier f) [definition2];
  CARD (ring_carrier f) = q [fold2] by SYM, definition2;
  ring_divides R p
  (ring_sub R (ring_pow R (poly_var f one) (q EXP n)) (poly_var f one)) [given4] by SUBS, fold2, given2;
  set d = poly_deg f p [definition3];
  poly_deg f p = d [fold3] by SYM, definition3;
  d divides n [result]
  proof
    set x = poly_var f one [definition4];
    poly_var f one = x [fold4] by SYM, definition4;
    ring_divides R p (ring_sub R (ring_pow R x (q EXP n)) x) [given5] by SUBS, fold4, given4;
    cases;
    suppose n = 0 [case_hyp];
    qed by ASM_REWRITE_TAC [DIVIDES_0], part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp;
    suppose ~(n = 0) [case_hyp2];
      1 <= d [fact2]
      proof
        field f /\
        p IN ring_carrier (poly_ring f (:1)) /\
        ~(p = ring_0 (poly_ring f (:1))) /\
        ~ring_unit (poly_ring f (:1)) p [first3] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [ring_irreducible]), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2;
        1 <= poly_deg f p ==> 1 <= poly_deg f p [second3] by REWRITE_TAC [];
        (field f /\
         p IN ring_carrier (poly_ring f (:1)) /\
         ~(p = ring_0 (poly_ring f (:1))) /\
         ~ring_unit (poly_ring f (:1)) p
         ==> 1 <= poly_deg f p)
        ==> 1 <= poly_deg f p [sufficient17] by ANTS_TAC, part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, first3, second3;
        1 <= poly_deg f p [sufficient16] by MP_TAC
          (ISPECL
             [`f:A ring`; `p:(1->num)->A`; `(:1)`]
             POLY_NONUNIT_DEGREE_GE_1), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, sufficient17;
      qed by EXPAND_TAC "d", part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, sufficient16;
      x IN ring_carrier R [fact3]
      proof
        poly_var f one IN ring_carrier R [sufficient15] by (EXPAND_TAC "R" THEN REWRITE_TAC [POLY_VAR_UNIV]), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2;
      qed by EXPAND_TAC "x", part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, sufficient15;
      integral_domain R [fact4] by (EXPAND_TAC "R" THEN ASM_MESON_TAC [INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN]), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3;
      ~(q = 0) [fact5] by (EXPAND_TAC "q" THEN ASM_MESON_TAC [CARD_EQ_0; RING_CARRIER_NONEMPTY]), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4;
      ring_divides R p (ring_sub R (ring_pow R x (q EXP d)) x) [fact6] by (MP_TAC
        (ISPECL [`f:A ring`; `p:(1->num)->A`]
           IRREDUCIBLE_DIVIDES_XQ_MINUS_X) THEN ASM_REWRITE_TAC []), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5;
      set k = n DIV d [definition5];
      n DIV d = k [fold5] by SYM, definition5;
      set r = n MOD d [definition6];
      n MOD d = r [fold6] by SYM, definition6;
      n = k * d + r [fact7] by (MAP_EVERY EXPAND_TAC ["k"; "r"] THEN MESON_TAC [DIVISION_SIMP; ADD_SYM]), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6;
      r < d [fact8]
      proof
        n MOD d < d [sufficient14] by (REWRITE_TAC [MOD_LT_EQ] THEN ASM_ARITH_TAC), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7;
      qed by EXPAND_TAC "r", part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, sufficient14;
      ring_divides R p (ring_sub R (ring_pow R x (q EXP (k * d))) x) [fact9]
      proof
        exists x. k * d = d * x [sufficient13]
        proof
          take k;
        qed by ARITH_TAC, part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8;
        d divides k * d [sufficient12] by REWRITE_TAC [divides], sufficient13;
        (d divides k * d
         ==> ring_divides R p (ring_sub R (ring_pow R x (q EXP (k * d))) x))
        ==> ring_divides R p (ring_sub R (ring_pow R x (q EXP (k * d))) x) [sufficient11] by DISCH_THEN MATCH_MP_TAC, part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, sufficient12;
        (field f /\
         FINITE (ring_carrier f) /\
         ring_irreducible (poly_ring f (:1)) p /\
         poly_deg f p divides k * d
         ==> ring_divides (poly_ring f (:1)) p
             (ring_sub (poly_ring f (:1))
              (ring_pow (poly_ring f (:1)) (poly_var f one)
              (CARD (ring_carrier f) EXP (k * d)))
             (poly_var f one)))
        ==> ring_divides R p (ring_sub R (ring_pow R x (q EXP (k * d))) x) [sufficient10] by ASM_REWRITE_TAC [], part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, sufficient11;
      qed by MP_TAC
        (ISPECL
           [`f:A ring`; `p:(1->num)->A`; `k * d`]
           IRREDUCIBLE_DIVIDES_XQ_MINUS_X_GEN), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, sufficient10;
      set u = ring_pow R x (q EXP (k * d)) [definition7];
      ring_pow R x (q EXP (k * d)) = u [fold7] by SYM, definition7;
      ring_divides R p (ring_sub R u x) [given6] by SUBS, fold7, fact9;
      u IN ring_carrier R [fact10]
      proof
        ring_pow R x (q EXP (k * d)) IN ring_carrier R [sufficient9] by MATCH_MP_TAC RING_POW, fact3;
      qed by EXPAND_TAC "u", part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, sufficient9;
      ring_divides R p (ring_sub R (ring_pow R u (q EXP r)) x) [fact11]
      proof
        ring_pow R u (q EXP r) = ring_pow R x (q EXP n) [first2]
        proof
          ring_pow R (ring_pow R x (q EXP (k * d))) (q EXP r) =
          ring_pow R x (q EXP (k * d) * q EXP r)
          ==> ring_pow R (ring_pow R x (q EXP (k * d))) (q EXP r) =
              ring_pow R x (q EXP n) [second2]
          proof
            q EXP (k * d + r) = q EXP n [sufficient8] by (AP_TERM_TAC THEN ASM_ARITH_TAC), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10;
            q EXP (k * d) * q EXP r = q EXP n [sufficient7] by REWRITE_TAC [GSYM EXP_ADD], sufficient8;
            ring_pow R x (q EXP (k * d) * q EXP r) = ring_pow R x (q EXP n) [sufficient6] by AP_TERM_TAC, sufficient7;
          qed by DISCH_THEN SUBST1_TAC, part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10, sufficient6;
          (x IN ring_carrier R
           ==> ring_pow R (ring_pow R x (q EXP (k * d))) (q EXP r) =
               ring_pow R x (q EXP (k * d) * q EXP r))
          ==> ring_pow R (ring_pow R x (q EXP (k * d))) (q EXP r) =
              ring_pow R x (q EXP n) [sufficient5] by ANTS_TAC, part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10, fact3, second2;
          ring_pow R (ring_pow R x (q EXP (k * d))) (q EXP r) =
          ring_pow R x (q EXP n) [sufficient4] by MP_TAC
            (ISPECL
               [`R:((1->num)->A)ring`;
               `x:(1->num)->A`;
               `q EXP (k * d)`;
               `q EXP r`] RING_POW_POW), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10, sufficient5;
        qed by EXPAND_TAC "u", part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10, sufficient4;
      qed by SUBGOAL_THEN
        `ring_pow R (u:(1->num)->A) (q EXP r) =
                       ring_pow R x (q EXP n)`
        SUBST1_TAC, part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10, first2, given5;
      ~(q EXP r = 0) [fact12] by ASM_REWRITE_TAC [EXP_EQ_0], part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10, fact11;
      ring_divides R p (ring_sub R (ring_pow R x (q EXP r)) x) [fact13]
      proof
        (u IN ring_carrier R /\
         x IN ring_carrier R /\
         ring_divides R p (ring_sub R u x) /\
         ring_divides R p (ring_sub R (ring_pow R u (q EXP r)) x) /\
         ~(q EXP r = 0)
         ==> ring_divides R p (ring_sub R (ring_pow R x (q EXP r)) x))
        ==> ring_divides R p (ring_sub R (ring_pow R x (q EXP r)) x) [sufficient3] by ASM_REWRITE_TAC [], part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10, fact11, fact12;
      qed by MP_TAC
        (ISPECL
           [`R:((1->num)->A)ring`;
           `p:(1->num)->A`;
           `u:(1->num)->A`;
           `x:(1->num)->A`;
           `q EXP r`] RING_DIVIDES_REDUCE), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10, fact11, fact12, sufficient3;
      cases;
      suppose r = 0 [case_hyp3];
        exists x. n = d * x [sufficient]
        proof
          take k;
        qed by ASM_ARITH_TAC, part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10, fact11, fact12, fact13, case_hyp3;
      qed by REWRITE_TAC [divides], sufficient;
      suppose ~(r = 0) [case_hyp4];
        field f /\
        FINITE (ring_carrier f) /\
        ring_irreducible (poly_ring f (:1)) p /\
        ring_divides (poly_ring f (:1)) p
        (ring_sub (poly_ring f (:1))
         (ring_pow (poly_ring f (:1)) (poly_var f one)
         (CARD (ring_carrier f) EXP r))
        (poly_var f one)) /\
        1 <= r [first] by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10, fact11, fact12, fact13, case_hyp4;
        poly_deg f p <= r ==> d divides n [second] by ASM_ARITH_TAC, part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10, fact11, fact12, fact13, case_hyp4;
        (field f /\
         FINITE (ring_carrier f) /\
         ring_irreducible (poly_ring f (:1)) p /\
         ring_divides (poly_ring f (:1)) p
         (ring_sub (poly_ring f (:1))
          (ring_pow (poly_ring f (:1)) (poly_var f one)
          (CARD (ring_carrier f) EXP r))
         (poly_var f one)) /\
         1 <= r
         ==> poly_deg f p <= r)
        ==> d divides n [sufficient2] by ANTS_TAC, part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10, fact11, fact12, fact13, case_hyp4, first, second;
      qed by MP_TAC
        (ISPECL
           [`f:A ring`; `p:(1->num)->A`; `r:num`]
           IRREDUCIBLE_DIVIDES_DEGREE_BOUND), part, part2, given, given5, given3, fold, fold2, fold3, fold4, case_hyp2, fact2, fact3, fact4, fact5, fact6, fold5, fold6, fact7, fact8, given6, fold7, fact10, fact11, fact12, fact13, case_hyp4, sufficient2;
    end;
  end;
qed by SUBS, definition3, result;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Rabin's Irreducibility Test                                               *)
(*                                                                           *)
(* Let f be a monic polynomial of degree n > 0 over GF(q).                   *)
(* Let n = p1^a1 * ... * pk^ak be the prime factorization of n.              *)
(* Then f is irreducible over GF(q) if and only if:                          *)
(* (1) f divides x^(q^n) - x                                                 *)
(* (2) gcd(f, x^(q^(n/p)) - x) = 1 for each prime divisor p of n             *)
(*                                                                           *)
(* Note: condition (1) is equivalent to saying that all roots of f           *)
(* lie in GF(q^n), and condition (2) says no root lies in a proper subfield. *)
(* ------------------------------------------------------------------------- *)

(* Rabin's Test - forward direction: irreducible implies conditions *)
let RABIN_IRREDUCIBILITY_NECESSARY = Miz3_inline.prove
 (`!f:A ring p n.
   field f /\ FINITE(ring_carrier f) /\
   p IN ring_carrier(poly_ring f (:1)) /\
   poly_deg f p = n /\ ~(n = 0) /\
   ring_irreducible (poly_ring f (:1)) p
   ==> ring_divides (poly_ring f (:1)) p
         (ring_sub (poly_ring f (:1))
            (ring_pow (poly_ring f (:1)) (poly_var f one)
                      (CARD(ring_carrier f) EXP n))
            (poly_var f one)) /\
       !q. prime q /\ q divides n
           ==> ring_coprime (poly_ring f (:1))
                 (p, ring_sub (poly_ring f (:1))
                       (ring_pow (poly_ring f (:1)) (poly_var f one)
                                 (CARD(ring_carrier f) EXP (n DIV q)))
                       (poly_var f one))`,
  ("@binding:Library/rabin_test.ml:865:4:RABIN_IRREDUCIBILITY_NECESSARY:0", {miz|!(f:(A)ring) p n. (field f /\
FINITE (ring_carrier f) /\
p IN ring_carrier (poly_ring f (:1)) /\
poly_deg f p = n /\
~(n = 0) /\
ring_irreducible (poly_ring f (:1)) p
==> ring_divides (poly_ring f (:1)) p
    (ring_sub (poly_ring f (:1))
     (ring_pow (poly_ring f (:1)) (poly_var f one)
     (CARD (ring_carrier f) EXP n))
    (poly_var f one)) /\
    (forall q.
         prime q /\ q divides n
         ==> ring_coprime (poly_ring f (:1))
             (p,
              ring_sub (poly_ring f (:1))
              (ring_pow (poly_ring f (:1)) (poly_var f one)
              (CARD (ring_carrier f) EXP (n DIV q)))
              (poly_var f one))))
proof
  let f be (A)ring;
  let p be (1->num)->A;
  let n be num;
  assume field f /\
  FINITE (ring_carrier f) /\
  p IN ring_carrier (poly_ring f (:1)) /\
  poly_deg f p = n /\
  ~(n = 0) /\
  ring_irreducible (poly_ring f (:1)) p [hyp];
  thus ring_divides (poly_ring f (:1)) p
  (ring_sub (poly_ring f (:1))
   (ring_pow (poly_ring f (:1)) (poly_var f one)
   (CARD (ring_carrier f) EXP n))
  (poly_var f one)) by (MP_TAC
    (ISPECL [`f:A ring`; `p:(1->num)->A`]
       IRREDUCIBLE_DIVIDES_XQ_MINUS_X) THEN ASM_REWRITE_TAC []), hyp;
  thus forall q.
      prime q /\ q divides n
      ==> ring_coprime (poly_ring f (:1))
          (p,
           ring_sub (poly_ring f (:1))
           (ring_pow (poly_ring f (:1)) (poly_var f one)
           (CARD (ring_carrier f) EXP (n DIV q)))
           (poly_var f one))
  proof
    now [sufficient]
      let q' be num;
      thus prime q' /\ q' divides n
      ==> ring_coprime (poly_ring f (:1))
          (p,
           ring_sub (poly_ring f (:1))
           (ring_pow (poly_ring f (:1)) (poly_var f one)
           (CARD (ring_carrier f) EXP (n DIV q')))
           (poly_var f one))
      proof
        assume prime q' /\ q' divides n [hyp2];
        ring_irreducible (poly_ring f (:1)) p /\
        ring_sub (poly_ring f (:1))
        (ring_pow (poly_ring f (:1)) (poly_var f one)
        (CARD (ring_carrier f) EXP (n DIV q')))
        (poly_var f one) IN
        ring_carrier (poly_ring f (:1)) [first]
        proof
          ring_pow (poly_ring f (:1)) (poly_var f one)
          (CARD (ring_carrier f) EXP (n DIV q')) IN
          ring_carrier (poly_ring f (:1)) /\
          poly_var f one IN ring_carrier (poly_ring f (:1)) [sufficient4]
          proof
            thus ring_pow (poly_ring f (:1)) (poly_var f one)
            (CARD (ring_carrier f) EXP (n DIV q')) IN
            ring_carrier (poly_ring f (:1))
            proof
              poly_var f one IN ring_carrier (poly_ring f (:1)) [sufficient5] by REWRITE_TAC [POLY_VAR_UNIV];
            qed by MATCH_MP_TAC RING_POW, sufficient5;
            thus poly_var f one IN ring_carrier (poly_ring f (:1)) by REWRITE_TAC [POLY_VAR_UNIV];
          end;
          ring_sub (poly_ring f (:1))
          (ring_pow (poly_ring f (:1)) (poly_var f one)
          (CARD (ring_carrier f) EXP (n DIV q')))
          (poly_var f one) IN
          ring_carrier (poly_ring f (:1)) [sufficient3] by MATCH_MP_TAC RING_SUB, sufficient4;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient3;
        ring_divides (poly_ring f (:1)) p
        (ring_sub (poly_ring f (:1))
         (ring_pow (poly_ring f (:1)) (poly_var f one)
         (CARD (ring_carrier f) EXP (n DIV q')))
        (poly_var f one)) \/
        ring_coprime (poly_ring f (:1))
        (p,
         ring_sub (poly_ring f (:1))
         (ring_pow (poly_ring f (:1)) (poly_var f one)
         (CARD (ring_carrier f) EXP (n DIV q')))
         (poly_var f one))
        ==> ring_coprime (poly_ring f (:1))
            (p,
             ring_sub (poly_ring f (:1))
             (ring_pow (poly_ring f (:1)) (poly_var f one)
             (CARD (ring_carrier f) EXP (n DIV q')))
             (poly_var f one)) [second]
        proof
          now [first2]
            assume ring_divides (poly_ring f (:1)) p
            (ring_sub (poly_ring f (:1))
             (ring_pow (poly_ring f (:1)) (poly_var f one)
             (CARD (ring_carrier f) EXP (n DIV q')))
            (poly_var f one)) [hyp3];
            thus ring_coprime (poly_ring f (:1))
            (p,
             ring_sub (poly_ring f (:1))
             (ring_pow (poly_ring f (:1)) (poly_var f one)
             (CARD (ring_carrier f) EXP (n DIV q')))
             (poly_var f one))
            proof
              n divides n DIV q'
              ==> ring_coprime (poly_ring f (:1))
                  (p,
                   ring_sub (poly_ring f (:1))
                   (ring_pow (poly_ring f (:1)) (poly_var f one)
                   (CARD (ring_carrier f) EXP (n DIV q')))
                   (poly_var f one)) [sufficient7]
              proof
                assume n divides n DIV q' [hyp4];
                (prime q' /\ q' divides n /\ ~(n = 0) /\ n divides n DIV q' ==> false)
                ==> ring_coprime (poly_ring f (:1))
                    (p,
                     ring_sub (poly_ring f (:1))
                     (ring_pow (poly_ring f (:1)) (poly_var f one)
                     (CARD (ring_carrier f) EXP (n DIV q')))
                     (poly_var f one)) [sufficient8] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4;
              qed by exec_tactic "let DIVIDES_DIV_PRIME_ABSURD =\n  prove\n    ((parse_term\n        \"!n q. prime q /\\\\ q divides n /\\\\ ~(n = 0) /\\\\ n divides (n DIV q) ==> F\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (thenl_\n                        (then_\n                           (then_\n                              (then_\n                                 (thenl_\n                                    (then_\n                                       (thenl_\n                                          (then_\n                                             (then_ (REPEAT GEN_TAC)\n                                                STRIP_TAC)\n                                             (SUBGOAL_THEN\n                                                (parse_term\n                                                   \"2 <= q /\\\\ ~(q = 0)\")\n                                                STRIP_ASSUME_TAC))\n                                          [then_\n                                             (then_\n                                                (MP_TAC\n                                                   (SPEC (parse_term \"q:num\")\n                                                      PRIME_GE_2))\n                                                (ASM_REWRITE_TAC []))\n                                             ARITH_TAC;\n                                          ALL_TAC])\n                                       (SUBGOAL_THEN\n                                          (parse_term \"n = (n DIV q) * q\")\n                                          ASSUME_TAC))\n                                    [ASM_MESON_TAC [DIVIDES_DIV_MULT];\n                                    ALL_TAC])\n                                 (FIRST_X_ASSUM\n                                    ((o) MP_TAC\n                                       (GEN_REWRITE_RULE I [divides]))))\n                              (DISCH_THEN (X_CHOOSE_TAC (parse_term \"k:num\"))))\n                           (SUBGOAL_THEN (parse_term \"n * (k * q) = n * 1\")\n                              MP_TAC))\n                        [then_\n                           (then_\n                              (then_ (REWRITE_TAC [MULT_CLAUSES])\n                                 (UNDISCH_TAC\n                                    (parse_term \"n = (n DIV q) * q\")))\n                              (ASM_REWRITE_TAC [])) ARITH_TAC;\n                        ALL_TAC]) (REWRITE_TAC [EQ_MULT_LCANCEL]))\n                  (ASM_REWRITE_TAC [])) DISCH_TAC)\n            (MP_TAC\n               (SPECL [parse_term \"k:num\"; parse_term \"q:num\"] MULT_EQ_1)))\n         ASM_ARITH_TAC)) in\nMP_TAC\n  (SPECL [parse_term \"n:num\"; parse_term \"q':num\"] DIVIDES_DIV_PRIME_ABSURD)", hyp, hyp2, hyp3, hyp4, sufficient8;
              (field f /\
               FINITE (ring_carrier f) /\
               ring_irreducible (poly_ring f (:1)) p /\
               ring_divides (poly_ring f (:1)) p
               (ring_sub (poly_ring f (:1))
                (ring_pow (poly_ring f (:1)) (poly_var f one)
                (CARD (ring_carrier f) EXP (n DIV q')))
               (poly_var f one))
               ==> poly_deg f p divides n DIV q')
              ==> ring_coprime (poly_ring f (:1))
                  (p,
                   ring_sub (poly_ring f (:1))
                   (ring_pow (poly_ring f (:1)) (poly_var f one)
                   (CARD (ring_carrier f) EXP (n DIV q')))
                   (poly_var f one)) [sufficient6] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient7;
            qed by MP_TAC
              (ISPECL
                 [`f:A ring`;
                 `p:(1->num)->A`;
                 `n DIV q'`] IRREDUCIBLE_DIVIDES_DEGREE), hyp, hyp2, hyp3, sufficient6;
          end;
          now [second2]
            assume ring_coprime (poly_ring f (:1))
            (p,
             ring_sub (poly_ring f (:1))
             (ring_pow (poly_ring f (:1)) (poly_var f one)
             (CARD (ring_carrier f) EXP (n DIV q')))
             (poly_var f one)) [hyp5];
            thus ring_coprime (poly_ring f (:1))
            (p,
             ring_sub (poly_ring f (:1))
             (ring_pow (poly_ring f (:1)) (poly_var f one)
             (CARD (ring_carrier f) EXP (n DIV q')))
             (poly_var f one)) by ASM_REWRITE_TAC [], hyp, hyp2, hyp5;
          end;
        qed by DISCH_THEN DISJ_CASES_TAC, hyp, hyp2, first2, second2;
        (ring_irreducible (poly_ring f (:1)) p /\
         ring_sub (poly_ring f (:1))
         (ring_pow (poly_ring f (:1)) (poly_var f one)
         (CARD (ring_carrier f) EXP (n DIV q')))
         (poly_var f one) IN
         ring_carrier (poly_ring f (:1))
         ==> ring_divides (poly_ring f (:1)) p
             (ring_sub (poly_ring f (:1))
              (ring_pow (poly_ring f (:1)) (poly_var f one)
              (CARD (ring_carrier f) EXP (n DIV q')))
             (poly_var f one)) \/
             ring_coprime (poly_ring f (:1))
             (p,
              ring_sub (poly_ring f (:1))
              (ring_pow (poly_ring f (:1)) (poly_var f one)
              (CARD (ring_carrier f) EXP (n DIV q')))
              (poly_var f one)))
        ==> ring_coprime (poly_ring f (:1))
            (p,
             ring_sub (poly_ring f (:1))
             (ring_pow (poly_ring f (:1)) (poly_var f one)
             (CARD (ring_carrier f) EXP (n DIV q')))
             (poly_var f one)) [sufficient2] by ANTS_TAC, hyp, hyp2, first, second;
      qed by MP_TAC
        (ISPECL
           [`poly_ring (f:A ring) (:1)`;
           `p:(1->num)->A`;
           `ring_sub (poly_ring (f:A ring) (:1))
                           (ring_pow (poly_ring (f:A ring) (:1))
                                     (poly_var f one)
                                     (CARD(ring_carrier f) EXP (n DIV q')))
                           (poly_var (f:A ring) one)`]
           RING_IRREDUCIBLE_DIVIDES_OR_COPRIME), hyp, hyp2, sufficient2;
    end;
  qed by X_GEN_TAC `q':num`, hyp, sufficient;
end;
|miz}));;

(* Rabin's Test - backward direction: conditions imply irreducible *)
let RABIN_IRREDUCIBILITY_SUFFICIENT = Miz3_inline.prove
 (`!f:A ring p n.
   field f /\ FINITE(ring_carrier f) /\
   p IN ring_carrier(poly_ring f (:1)) /\
   ~(p = ring_0(poly_ring f (:1))) /\
   poly_deg f p = n /\ ~(n = 0) /\
   ring_divides (poly_ring f (:1)) p
     (ring_sub (poly_ring f (:1))
        (ring_pow (poly_ring f (:1)) (poly_var f one)
                  (CARD(ring_carrier f) EXP n))
        (poly_var f one)) /\
   (!q. prime q /\ q divides n
        ==> ring_coprime (poly_ring f (:1))
              (p, ring_sub (poly_ring f (:1))
                    (ring_pow (poly_ring f (:1)) (poly_var f one)
                              (CARD(ring_carrier f) EXP (n DIV q)))
                    (poly_var f one)))
   ==> ring_irreducible (poly_ring f (:1)) p`,
  ("@binding:Library/rabin_test.ml:933:4:RABIN_IRREDUCIBILITY_SUFFICIENT:0", {miz|!(f:(A)ring) p n. (field f /\
FINITE (ring_carrier f) /\
p IN ring_carrier (poly_ring f (:1)) /\
~(p = ring_0 (poly_ring f (:1))) /\
poly_deg f p = n /\
~(n = 0) /\
ring_divides (poly_ring f (:1)) p
(ring_sub (poly_ring f (:1))
 (ring_pow (poly_ring f (:1)) (poly_var f one)
 (CARD (ring_carrier f) EXP n))
(poly_var f one)) /\
(forall q.
     prime q /\ q divides n
     ==> ring_coprime (poly_ring f (:1))
         (p,
          ring_sub (poly_ring f (:1))
          (ring_pow (poly_ring f (:1)) (poly_var f one)
          (CARD (ring_carrier f) EXP (n DIV q)))
          (poly_var f one)))
==> ring_irreducible (poly_ring f (:1)) p)
proof
  let f be (A)ring;
  let p be (1->num)->A;
  let n be num;
  assume field f /\
  FINITE (ring_carrier f) /\
  p IN ring_carrier (poly_ring f (:1)) /\
  ~(p = ring_0 (poly_ring f (:1))) /\
  poly_deg f p = n /\
  ~(n = 0) /\
  ring_divides (poly_ring f (:1)) p
  (ring_sub (poly_ring f (:1))
   (ring_pow (poly_ring f (:1)) (poly_var f one)
   (CARD (ring_carrier f) EXP n))
  (poly_var f one)) /\
  (forall q.
       prime q /\ q divides n
       ==> ring_coprime (poly_ring f (:1))
           (p,
            ring_sub (poly_ring f (:1))
            (ring_pow (poly_ring f (:1)) (poly_var f one)
            (CARD (ring_carrier f) EXP (n DIV q)))
            (poly_var f one))) [hyp];
  field f [part] by MESON_TAC, hyp;
  FINITE (ring_carrier f) [part2] by MESON_TAC, hyp;
  p IN ring_carrier (poly_ring f (:1)) [part3] by MESON_TAC, hyp;
  ~(p = ring_0 (poly_ring f (:1))) [part4] by MESON_TAC, hyp;
  poly_deg f p = n [part5] by MESON_TAC, hyp;
  ~(n = 0) [part6] by MESON_TAC, hyp;
  ring_divides (poly_ring f (:1)) p
  (ring_sub (poly_ring f (:1))
   (ring_pow (poly_ring f (:1)) (poly_var f one)
   (CARD (ring_carrier f) EXP n))
  (poly_var f one)) [part7] by MESON_TAC, hyp;
  forall q.
      prime q /\ q divides n
      ==> ring_coprime (poly_ring f (:1))
          (p,
           ring_sub (poly_ring f (:1))
           (ring_pow (poly_ring f (:1)) (poly_var f one)
           (CARD (ring_carrier f) EXP (n DIV q)))
           (poly_var f one)) [part8] by MESON_TAC, hyp;
  set R = poly_ring f (:1) [definition];
  poly_ring f (:1) = R [fold] by SYM, definition;
  p IN ring_carrier R [given] by SUBS, fold, part3;
  ~(p = ring_0 R) [given2] by SUBS, fold, part4;
  ring_divides R p
  (ring_sub R (ring_pow R (poly_var f one) (CARD (ring_carrier f) EXP n))
  (poly_var f one)) [given3] by SUBS, fold, part7;
  forall q.
      prime q /\ q divides n
      ==> ring_coprime R
          (p,
           ring_sub R
           (ring_pow R (poly_var f one)
           (CARD (ring_carrier f) EXP (n DIV q)))
           (poly_var f one)) [given4] by SUBS, fold, part8;
  integral_domain R [fact] by (EXPAND_TAC "R" THEN ASM_MESON_TAC [INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN]), part, part2, given, given2, part5, part6, given3, given4, fold;
  ~ring_unit R p [fact2]
  proof
    now [sufficient40]
      assume ring_unit R p [hyp26];
      thus false
      proof
        integral_domain f [first12] by ASM_MESON_TAC [FIELD_IMP_INTEGRAL_DOMAIN], part, part2, given, given2, part5, part6, given3, given4, fold, fact, hyp26;
        (ring_unit (poly_ring f (:1)) p <=>
         (exists c. ring_unit f c /\ p = poly_const f c))
        ==> false [second12]
        proof
          now [sufficient43]
            let c be A;
            assume ring_unit f c [hyp27];
            assume p = poly_const f c [hyp28];
            thus false by ASM_MESON_TAC [POLY_DEG_CONST], part, part2, given, given2, part5, part6, given3, given4, fold, fact, hyp26, hyp27, hyp28;
          end;
          ~(exists c. ring_unit f c /\ p = poly_const f c) [sufficient42] by DISCH_THEN (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC), part, part2, given, given2, part5, part6, given3, given4, fold, fact, hyp26, sufficient43;
        qed by ASM_REWRITE_TAC [], part, part2, given, given2, part5, part6, given3, given4, fold, fact, hyp26, sufficient42;
        (integral_domain f
         ==> (ring_unit (poly_ring f (:1)) p <=>
              (exists c. ring_unit f c /\ p = poly_const f c)))
        ==> false [sufficient41] by ANTS_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, hyp26, first12, second12;
      qed by MP_TAC
        (ISPECL
           [`f:A ring`; `(:1)`; `p:(1->num)->A`]
           RING_UNIT_POLY_DOMAIN), part, part2, given, given2, part5, part6, given3, given4, fold, fact, hyp26, sufficient41;
    end;
  qed by DISCH_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, sufficient40;
  ~ring_irreducible R p ==> false [sufficient]
  proof
    assume ~ring_irreducible R p [hyp2];
    exists a b.
        a IN ring_carrier R /\
        b IN ring_carrier R /\
        ring_mul R a b = p /\
        ~ring_unit R a /\
        ~ring_unit R b [first]
    proof
      now [sufficient5]
        let b a be (1->num)->A;
        assume a IN ring_carrier R [hyp3];
        assume b IN ring_carrier R [hyp4];
        assume ring_mul R a b = p [hyp5];
        assume ~ring_unit R a [hyp6];
        assume ~ring_unit R b [hyp7];
        thus exists a b.
            a IN ring_carrier R /\
            b IN ring_carrier R /\
            ring_mul R a b = p /\
            ~ring_unit R a /\
            ~ring_unit R b by (MAP_EVERY EXISTS_TAC [`a:(1->num)->A`; `b:(1->num)->A`] THEN ASM_REWRITE_TAC [GSYM POLY_RING_CLAUSES]), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp3, hyp4, hyp5, hyp6, hyp7;
      end;
      (exists a b.
           (a IN ring_carrier R /\ b IN ring_carrier R /\ ring_mul R a b = p) /\
           ~ring_unit R a /\
           ~ring_unit R b)
      ==> (exists a b.
               a IN ring_carrier R /\
               b IN ring_carrier R /\
               ring_mul R a b = p /\
               ~ring_unit R a /\
               ~ring_unit R b) [sufficient4] by STRIP_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, sufficient5;
      ~(p IN ring_carrier R) \/
      p = ring_0 R \/
      ring_unit R p \/
      (exists a b.
           (a IN ring_carrier R /\ b IN ring_carrier R /\ ring_mul R a b = p) /\
           ~ring_unit R a /\
           ~ring_unit R b)
      ==> (exists a b.
               a IN ring_carrier R /\
               b IN ring_carrier R /\
               ring_mul R a b = p /\
               ~ring_unit R a /\
               ~ring_unit R b) [sufficient3] by ASM_REWRITE_TAC [POLY_RING_CLAUSES], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, sufficient4;
      ~ring_irreducible R p
      ==> (exists a b.
               a IN ring_carrier R /\
               b IN ring_carrier R /\
               ring_mul R a b = p /\
               ~ring_unit R a /\
               ~ring_unit R b) [sufficient2] by REWRITE_TAC [ring_irreducible; DE_MORGAN_THM; NOT_FORALL_THM; NOT_IMP], sufficient3;
    qed by MATCH_MP_TAC, sufficient2, hyp2;
    now [second]
      let b a be (1->num)->A;
      assume a IN ring_carrier R [hyp8];
      assume b IN ring_carrier R [hyp9];
      assume ring_mul R a b = p [hyp10];
      assume ~ring_unit R a [hyp11];
      assume ~ring_unit R b [hyp12];
      thus false
      proof
        ~(a = ring_0 R) /\ ~(b = ring_0 R) [first2] by ASM_MESON_TAC [RING_MUL_LZERO; RING_MUL_RZERO], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12;
        now [second2]
          assume ~(a = ring_0 R) [hyp13];
          assume ~(b = ring_0 R) [hyp14];
          thus false
          proof
            ring_polynomial f a /\ ring_polynomial f b [first3]
            proof
              thus ring_polynomial f a
              proof
                a IN ring_carrier (poly_ring f (:1)) ==> ring_polynomial f a [sufficient9] by (REWRITE_TAC [POLY_RING_CLAUSES; IN_ELIM_THM] THEN SIMP_TAC []), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14;
                a IN ring_carrier R ==> ring_polynomial f a [sufficient8] by EXPAND_TAC "R", part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, sufficient9;
              qed by MATCH_MP_TAC, sufficient8, hyp8;
              thus ring_polynomial f b
              proof
                b IN ring_carrier (poly_ring f (:1)) ==> ring_polynomial f b [sufficient7] by (REWRITE_TAC [POLY_RING_CLAUSES; IN_ELIM_THM] THEN SIMP_TAC []), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp10, hyp11, hyp12, hyp13, hyp14;
                b IN ring_carrier R ==> ring_polynomial f b [sufficient6] by EXPAND_TAC "R", part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp10, hyp11, hyp12, hyp13, hyp14, sufficient7;
              qed by MATCH_MP_TAC, sufficient6, hyp9;
            end;
            now [second3]
              assume ring_polynomial f a [hyp15];
              assume ring_polynomial f b [hyp16];
              thus false
              proof
                poly_deg f (poly_mul f a b) = poly_deg f a + poly_deg f b [fact3]
                proof
                  ring_0 R = poly_0 f [first11] by (EXPAND_TAC "R" THEN REWRITE_TAC [POLY_RING_CLAUSES]), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16;
                  a = ring_0 R <=> b = ring_0 R [second11] by ASM_REWRITE_TAC [], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16;
                  a = poly_0 f <=> b = poly_0 f [sufficient39] by SUBGOAL_THEN `ring_0 (R:((1->num)->A)ring) = poly_0 (f:A ring)`
                    ((o) SUBST1_TAC SYM), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, first11, second11;
                  integral_domain f /\
                  ring_polynomial f a /\
                  ring_polynomial f b /\
                  (a = poly_0 f <=> b = poly_0 f) [sufficient38] by ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, sufficient39;
                qed by MATCH_MP_TAC POLY_DEG_MUL, sufficient38;
                poly_deg f a + poly_deg f b = n [fact4]
                proof
                  poly_mul f a b = p [fact17] by ASM_MESON_TAC [POLY_RING_CLAUSES], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3;
                qed by ASM_MESON_TAC [], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact17;
                1 <= poly_deg f a /\ 1 <= poly_deg f b [first4]
                proof
                  thus 1 <= poly_deg f a
                  proof
                    (field f /\
                     a IN ring_carrier (poly_ring f (:1)) /\
                     ~(a = ring_0 (poly_ring f (:1))) /\
                     ~ring_unit (poly_ring f (:1)) a
                     ==> 1 <= poly_deg f a)
                    ==> 1 <= poly_deg f a [sufficient11] by thenl_ ANTS_TAC
                      [then_ (ASM_REWRITE_TAC []) (ASM_MESON_TAC [POLY_RING_CLAUSES]);
                      SIMP_TAC []], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4;
                  qed by MP_TAC
                    (ISPECL
                       [`f:A ring`; `a:(1->num)->A`; `(:1)`]
                       POLY_NONUNIT_DEGREE_GE_1), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, sufficient11;
                  thus 1 <= poly_deg f b
                  proof
                    (field f /\
                     b IN ring_carrier (poly_ring f (:1)) /\
                     ~(b = ring_0 (poly_ring f (:1))) /\
                     ~ring_unit (poly_ring f (:1)) b
                     ==> 1 <= poly_deg f b)
                    ==> 1 <= poly_deg f b [sufficient10] by thenl_ ANTS_TAC
                      [then_ (ASM_REWRITE_TAC []) (ASM_MESON_TAC [POLY_RING_CLAUSES]);
                      SIMP_TAC []], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4;
                  qed by MP_TAC
                    (ISPECL
                       [`f:A ring`; `b:(1->num)->A`; `(:1)`]
                       POLY_NONUNIT_DEGREE_GE_1), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, sufficient10;
                end;
                now [second4]
                  assume 1 <= poly_deg f a [hyp17];
                  assume 1 <= poly_deg f b [hyp18];
                  thus false
                  proof
                    poly_deg f a < n [fact5] by ASM_ARITH_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18;
                    UFD R [fact6] by (EXPAND_TAC "R" THEN ASM_MESON_TAC [PID_IMP_UFD; PID_POLY_RING]), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5;
                    (integral_domain R /\ noetherian_ring R \/ UFD R) /\
                    a IN ring_carrier R /\
                    ~(a = ring_0 R) /\
                    ~ring_unit R a [first5] by ASM_REWRITE_TAC [], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6;
                    (exists p. ring_irreducible R p /\ ring_divides R p a) ==> false [second5]
                    proof
                      now [sufficient13]
                        let g be (1->num)->A;
                        assume ring_irreducible R g [hyp19];
                        assume ring_divides R g a [hyp20];
                        thus false
                        proof
                          ring_divides R g p [fact7]
                          proof
                            exists b. ring_divides R g b /\ ring_divides R b p [sufficient34]
                            proof
                              take a;
                              exists x. x IN ring_carrier R /\ p = ring_mul R a x [sufficient37]
                              proof
                                take b;
                              qed by ASM_REWRITE_TAC [], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20;
                              a IN ring_carrier R /\
                              p IN ring_carrier R /\
                              (exists x. x IN ring_carrier R /\ p = ring_mul R a x) [sufficient36] by ASM_REWRITE_TAC [], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, sufficient37;
                              ring_divides R a p [sufficient35] by REWRITE_TAC [ring_divides], sufficient36;
                            qed by ASM_REWRITE_TAC [], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, sufficient35;
                          qed by MATCH_MP_TAC RING_DIVIDES_TRANS, sufficient34;
                          ring_divides R g
                          (ring_sub R (ring_pow R (poly_var f one) (CARD (ring_carrier f) EXP n))
                          (poly_var f one)) [fact8]
                          proof
                            exists b.
                                ring_divides R g b /\
                                ring_divides R b
                                (ring_sub R
                                 (ring_pow R (poly_var f one) (CARD (ring_carrier f) EXP n))
                                (poly_var f one)) [sufficient33]
                            proof
                              take p;
                            qed by ASM_REWRITE_TAC [], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7;
                          qed by MATCH_MP_TAC RING_DIVIDES_TRANS, sufficient33;
                          g IN ring_carrier R [fact9] by ASM_MESON_TAC [ring_irreducible], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8;
                          poly_deg f g divides n [fact10]
                          proof
                            (field f /\
                             FINITE (ring_carrier f) /\
                             ring_irreducible (poly_ring f (:1)) g /\
                             ring_divides (poly_ring f (:1)) g
                             (ring_sub (poly_ring f (:1))
                              (ring_pow (poly_ring f (:1)) (poly_var f one)
                              (CARD (ring_carrier f) EXP n))
                             (poly_var f one))
                             ==> poly_deg f g divides n)
                            ==> poly_deg f g divides n [sufficient32] by ASM_REWRITE_TAC [], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9;
                          qed by MP_TAC
                            (ISPECL
                               [`f:A ring`; `g:(1->num)->A`; `n:num`]
                               IRREDUCIBLE_DIVIDES_DEGREE), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, sufficient32;
                          1 <= poly_deg f g [fact11]
                          proof
                            field f /\
                            g IN ring_carrier (poly_ring f (:1)) /\
                            ~(g = ring_0 (poly_ring f (:1))) /\
                            ~ring_unit (poly_ring f (:1)) g [first10] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [ring_irreducible; POLY_RING_CLAUSES]), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10;
                            1 <= poly_deg f g ==> 1 <= poly_deg f g [second10] by SIMP_TAC [];
                            (field f /\
                             g IN ring_carrier (poly_ring f (:1)) /\
                             ~(g = ring_0 (poly_ring f (:1))) /\
                             ~ring_unit (poly_ring f (:1)) g
                             ==> 1 <= poly_deg f g)
                            ==> 1 <= poly_deg f g [sufficient31] by ANTS_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10, first10, second10;
                          qed by MP_TAC
                            (ISPECL
                               [`f:A ring`; `g:(1->num)->A`; `(:1)`]
                               POLY_NONUNIT_DEGREE_GE_1), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10, sufficient31;
                          poly_deg f g <= poly_deg f a [fact12]
                          proof
                            now [sufficient24]
                              let h be (1->num)->A;
                              assume h IN ring_carrier R [hyp24];
                              assume a = ring_mul R g h [hyp25];
                              thus poly_deg f g <= poly_deg f a
                              proof
                                ~(h = ring_0 R) [fact16] by ASM_MESON_TAC [RING_MUL_RZERO], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, fact9, hyp8, hyp24, hyp25;
                                poly_deg f a = poly_deg f g + poly_deg f h [first7]
                                proof
                                  poly_deg f a = poly_deg f (poly_mul f g h) [first8] by (AP_TERM_TAC THEN ASM_MESON_TAC [POLY_RING_CLAUSES]), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, fact9, hyp8, hyp24, hyp25, fact16;
                                  poly_deg f (poly_mul f g h) = poly_deg f g + poly_deg f h [second7]
                                  proof
                                    ring_polynomial f g /\
                                    ring_polynomial f h /\
                                    (g = poly_0 f <=> h = poly_0 f) [sufficient26]
                                    proof
                                      thus ring_polynomial f g
                                      proof
                                        g IN ring_carrier (poly_ring f (:1)) ==> ring_polynomial f g [sufficient30] by (REWRITE_TAC [POLY_RING_CLAUSES; IN_ELIM_THM] THEN SIMP_TAC []), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, hyp8, hyp24, hyp25, fact16;
                                        g IN ring_carrier R ==> ring_polynomial f g [sufficient29] by EXPAND_TAC "R", part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, hyp8, hyp24, hyp25, fact16, sufficient30;
                                      qed by UNDISCH_TAC `g:(1->num)->A IN ring_carrier R`, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, fact9, hyp8, hyp24, hyp25, fact16, sufficient29;
                                      thus ring_polynomial f h /\ (g = poly_0 f <=> h = poly_0 f)
                                      proof
                                        thus ring_polynomial f h
                                        proof
                                          h IN ring_carrier (poly_ring f (:1)) ==> ring_polynomial f h [sufficient28] by (REWRITE_TAC [POLY_RING_CLAUSES; IN_ELIM_THM] THEN SIMP_TAC []), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, fact9, hyp8, hyp25, fact16;
                                          h IN ring_carrier R ==> ring_polynomial f h [sufficient27] by EXPAND_TAC "R", part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, fact9, hyp8, hyp25, fact16, sufficient28;
                                        qed by MATCH_MP_TAC, sufficient27, hyp24;
                                        thus g = poly_0 f <=> h = poly_0 f
                                        proof
                                          ring_0 R = poly_0 f [first9] by (EXPAND_TAC "R" THEN REWRITE_TAC [POLY_RING_CLAUSES]), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, fact9, hyp8, hyp24, hyp25, fact16;
                                          g = ring_0 R <=> h = ring_0 R [second8] by ASM_MESON_TAC [ring_irreducible], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, fact9, hyp8, hyp24, hyp25, fact16;
                                        qed by SUBGOAL_THEN `ring_0 (R:((1->num)->A)ring) = poly_0 (f:A ring)`
                                          ((o) SUBST1_TAC SYM), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, fact9, hyp8, hyp24, hyp25, fact16, first9, second8;
                                      end;
                                    end;
                                    integral_domain f /\
                                    ring_polynomial f g /\
                                    ring_polynomial f h /\
                                    (g = poly_0 f <=> h = poly_0 f) [sufficient25] by ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, fact9, hyp8, hyp24, hyp25, fact16, sufficient26;
                                  qed by MATCH_MP_TAC POLY_DEG_MUL, sufficient25;
                                qed by SUBGOAL_THEN
                                  `poly_deg f (a:(1->num)->A) =
                                                  poly_deg f (poly_mul f (g:(1->num)->A) (h:(1->num)->A))`
                                  SUBST1_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, fact9, hyp8, hyp24, hyp25, fact16, first8, second7;
                                poly_deg f a = poly_deg f g + poly_deg f h
                                ==> poly_deg f g <= poly_deg f a [second9] by ARITH_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, fact9, hyp8, hyp24, hyp25, fact16;
                              qed by SUBGOAL_THEN
                                `poly_deg f (a:(1->num)->A) =
                                               poly_deg f (g:(1->num)->A) + poly_deg f (h:(1->num)->A)`
                                MP_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, fact9, hyp8, hyp24, hyp25, fact16, first7, second9;
                            end;
                            g IN ring_carrier R /\
                            a IN ring_carrier R /\
                            (exists x. x IN ring_carrier R /\ a = ring_mul R g x)
                            ==> poly_deg f g <= poly_deg f a [sufficient23] by DISCH_THEN
                              (CONJUNCTS_THEN2 ASSUME_TAC
                                 (CONJUNCTS_THEN2 ASSUME_TAC
                                    (X_CHOOSE_THEN `h:(1->num)->A` STRIP_ASSUME_TAC))), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, fact7, fact8, fact9, fact10, fact11, sufficient24;
                            ring_divides R g a ==> poly_deg f g <= poly_deg f a [sufficient22] by REWRITE_TAC [ring_divides], sufficient23;
                          qed by MATCH_MP_TAC, sufficient22, hyp20;
                          poly_deg f g < n [fact13] by ASM_ARITH_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10, fact11, fact12;
                          now [sufficient16]
                            let l be num;
                            assume prime l [hyp21];
                            assume l divides n [hyp22];
                            assume poly_deg f g divides n DIV l [hyp23];
                            thus false
                            proof
                              ring_divides R g
                              (ring_sub R
                               (ring_pow R (poly_var f one) (CARD (ring_carrier f) EXP (n DIV l)))
                              (poly_var f one)) [fact14]
                              proof
                                (field f /\
                                 FINITE (ring_carrier f) /\
                                 ring_irreducible (poly_ring f (:1)) g /\
                                 poly_deg f g divides n DIV l
                                 ==> ring_divides (poly_ring f (:1)) g
                                     (ring_sub (poly_ring f (:1))
                                      (ring_pow (poly_ring f (:1)) (poly_var f one)
                                      (CARD (ring_carrier f) EXP (n DIV l)))
                                     (poly_var f one)))
                                ==> ring_divides R g
                                    (ring_sub R
                                     (ring_pow R (poly_var f one)
                                     (CARD (ring_carrier f) EXP (n DIV l)))
                                    (poly_var f one)) [sufficient21] by ASM_REWRITE_TAC [], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10, fact11, fact12, fact13, hyp21, hyp22, hyp23;
                              qed by MP_TAC
                                (ISPECL
                                   [`f:A ring`;
                                   `g:(1->num)->A`;
                                   `n DIV l`] IRREDUCIBLE_DIVIDES_XQ_MINUS_X_GEN), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10, fact11, fact12, fact13, hyp21, hyp22, hyp23, sufficient21;
                              ring_unit R g [first6]
                              proof
                                prime l /\ l divides n
                                ==> ring_coprime R
                                    (p,
                                     ring_sub R
                                     (ring_pow R (poly_var f one)
                                     (CARD (ring_carrier f) EXP (n DIV l)))
                                     (poly_var f one)) [fact15] by SPEC `l:num`, given4;
                                (forall d.
                                     ring_divides R d p /\
                                     ring_divides R d
                                     (ring_sub R
                                      (ring_pow R (poly_var f one)
                                      (CARD (ring_carrier f) EXP (n DIV l)))
                                     (poly_var f one))
                                     ==> ring_unit R d)
                                ==> ring_unit R g [sufficient20] by (DISCH_THEN ((o) MP_TAC (SPEC `g:(1->num)->A`)) THEN ASM_REWRITE_TAC []), part, part2, given, given2, part5, part6, given3, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10, fact11, fact12, fact13, hyp21, hyp22, hyp23, fact14;
                                p IN ring_carrier R /\
                                ring_sub R
                                (ring_pow R (poly_var f one) (CARD (ring_carrier f) EXP (n DIV l)))
                                (poly_var f one) IN
                                ring_carrier R /\
                                (forall d.
                                     ring_divides R d p /\
                                     ring_divides R d
                                     (ring_sub R
                                      (ring_pow R (poly_var f one)
                                      (CARD (ring_carrier f) EXP (n DIV l)))
                                     (poly_var f one))
                                     ==> ring_unit R d)
                                ==> ring_unit R g [sufficient19] by DISCH_THEN ((o) ((o) MP_TAC CONJUNCT2) CONJUNCT2), part, part2, given, given2, part5, part6, given3, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10, fact11, fact12, fact13, hyp21, hyp22, hyp23, fact14, sufficient20;
                                ring_coprime R
                                (p,
                                 ring_sub R
                                 (ring_pow R (poly_var f one) (CARD (ring_carrier f) EXP (n DIV l)))
                                 (poly_var f one))
                                ==> ring_unit R g [sufficient18] by REWRITE_TAC [ring_coprime], sufficient19;
                                (prime l /\ l divides n
                                 ==> ring_coprime R
                                     (p,
                                      ring_sub R
                                      (ring_pow R (poly_var f one)
                                      (CARD (ring_carrier f) EXP (n DIV l)))
                                      (poly_var f one)))
                                ==> ring_unit R g [sufficient17] by ASM_REWRITE_TAC [], part, part2, given, given2, part5, part6, given3, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10, fact11, fact12, fact13, hyp21, hyp22, hyp23, fact14, sufficient18;
                              qed by MATCH_MP_TAC, sufficient17, fact15;
                              ring_unit R g ==> false [second6] by ASM_MESON_TAC [ring_irreducible], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10, fact11, fact12, fact13, hyp21, hyp22, hyp23, fact14;
                            qed by SUBGOAL_THEN `ring_unit R (g:(1->num)->A)` MP_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10, fact11, fact12, fact13, hyp21, hyp22, hyp23, fact14, first6, second6;
                          end;
                          ~(exists q. prime q /\ q divides n /\ poly_deg f g divides n DIV q) [sufficient15] by DISCH_THEN (X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10, fact11, fact12, fact13, sufficient16;
                          (poly_deg f g divides n /\ 1 <= poly_deg f g /\ poly_deg f g < n
                           ==> (exists q. prime q /\ q divides n /\ poly_deg f g divides n DIV q))
                          ==> false [sufficient14] by ASM_REWRITE_TAC [], part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10, fact11, fact12, fact13, sufficient15;
                        qed by exec_tactic "let PROPER_DIVISOR_PRIME_FACTOR =\n  prove\n    ((parse_term\n        \"!d n. d divides n /\\\\ 1 <= d /\\\\ d < n\\n           ==> ?q. prime q /\\\\ q divides n /\\\\ d divides (n DIV q)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (thenl_\n                        (then_\n                           (thenl_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (thenl_\n                                          (then_\n                                             (then_\n                                                (thenl_\n                                                   (then_\n                                                      (then_ (REPEAT GEN_TAC)\n                                                         STRIP_TAC)\n                                                      (SUBGOAL_THEN\n                                                         (parse_term\n                                                            \"~(n DIV d = 1)\")\n                                                         ASSUME_TAC))\n                                                   [then_\n                                                      (then_\n                                                         (then_ DISCH_TAC\n                                                            (MP_TAC\n                                                               (SPECL\n                                                                  [parse_term\n                                                                    \"d:num\";\n                                                                  parse_term\n                                                                    \"n:num\"]\n                                                                  DIVIDES_DIV_MULT)))\n                                                         (ASM_REWRITE_TAC\n                                                            [MULT_CLAUSES]))\n                                                      ASM_ARITH_TAC;\n                                                   ALL_TAC])\n                                                (MP_TAC\n                                                   (SPEC\n                                                      (parse_term \"n DIV d\")\n                                                      PRIME_FACTOR)))\n                                             ANTS_TAC)\n                                          [then_\n                                             (then_\n                                                (MP_TAC\n                                                   (SPECL\n                                                      [parse_term \"d:num\";\n                                                      parse_term \"n:num\"]\n                                                      DIVIDES_DIV_MULT))\n                                                (ASM_REWRITE_TAC []))\n                                             ASM_ARITH_TAC;\n                                          ALL_TAC])\n                                       (DISCH_THEN\n                                          (X_CHOOSE_THEN (parse_term \"r:num\")\n                                             STRIP_ASSUME_TAC)))\n                                    (EXISTS_TAC (parse_term \"r:num\")))\n                                 (SUBGOAL_THEN\n                                    (parse_term \"(d * r) divides n\")\n                                    ASSUME_TAC))\n                              [ASM_REWRITE_TAC [GSYM DIVIDES_DIVIDES_DIV_EQ];\n                              ALL_TAC])\n                           (SUBGOAL_THEN (parse_term \"r divides n\")\n                              ASSUME_TAC))\n                        [ASM_MESON_TAC [DIVIDES_TRANS; DIVIDES_DIV_SELF];\n                        ALL_TAC]) (ASM_REWRITE_TAC []))\n                  (MP_TAC\n                     (SPECL\n                        [parse_term \"n:num\";\n                        parse_term \"r:num\";\n                        parse_term \"d:num\"] DIVIDES_DIVIDES_DIV)))\n               (ASM_REWRITE_TAC [])) (DISCH_THEN SUBST1_TAC))\n         (ASM_MESON_TAC [MULT_SYM]))) in\nMP_TAC\n  (SPECL [parse_term \"poly_deg f (g:(1->num)->A)\"; parse_term \"n:num\"]\n     PROPER_DIVISOR_PRIME_FACTOR)", part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, hyp19, hyp20, fact7, fact8, fact9, fact10, fact11, fact12, fact13, sufficient14;
                      end;
                    qed by DISCH_THEN (X_CHOOSE_THEN `g:(1->num)->A` STRIP_ASSUME_TAC), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, sufficient13;
                    ((integral_domain R /\ noetherian_ring R \/ UFD R) /\
                     a IN ring_carrier R /\
                     ~(a = ring_0 R) /\
                     ~ring_unit R a
                     ==> (exists p. ring_irreducible R p /\ ring_divides R p a))
                    ==> false [sufficient12] by ANTS_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, first5, second5;
                  qed by MP_TAC
                    (ISPECL [`R:((1->num)->A)ring`; `a:(1->num)->A`]
                       NOETHERIAN_DOMAIN_IRREDUCIBLE_FACTOR_EXISTS), part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, hyp17, hyp18, fact5, fact6, sufficient12;
                end;
              qed by SUBGOAL_THEN
                `1 <= poly_deg f (a:(1->num)->A) /\
                              1 <= poly_deg f (b:(1->num)->A)`
                STRIP_ASSUME_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, fact3, fact4, first4, second4;
            end;
          qed by SUBGOAL_THEN
            `ring_polynomial f (a:(1->num)->A) /\
                          ring_polynomial f (b:(1->num)->A)`
            STRIP_ASSUME_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, first3, second3;
        end;
      qed by SUBGOAL_THEN
        `~(a:(1->num)->A = ring_0 R) /\ ~(b:(1->num)->A = ring_0 R)`
        STRIP_ASSUME_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, hyp8, hyp9, hyp10, hyp11, hyp12, first2, second2;
    end;
  qed by SUBGOAL_THEN
    `?a b:(1->num)->A.
         a IN ring_carrier R /\ b IN ring_carrier R /\
         ring_mul R a b = p /\
         ~(ring_unit R a) /\ ~(ring_unit R b)`
    STRIP_ASSUME_TAC, part, part2, given, given2, part5, part6, given3, given4, fold, fact, fact2, hyp2, first, second;
  ring_irreducible R p [result] by MATCH_MP_TAC (TAUT `(~p ==> F) ==> p`), sufficient;
qed by SUBS, definition, result;
|miz}));;

(* Combined Rabin's Test *)
let RABIN_IRREDUCIBILITY_TEST = Miz3_inline.prove
 (`!f:A ring p n.
   field f /\ FINITE(ring_carrier f) /\
   p IN ring_carrier(poly_ring f (:1)) /\
   ~(p = ring_0(poly_ring f (:1))) /\
   ~(ring_unit (poly_ring f (:1)) p) /\
   poly_deg f p = n /\ ~(n = 0)
   ==> (ring_irreducible (poly_ring f (:1)) p <=>
        ring_divides (poly_ring f (:1)) p
          (ring_sub (poly_ring f (:1))
             (ring_pow (poly_ring f (:1)) (poly_var f one)
                       (CARD(ring_carrier f) EXP n))
             (poly_var f one)) /\
        !q. prime q /\ q divides n
            ==> ring_coprime (poly_ring f (:1))
                  (p, ring_sub (poly_ring f (:1))
                        (ring_pow (poly_ring f (:1)) (poly_var f one)
                                  (CARD(ring_carrier f) EXP (n DIV q)))
                        (poly_var f one)))`,
  ("@binding:Library/rabin_test.ml:1131:4:RABIN_IRREDUCIBILITY_TEST:0", {miz|!(f:(A)ring) p n. (field f /\
FINITE (ring_carrier f) /\
p IN ring_carrier (poly_ring f (:1)) /\
~(p = ring_0 (poly_ring f (:1))) /\
~ring_unit (poly_ring f (:1)) p /\
poly_deg f p = n /\
~(n = 0)
==> (ring_irreducible (poly_ring f (:1)) p <=>
     ring_divides (poly_ring f (:1)) p
     (ring_sub (poly_ring f (:1))
      (ring_pow (poly_ring f (:1)) (poly_var f one)
      (CARD (ring_carrier f) EXP n))
     (poly_var f one)) /\
     (forall q.
          prime q /\ q divides n
          ==> ring_coprime (poly_ring f (:1))
              (p,
               ring_sub (poly_ring f (:1))
               (ring_pow (poly_ring f (:1)) (poly_var f one)
               (CARD (ring_carrier f) EXP (n DIV q)))
               (poly_var f one)))))
proof
  let f be (A)ring;
  let p be (1->num)->A;
  let n be num;
  assume field f /\
  FINITE (ring_carrier f) /\
  p IN ring_carrier (poly_ring f (:1)) /\
  ~(p = ring_0 (poly_ring f (:1))) /\
  ~ring_unit (poly_ring f (:1)) p /\
  poly_deg f p = n /\
  ~(n = 0) [hyp];
  now [forward]
    assume ring_irreducible (poly_ring f (:1)) p [hyp2];
    thus ring_divides (poly_ring f (:1)) p
    (ring_sub (poly_ring f (:1))
     (ring_pow (poly_ring f (:1)) (poly_var f one)
     (CARD (ring_carrier f) EXP n))
    (poly_var f one)) /\
    (forall q.
         prime q /\ q divides n
         ==> ring_coprime (poly_ring f (:1))
             (p,
              ring_sub (poly_ring f (:1))
              (ring_pow (poly_ring f (:1)) (poly_var f one)
              (CARD (ring_carrier f) EXP (n DIV q)))
              (poly_var f one)))
    proof
      (field f /\
       FINITE (ring_carrier f) /\
       p IN ring_carrier (poly_ring f (:1)) /\
       poly_deg f p = n /\
       ~(n = 0) /\
       ring_irreducible (poly_ring f (:1)) p
       ==> ring_divides (poly_ring f (:1)) p
           (ring_sub (poly_ring f (:1))
            (ring_pow (poly_ring f (:1)) (poly_var f one)
            (CARD (ring_carrier f) EXP n))
           (poly_var f one)) /\
           (forall q.
                prime q /\ q divides n
                ==> ring_coprime (poly_ring f (:1))
                    (p,
                     ring_sub (poly_ring f (:1))
                     (ring_pow (poly_ring f (:1)) (poly_var f one)
                     (CARD (ring_carrier f) EXP (n DIV q)))
                     (poly_var f one))))
      ==> ring_divides (poly_ring f (:1)) p
          (ring_sub (poly_ring f (:1))
           (ring_pow (poly_ring f (:1)) (poly_var f one)
           (CARD (ring_carrier f) EXP n))
          (poly_var f one)) /\
          (forall q.
               prime q /\ q divides n
               ==> ring_coprime (poly_ring f (:1))
                   (p,
                    ring_sub (poly_ring f (:1))
                    (ring_pow (poly_ring f (:1)) (poly_var f one)
                    (CARD (ring_carrier f) EXP (n DIV q)))
                    (poly_var f one))) [sufficient] by ASM_REWRITE_TAC [], hyp, hyp2;
    qed by MP_TAC
      (ISPECL
         [`f:A ring`; `p:(1->num)->A`; `n:num`]
         RABIN_IRREDUCIBILITY_NECESSARY), hyp, hyp2, sufficient;
  end;
  now [backward]
    assume ring_divides (poly_ring f (:1)) p
    (ring_sub (poly_ring f (:1))
     (ring_pow (poly_ring f (:1)) (poly_var f one)
     (CARD (ring_carrier f) EXP n))
    (poly_var f one)) /\
    (forall q.
         prime q /\ q divides n
         ==> ring_coprime (poly_ring f (:1))
             (p,
              ring_sub (poly_ring f (:1))
              (ring_pow (poly_ring f (:1)) (poly_var f one)
              (CARD (ring_carrier f) EXP (n DIV q)))
              (poly_var f one))) [hyp3];
    thus ring_irreducible (poly_ring f (:1)) p
    proof
      (field f /\
       FINITE (ring_carrier f) /\
       p IN ring_carrier (poly_ring f (:1)) /\
       ~(p = ring_0 (poly_ring f (:1))) /\
       poly_deg f p = n /\
       ~(n = 0) /\
       ring_divides (poly_ring f (:1)) p
       (ring_sub (poly_ring f (:1))
        (ring_pow (poly_ring f (:1)) (poly_var f one)
        (CARD (ring_carrier f) EXP n))
       (poly_var f one)) /\
       (forall q.
            prime q /\ q divides n
            ==> ring_coprime (poly_ring f (:1))
                (p,
                 ring_sub (poly_ring f (:1))
                 (ring_pow (poly_ring f (:1)) (poly_var f one)
                 (CARD (ring_carrier f) EXP (n DIV q)))
                 (poly_var f one)))
       ==> ring_irreducible (poly_ring f (:1)) p)
      ==> ring_irreducible (poly_ring f (:1)) p [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp3;
    qed by MP_TAC
      (ISPECL
         [`f:A ring`; `p:(1->num)->A`; `n:num`]
         RABIN_IRREDUCIBILITY_SUFFICIENT), hyp, hyp3, sufficient2;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

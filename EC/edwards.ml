(* ========================================================================= *)
(* Twisted Edwards curves in general, a * x^2 + y^2 = 1 + d * x^2 * y^2.     *)
(* ========================================================================= *)

needs "EC/misc.ml";;

(* ------------------------------------------------------------------------- *)
(* Basic definitions and naive cardinality bounds.                           *)
(* ------------------------------------------------------------------------- *)

let edwards_point = define
 `edwards_point f (x:A,y) <=>
        x IN ring_carrier f /\ y IN ring_carrier f`;;

let edwards_curve = define
 `edwards_curve(f:A ring,a:A,d:A) (x,y) <=>
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
        ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2)))`;;

let edwards_nonsingular = define
 `edwards_nonsingular (f:A ring,a:A,d:A) <=>
        (?b. b IN ring_carrier f /\ ring_pow f b 2 = a) /\
        (d = ring_0 f \/ ~(?c. c IN ring_carrier f /\ ring_pow f c 2 = d))`;;

let edwards_0 = define
 `edwards_0 (f:A ring,a:A,d:A) = (ring_0 f,ring_1 f)`;;

let edwards_neg = define
 `edwards_neg (f:A ring,a:A,d:A) (x,y:A) = (ring_neg f x,y)`;;

let edwards_add = define
 `edwards_add (f:A ring,a:A,d:A) (x1,y1) (x2,y2) =
   ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
   (ring_add f (ring_1 f)
   (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))),
   ring_div f
   (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
   (ring_sub f (ring_1 f)
   (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))))`;;

let edwards_group = define
 `edwards_group (f:A ring,a:A,d:A) =
        group(edwards_curve(f,a,d),
              edwards_0(f,a,d),
              edwards_neg(f,a,d),
              edwards_add(f,a,d))`;;

let EDWARDS_NONSINGULAR_ALT = Miz3_inline.prove
 (`!f a (d:A).
    field f /\ a IN ring_carrier f /\ d IN ring_carrier f
    ==> (edwards_nonsingular (f,a,d) <=>
        (?b. b IN ring_carrier f /\ ring_pow f b 2 = a) /\
        ~(?c. c IN ring_carrier f /\ ~(c = ring_0 f) /\ ring_pow f c 2 = d))`,
  ("@binding:EC/edwards.ml:50:4:EDWARDS_NONSINGULAR_ALT:0", {miz|!(f:(A)ring) a d. (field f /\ a IN ring_carrier f /\ d IN ring_carrier f
==> (edwards_nonsingular (f,a,d) <=>
     (exists b. b IN ring_carrier f /\ ring_pow f b 2 = a) /\
     ~(exists c.
           c IN ring_carrier f /\ ~(c = ring_0 f) /\ ring_pow f c 2 = d)))
proof
  let f be (A)ring;
  let a d be A;
  assume field f /\ a IN ring_carrier f /\ d IN ring_carrier f [hyp];
  d = ring_0 f \/ ~(exists c. c IN ring_carrier f /\ ring_pow f c 2 = d) <=>
  ~(exists c.
        c IN ring_carrier f /\ ~(c = ring_0 f) /\ ring_pow f c 2 = d) [sufficient2]
  proof
    cases;
    suppose d = ring_0 f [case_hyp];
    qed by (ASM_REWRITE_TAC [] THEN FIELD_TAC), hyp, case_hyp;
    suppose ~(d = ring_0 f) [case_hyp2];
      now [sufficient6]
        let c be A;
        thus c IN ring_carrier f /\ ring_pow f c 2 = d <=>
        c IN ring_carrier f /\ ~(c = ring_0 f) /\ ring_pow f c 2 = d
        proof
          now [forward]
            assume c IN ring_carrier f /\ ring_pow f c 2 = d [hyp2];
            thus c IN ring_carrier f /\ ~(c = ring_0 f) /\ ring_pow f c 2 = d by (ASM_REWRITE_TAC [] THEN FIELD_TAC), hyp, case_hyp2, hyp2;
          end;
          now [backward]
            assume c IN ring_carrier f /\ ~(c = ring_0 f) /\ ring_pow f c 2 = d [hyp3];
            thus c IN ring_carrier f /\ ring_pow f c 2 = d by ASM_REWRITE_TAC [], hyp, case_hyp2, hyp3;
          end;
        qed by EQ_TAC, forward, backward;
      end;
      (\c. c IN ring_carrier f /\ ring_pow f c 2 = d) =
      (\c. c IN ring_carrier f /\ ~(c = ring_0 f) /\ ring_pow f c 2 = d) [sufficient5] by ABS_TAC, hyp, case_hyp2, sufficient6;
      (exists c. c IN ring_carrier f /\ ring_pow f c 2 = d) <=>
      (exists c.
           c IN ring_carrier f /\ ~(c = ring_0 f) /\ ring_pow f c 2 = d) [sufficient4] by AP_TERM_TAC, sufficient5;
      ~(exists c. c IN ring_carrier f /\ ring_pow f c 2 = d) <=>
      ~(exists c.
            c IN ring_carrier f /\ ~(c = ring_0 f) /\ ring_pow f c 2 = d) [sufficient3] by AP_TERM_TAC, sufficient4;
    qed by ASM_REWRITE_TAC [], hyp, case_hyp2, sufficient3;
  end;
  (exists b. b IN ring_carrier f /\ ring_pow f b 2 = a) /\
  (d = ring_0 f \/
   ~(exists c. c IN ring_carrier f /\ ring_pow f c 2 = d)) <=>
  (exists b. b IN ring_carrier f /\ ring_pow f b 2 = a) /\
  ~(exists c.
        c IN ring_carrier f /\ ~(c = ring_0 f) /\ ring_pow f c 2 = d) [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [edwards_nonsingular], sufficient;
|miz}));;

let FINITE_EDWARDS_CURVE = Miz3_inline.prove
 (`!f a d:A. field f /\ FINITE(ring_carrier f)
             ==> FINITE(edwards_curve(f,a,d))`,
  ("@binding:EC/edwards.ml:61:4:FINITE_EDWARDS_CURVE:0", {miz|!(f:(A)ring) a d. (field f /\ FINITE (ring_carrier f) ==> FINITE (edwards_curve (f,a,d)))
proof
  let f be (A)ring;
  let a d be A;
  assume field f /\ FINITE (ring_carrier f) [hyp];
  exists t. FINITE t /\ edwards_curve (f,a,d) SUBSET t [sufficient]
  proof
    take {x,y | x IN ring_carrier f /\ y IN ring_carrier f};
    edwards_curve (f,a,d) SUBSET
    {x,y | x IN ring_carrier f /\ y IN ring_carrier f} [sufficient2] by (REWRITE_TAC [edwards_curve; SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN SIMP_TAC [edwards_curve; IN]), hyp;
  qed by ASM_SIMP_TAC [FINITE_PRODUCT], hyp, sufficient2;
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let CARD_BOUND_EDWARDS_CURVE = Miz3_inline.prove
 (`!f a d:A. field f /\ FINITE(ring_carrier f) /\
             a IN ring_carrier f /\ d IN ring_carrier f /\
             edwards_nonsingular(f,a,d)
             ==> CARD(edwards_curve(f,a,d)) <= 2 * CARD(ring_carrier f)`,
  ("@binding:EC/edwards.ml:71:4:CARD_BOUND_EDWARDS_CURVE:0", {miz|!(f:(A)ring) a d. (field f /\
FINITE (ring_carrier f) /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d)
==> CARD (edwards_curve (f,a,d)) <= 2 * CARD (ring_carrier f))
proof
  let f be (A)ring;
  let a d be A;
  assume field f /\
  FINITE (ring_carrier f) /\
  a IN ring_carrier f /\
  d IN ring_carrier f /\
  edwards_nonsingular (f,a,d) [hyp];
  field f [part] by MESON_TAC, hyp;
  FINITE (ring_carrier f) [part2] by MESON_TAC, hyp;
  a IN ring_carrier f [part3] by MESON_TAC, hyp;
  d IN ring_carrier f [part4] by MESON_TAC, hyp;
  edwards_nonsingular (f,a,d) [part5] by MESON_TAC, hyp;
  exists s.
      edwards_curve (f,a,d) SUBSET s /\
      FINITE s /\
      CARD s <= 2 * CARD (ring_carrier f) [sufficient]
  proof
    take {x,y | x IN ring_carrier f /\
           y IN ring_carrier f /\
           ring_pow f y 2 =
           ring_div f
           (ring_sub f (ring_1 f) (ring_mul f a (ring_pow f x 2)))
           (ring_sub f (ring_1 f) (ring_mul f d (ring_pow f x 2)))};
    now [sufficient4]
      let y x be A;
      thus x,y IN edwards_curve (f,a,d)
      ==> x IN ring_carrier f /\
          y IN ring_carrier f /\
          ring_pow f y 2 =
          ring_div f (ring_sub f (ring_1 f) (ring_mul f a (ring_pow f x 2)))
          (ring_sub f (ring_1 f) (ring_mul f d (ring_pow f x 2)))
      proof
        x IN ring_carrier f /\
        y IN ring_carrier f /\
        ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
        ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2)))
        ==> x IN ring_carrier f /\
            y IN ring_carrier f /\
            ring_pow f y 2 =
            ring_div f (ring_sub f (ring_1 f) (ring_mul f a (ring_pow f x 2)))
            (ring_sub f (ring_1 f) (ring_mul f d (ring_pow f x 2))) [sufficient6]
        proof
          assume x IN ring_carrier f /\
          y IN ring_carrier f /\
          ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
          ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2))) [hyp2];
          x IN ring_carrier f [part6] by MESON_TAC, hyp2;
          y IN ring_carrier f [part7] by MESON_TAC, hyp2;
          ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
          ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2))) [part8] by MESON_TAC, hyp2;
          d = ring_0 f \/
          ~(ring_inv f x IN ring_carrier f /\ ring_pow f (ring_inv f x) 2 = d)
          ==> ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
              ring_add f (ring_1 f)
              (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2)))
          ==> ring_pow f y 2 =
              ring_div f (ring_sub f (ring_1 f) (ring_mul f a (ring_pow f x 2)))
              (ring_sub f (ring_1 f) (ring_mul f d (ring_pow f x 2))) [sufficient11] by (ASM_SIMP_TAC [RING_INV] THEN FIELD_TAC), part, part2, part3, part4, part6, part7;
          (exists b. b IN ring_carrier f /\ ring_pow f b 2 = a) /\
          (forall c.
               d = ring_0 f \/ ~(c IN ring_carrier f /\ ring_pow f c 2 = d))
          ==> ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
              ring_add f (ring_1 f)
              (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2)))
          ==> ring_pow f y 2 =
              ring_div f (ring_sub f (ring_1 f) (ring_mul f a (ring_pow f x 2)))
              (ring_sub f (ring_1 f) (ring_mul f d (ring_pow f x 2))) [sufficient10] by DISCH_THEN ((o) ((o) MP_TAC (SPEC `ring_inv f x:A`)) CONJUNCT2), part, part2, part3, part4, part6, part7, sufficient11;
          (exists b. b IN ring_carrier f /\ ring_pow f b 2 = a) /\
          (d = ring_0 f \/
           ~(exists c. c IN ring_carrier f /\ ring_pow f c 2 = d))
          ==> ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
              ring_add f (ring_1 f)
              (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2)))
          ==> ring_pow f y 2 =
              ring_div f (ring_sub f (ring_1 f) (ring_mul f a (ring_pow f x 2)))
              (ring_sub f (ring_1 f) (ring_mul f d (ring_pow f x 2))) [sufficient9] by REWRITE_TAC [NOT_EXISTS_THM; RIGHT_OR_FORALL_THM], sufficient10;
          ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
          ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2)))
          ==> ring_pow f y 2 =
              ring_div f (ring_sub f (ring_1 f) (ring_mul f a (ring_pow f x 2)))
              (ring_sub f (ring_1 f) (ring_mul f d (ring_pow f x 2))) [sufficient8] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [edwards_nonsingular])), part, part2, part3, part4, part5, part6, part7, sufficient9;
          ring_pow f y 2 =
          ring_div f (ring_sub f (ring_1 f) (ring_mul f a (ring_pow f x 2)))
          (ring_sub f (ring_1 f) (ring_mul f d (ring_pow f x 2))) [sufficient7] by MATCH_MP_TAC, sufficient8, part8;
        qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, sufficient7;
        edwards_curve (f,a,d) (x,y)
        ==> x IN ring_carrier f /\
            y IN ring_carrier f /\
            ring_pow f y 2 =
            ring_div f (ring_sub f (ring_1 f) (ring_mul f a (ring_pow f x 2)))
            (ring_sub f (ring_1 f) (ring_mul f d (ring_pow f x 2))) [sufficient5] by REWRITE_TAC [edwards_curve], sufficient6;
      qed by GEN_REWRITE_TAC LAND_CONV [IN], part, part2, part3, part4, part5, sufficient5;
    end;
    forall p1 p2.
        p1,p2 IN edwards_curve (f,a,d)
        ==> p1 IN ring_carrier f /\
            p2 IN ring_carrier f /\
            ring_pow f p2 2 =
            ring_div f
            (ring_sub f (ring_1 f) (ring_mul f a (ring_pow f p1 2)))
            (ring_sub f (ring_1 f) (ring_mul f d (ring_pow f p1 2))) [sufficient3] by MAP_EVERY X_GEN_TAC [`x:A`; `y:A`], part, part2, part3, part4, part5, sufficient4;
    edwards_curve (f,a,d) SUBSET
    {x,y | x IN ring_carrier f /\
           y IN ring_carrier f /\
           ring_pow f y 2 =
           ring_div f
           (ring_sub f (ring_1 f) (ring_mul f a (ring_pow f x 2)))
           (ring_sub f (ring_1 f) (ring_mul f d (ring_pow f x 2)))} [sufficient2] by REWRITE_TAC [SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM], sufficient3;
  qed by ASM_SIMP_TAC [FINITE_QUADRATIC_CURVE; FIELD_IMP_INTEGRAL_DOMAIN], part, part2, part3, part4, part5, sufficient2;
qed by MATCH_MP_TAC
  (MESON [FINITE_SUBSET; CARD_SUBSET; LE_TRANS]
     `!s. t SUBSET s /\ FINITE s /\ CARD s <= n ==> CARD t <= n`), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proof of the group properties by algebraic brute force. We do use a bit   *)
(* more delicacy than calling FIELD_TAC in order to avoid assuming anything  *)
(* about the characteristic of the field.                                    *)
(* ------------------------------------------------------------------------- *)

let EDWARDS_NONSINGULAR_DENOMINATORS = Miz3_inline.prove
 (`!f a (d:A) x1 y1 x2 y2.
        field f /\ a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular(f,a,d) /\
        edwards_curve(f,a,d) (x1,y1) /\ edwards_curve(f,a,d) (x2,y2)
        ==> ~(ring_add f (ring_1 f)
              (ring_mul f d
                 (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
              ring_0 f) /\
            ~(ring_sub f (ring_1 f)
              (ring_mul f d
                 (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
              ring_0 f)`,
  ("@binding:EC/edwards.ml:102:4:EDWARDS_NONSINGULAR_DENOMINATORS:0", {miz|!(f:(A)ring) a d x1 y1 x2 y2. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d) /\
edwards_curve (f,a,d) (x1,y1) /\
edwards_curve (f,a,d) (x2,y2)
==> ~(ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
      ring_0 f) /\
    ~(ring_sub f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
      ring_0 f))
proof
  let f be (A)ring;
  let a d x1 y1 x2 y2 be A;
  field f /\
  a IN ring_carrier f /\
  d IN ring_carrier f /\
  edwards_nonsingular (f,a,d) /\
  (x1 IN ring_carrier f /\
   y1 IN ring_carrier f /\
   ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
   ring_add f (ring_1 f)
   (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2)))) /\
  x2 IN ring_carrier f /\
  y2 IN ring_carrier f /\
  ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
  ring_add f (ring_1 f)
  (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2)))
  ==> ~(ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
        ring_0 f \/
        ring_sub f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
        ring_0 f) [sufficient]
  proof
    assume field f /\
    a IN ring_carrier f /\
    d IN ring_carrier f /\
    edwards_nonsingular (f,a,d) /\
    (x1 IN ring_carrier f /\
     y1 IN ring_carrier f /\
     ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
     ring_add f (ring_1 f)
     (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2)))) /\
    x2 IN ring_carrier f /\
    y2 IN ring_carrier f /\
    ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
    ring_add f (ring_1 f)
    (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) [hyp];
    field f [part] by MESON_TAC, hyp;
    a IN ring_carrier f [part2] by MESON_TAC, hyp;
    d IN ring_carrier f [part3] by MESON_TAC, hyp;
    edwards_nonsingular (f,a,d) [part4] by MESON_TAC, hyp;
    x1 IN ring_carrier f [part5] by MESON_TAC, hyp;
    y1 IN ring_carrier f [part6] by MESON_TAC, hyp;
    ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
    ring_add f (ring_1 f)
    (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2))) [part7] by MESON_TAC, hyp;
    x2 IN ring_carrier f [part8] by MESON_TAC, hyp;
    y2 IN ring_carrier f [part9] by MESON_TAC, hyp;
    ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
    ring_add f (ring_1 f)
    (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) [part10] by MESON_TAC, hyp;
    now [sufficient2]
      assume ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
      ring_0 f \/
      ring_sub f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
      ring_0 f [hyp2];
      thus false
      proof
        now [sufficient6]
          let e be A;
          thus e IN ring_carrier f /\ ring_pow f e 2 = a
          ==> (exists c.
                   c IN ring_carrier f /\ ~(c = ring_0 f) /\ ring_pow f c 2 = d)
          proof
            now [sufficient7]
              assume ring_pow f e 2 IN ring_carrier f [hyp3];
              assume ring_add f (ring_mul f (ring_pow f e 2) (ring_pow f x1 2))
              (ring_pow f y1 2) =
              ring_add f (ring_1 f)
              (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2))) [hyp4];
              assume ring_add f (ring_mul f (ring_pow f e 2) (ring_pow f x2 2))
              (ring_pow f y2 2) =
              ring_add f (ring_1 f)
              (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) [hyp5];
              assume e IN ring_carrier f [hyp6];
              thus exists c. c IN ring_carrier f /\ ~(c = ring_0 f) /\ ring_pow f c 2 = d
              proof
                exists a b.
                    a IN ring_carrier f /\ ~(a = ring_0 f) /\ ring_pow f a 2 = d \/
                    b IN ring_carrier f /\ ~(b = ring_0 f) /\ ring_pow f b 2 = d [sufficient8]
                proof
                  take ring_inv f (ring_mul f x1 y2);
                  take ring_inv f (ring_mul f e (ring_mul f x1 x2));
                qed by (ASM_SIMP_TAC [RING_INV; RING_MUL] THEN FIELD_TAC), part, hyp3, part3, part5, part6, hyp4, part8, part9, hyp5, hyp2, hyp6;
              qed by MATCH_MP_TAC (MESON [] `!a b. P a \/ P b ==> ?x. P x`), sufficient8;
            end;
          qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) SUBST_ALL_TAC SYM)), part, part2, part3, part5, part6, part7, part8, part9, part10, hyp2, sufficient7;
        end;
        forall b.
            b IN ring_carrier f /\ ring_pow f b 2 = a
            ==> (exists c.
                     c IN ring_carrier f /\
                     ~(c = ring_0 f) /\
                     ring_pow f c 2 = d) [sufficient5] by X_GEN_TAC `e:A`, part, part2, part3, part5, part6, part7, part8, part9, part10, hyp2, sufficient6;
        ~((exists b. b IN ring_carrier f /\ ring_pow f b 2 = a) /\
          ~(exists c.
                c IN ring_carrier f /\ ~(c = ring_0 f) /\ ring_pow f c 2 = d)) [sufficient4] by REWRITE_TAC
          [TAUT `~(p /\ ~q) <=> p ==> q`; LEFT_IMP_EXISTS_THM], sufficient5;
        edwards_nonsingular (f,a,d) ==> false [sufficient3] by ASM_SIMP_TAC [EDWARDS_NONSINGULAR_ALT], part, part2, part3, part5, part6, part7, part8, part9, part10, hyp2, sufficient4;
      qed by MATCH_MP_TAC, sufficient3, part4;
    end;
  qed by DISCH_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient2;
qed by REWRITE_TAC [edwards_curve; GSYM DE_MORGAN_THM], sufficient;
|miz}));;

let EDWARDS_NONSINGULAR_DENOMINATORS_POINTS =
  (Miz3_inline.theorem "@binding:EC/edwards.ml:127:4:EDWARDS_NONSINGULAR_DENOMINATORS_POINTS:0" {miz|!(f :(A)ring) a d z z'.
    field (f :(A)ring) /\
    a IN ring_carrier (f :(A)ring) /\
    d IN ring_carrier (f :(A)ring) /\
    edwards_nonsingular ((f :(A)ring),a,d) /\
    edwards_curve ((f :(A)ring),a,d) (FST z,SND z) /\
    edwards_curve ((f :(A)ring),a,d) (FST z',SND z')
    ==> ~(ring_add (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring) (FST z)
          (ring_mul (f :(A)ring) (SND z)
          (ring_mul (f :(A)ring) (FST z') (SND z'))))) =
          ring_0 (f :(A)ring)) /\
        ~(ring_sub (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring) (FST z)
          (ring_mul (f :(A)ring) (SND z)
          (ring_mul (f :(A)ring) (FST z') (SND z'))))) =
          ring_0 (f :(A)ring)) [1] by ACCEPT_TAC (GEN_REWRITE_RULE (funpow 4 BINDER_CONV) [FORALL_UNPAIR_THM]
  (GEN_REWRITE_RULE (funpow 3 BINDER_CONV) [FORALL_UNPAIR_THM]
     EDWARDS_NONSINGULAR_DENOMINATORS));
|miz});;

let EDWARDS_CURVE_IMP_POINT = Miz3_inline.prove
 (`!f a d p. edwards_curve(f,a,d) p ==> edwards_point f p`,
  ("@binding:EC/edwards.ml:132:4:EDWARDS_CURVE_IMP_POINT:0", {miz|!(f:(?507628)ring) a d p. (edwards_curve (f,a,d) p ==> edwards_point f p) by (REWRITE_TAC [FORALL_PAIR_THM] THEN SIMP_TAC [edwards_curve; edwards_point]);
|miz}));;

let EDWARDS_POINT_NEG = Miz3_inline.prove
 (`!(f:A ring) a d p.
        edwards_point f p
        ==> edwards_point f (edwards_neg (f,a,d) p)`,
  ("@binding:EC/edwards.ml:136:4:EDWARDS_POINT_NEG:0", {miz|!(f:(A)ring) a d p. (edwards_point f p ==> edwards_point f (edwards_neg (f,a,d) p)) by (REWRITE_TAC [FORALL_PAIR_THM] THEN SIMP_TAC [edwards_neg; edwards_point; RING_NEG]);
|miz}));;

let EDWARDS_POINT_ADD = Miz3_inline.prove
 (`!(f:A ring) a d p q.
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_point f p /\ edwards_point f q
        ==> edwards_point f (edwards_add (f,a,d) p q)`,
  ("@binding:EC/edwards.ml:143:4:EDWARDS_POINT_ADD:0", {miz|!(f:(A)ring) a d p q. (a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_point f p /\
edwards_point f q
==> edwards_point f (edwards_add (f,a,d) p q))
proof
  now [first]
    let a d p1 p2 p1' p2' be A;
    let f be (A)ring;
    assume a IN ring_carrier f [hyp];
    assume d IN ring_carrier f [hyp2];
    assume p1 IN ring_carrier f [hyp3];
    assume p2 IN ring_carrier f [hyp4];
    assume p1' IN ring_carrier f [hyp5];
    assume p2' IN ring_carrier f [hyp6];
    thus ring_div f (ring_add f (ring_mul f p1 p2') (ring_mul f p2 p1'))
    (ring_add f (ring_1 f)
    (ring_mul f d (ring_mul f p1 (ring_mul f p2 (ring_mul f p1' p2'))))) IN
    ring_carrier f by RING_CARRIER_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
  end;
  now [second]
    let a d p1 p2 p1' p2' be A;
    let f be (A)ring;
    assume a IN ring_carrier f [hyp7];
    assume d IN ring_carrier f [hyp8];
    assume p1 IN ring_carrier f [hyp9];
    assume p2 IN ring_carrier f [hyp10];
    assume p1' IN ring_carrier f [hyp11];
    assume p2' IN ring_carrier f [hyp12];
    thus ring_div f
    (ring_sub f (ring_mul f p2 p2') (ring_mul f a (ring_mul f p1 p1')))
    (ring_sub f (ring_1 f)
    (ring_mul f d (ring_mul f p1 (ring_mul f p2 (ring_mul f p1' p2'))))) IN
    ring_carrier f by RING_CARRIER_TAC, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12;
  end;
  forall f (a :A) d p1 p2 p1' p2'.
      (a :A) IN ring_carrier f /\
      d IN ring_carrier f /\
      (p1 IN ring_carrier f /\ p2 IN ring_carrier f) /\
      p1' IN ring_carrier f /\
      p2' IN ring_carrier f
      ==> ring_div f (ring_add f (ring_mul f p1 p2') (ring_mul f p2 p1'))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f p1 (ring_mul f p2 (ring_mul f p1' p2'))))) IN
          ring_carrier f /\
          ring_div f
          (ring_sub f (ring_mul f p2 p2')
          (ring_mul f (a :A) (ring_mul f p1 p1')))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f p1 (ring_mul f p2 (ring_mul f p1' p2'))))) IN
          ring_carrier f [sufficient2] by REPEAT STRIP_TAC, first, second;
  forall f (a :A) d p1 p2 p1' p2'.
      (a :A) IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_point f (p1,p2) /\
      edwards_point f (p1',p2')
      ==> edwards_point f (edwards_add (f,(a :A),d) (p1,p2) (p1',p2')) [sufficient] by SIMP_TAC [edwards_add; edwards_point; LET_DEF; LET_END_DEF], sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM], sufficient;
|miz}));;

let EDWARDS_CURVE_0 = Miz3_inline.prove
 (`!f a d:A.
        a IN ring_carrier f /\ d IN ring_carrier f
        ==> edwards_curve(f,a,d) (edwards_0(f,a,d))`,
  ("@binding:EC/edwards.ml:154:4:EDWARDS_CURVE_0:0", {miz|!(f:(A)ring) a d. (a IN ring_carrier f /\ d IN ring_carrier f
==> edwards_curve (f,a,d) (edwards_0 (f,a,d)))
proof
  now [branch]
    let d a be A;
    let f be (A)ring;
    assume a IN ring_carrier f [hyp];
    assume d IN ring_carrier f [hyp2];
    thus ring_0 f IN ring_carrier f by TRY RING_CARRIER_TAC, hyp, hyp2;
  end;
  now [branch2]
    let d a be A;
    let f be (A)ring;
    assume a IN ring_carrier f [hyp3];
    assume d IN ring_carrier f [hyp4];
    thus ring_1 f IN ring_carrier f by TRY RING_CARRIER_TAC, hyp3, hyp4;
  end;
  now [branch3]
    let a d be A;
    let f be (A)ring;
    assume a IN ring_carrier f [hyp5];
    assume d IN ring_carrier f [hyp6];
    thus ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2))
    (ring_pow f (ring_1 f) 2) =
    ring_add f (ring_1 f)
    (ring_mul f d
    (ring_mul f (ring_pow f (ring_0 f) 2) (ring_pow f (ring_1 f) 2))) by RING_TAC, hyp5, hyp6;
  end;
  forall f (a :A) d.
      (a :A) IN ring_carrier f /\ d IN ring_carrier f
      ==> ring_0 f IN ring_carrier f /\
          ring_1 f IN ring_carrier f /\
          ring_add f (ring_mul f (a :A) (ring_pow f (ring_0 f) 2))
          (ring_pow f (ring_1 f) 2) =
          ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_pow f (ring_0 f) 2)
          (ring_pow f (ring_1 f) 2))) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3;
qed by REWRITE_TAC [edwards_curve; edwards_0], sufficient;
|miz}));;

let EDWARDS_CURVE_NEG = Miz3_inline.prove
 (`!f a (d:A) p.
        integral_domain f /\ a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_curve(f,a,d) p
        ==> edwards_curve(f,a,d) (edwards_neg (f,a,d) p)`,
  ("@binding:EC/edwards.ml:161:4:EDWARDS_CURVE_NEG:0", {miz|!(f:(A)ring) a d p. (integral_domain f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_curve (f,a,d) p
==> edwards_curve (f,a,d) (edwards_neg (f,a,d) p))
proof
  forall (f :(A)ring) a d p1 p2.
      integral_domain (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      ring_add (f :(A)ring)
      (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
      (ring_pow (f :(A)ring) p2 2) =
      ring_add (f :(A)ring) (ring_1 (f :(A)ring))
      (ring_mul (f :(A)ring) d
      (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1 2)
      (ring_pow (f :(A)ring) p2 2)))
      ==> ring_add (f :(A)ring)
          (ring_mul (f :(A)ring) a
          (ring_pow (f :(A)ring) (ring_neg (f :(A)ring) p1) 2))
          (ring_pow (f :(A)ring) p2 2) =
          ring_add (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring)
           (ring_pow (f :(A)ring) (ring_neg (f :(A)ring) p1) 2)
          (ring_pow (f :(A)ring) p2 2))) [sufficient]
  proof
    let f be (A)ring;
    let a d p1 p2 be A;
  qed by CONV_TAC INTEGRAL_DOMAIN_RULE;
qed by SIMP_TAC [FORALL_PAIR_THM; RING_NEG; edwards_curve; edwards_neg], sufficient;
|miz}));;

let EDWARDS_CURVE_ADD = Miz3_inline.prove
 (`!f a (d:A) p q.
        field f /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular (f,a,d) /\
        edwards_curve(f,a,d) p /\ edwards_curve(f,a,d) q
        ==> edwards_curve(f,a,d) (edwards_add (f,a,d) p q)`,
  ("@binding:EC/edwards.ml:169:4:EDWARDS_CURVE_ADD:0", {miz|!(f:(A)ring) a d p q. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d) /\
edwards_curve (f,a,d) p /\
edwards_curve (f,a,d) q
==> edwards_curve (f,a,d) (edwards_add (f,a,d) p q))
proof
  now [sufficient2]
    let a d x1 y1 x2 y2 be A;
    let f be (A)ring;
    thus field f /\
    a IN ring_carrier f /\
    d IN ring_carrier f /\
    edwards_nonsingular (f,a,d) /\
    (x1 IN ring_carrier f /\
     y1 IN ring_carrier f /\
     ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
     ring_add f (ring_1 f)
     (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2)))) /\
    x2 IN ring_carrier f /\
    y2 IN ring_carrier f /\
    ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
    ring_add f (ring_1 f)
    (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2)))
    ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
        (ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
        ring_carrier f /\
        ring_div f
        (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
        (ring_sub f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
        ring_carrier f /\
        ring_add f
        (ring_mul f a
        (ring_pow f
         (ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
         (ring_add f (ring_1 f)
         (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
        2))
        (ring_pow f
         (ring_div f
          (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
         (ring_sub f (ring_1 f)
         (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
        2) =
        ring_add f (ring_1 f)
        (ring_mul f d
        (ring_mul f
         (ring_pow f
          (ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
         2)
        (ring_pow f
         (ring_div f
          (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
         (ring_sub f (ring_1 f)
         (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
        2)))
    proof
      assume field f /\
      a IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_nonsingular (f,a,d) /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
       ring_add f (ring_1 f)
       (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2)))) /\
      x2 IN ring_carrier f /\
      y2 IN ring_carrier f /\
      ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
      ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) [hyp];
      field f [part] by MESON_TAC, hyp;
      a IN ring_carrier f [part2] by MESON_TAC, hyp;
      d IN ring_carrier f [part3] by MESON_TAC, hyp;
      edwards_nonsingular (f,a,d) [part4] by MESON_TAC, hyp;
      x1 IN ring_carrier f [part5] by MESON_TAC, hyp;
      y1 IN ring_carrier f [part6] by MESON_TAC, hyp;
      ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
      ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2))) [part7] by MESON_TAC, hyp;
      x2 IN ring_carrier f [part8] by MESON_TAC, hyp;
      y2 IN ring_carrier f [part9] by MESON_TAC, hyp;
      ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
      ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) [part10] by MESON_TAC, hyp;
      now [branch]
        assume ~(ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f) [hyp2];
        assume ~(ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f) [hyp3];
        thus ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
        (ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
        ring_carrier f by TRY RING_CARRIER_TAC, part, part2, part3, part5, part6, part7, part8, part9, part10, hyp2, hyp3;
      end;
      now [branch2]
        assume ~(ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f) [hyp4];
        assume ~(ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f) [hyp5];
        thus ring_div f
        (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
        (ring_sub f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
        ring_carrier f by TRY RING_CARRIER_TAC, part, part2, part3, part5, part6, part7, part8, part9, part10, hyp4, hyp5;
      end;
      now [branch3]
        assume ~(ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f) [hyp6];
        assume ~(ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f) [hyp7];
        thus ring_add f
        (ring_mul f a
        (ring_pow f
         (ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
         (ring_add f (ring_1 f)
         (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
        2))
        (ring_pow f
         (ring_div f
          (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
         (ring_sub f (ring_1 f)
         (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
        2) =
        ring_add f (ring_1 f)
        (ring_mul f d
        (ring_mul f
         (ring_pow f
          (ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
         2)
        (ring_pow f
         (ring_div f
          (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
         (ring_sub f (ring_1 f)
         (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
        2))) by (RING_PULL_DIV_TAC THEN RING_TAC), part, part2, part3, part5, part6, part7, part8, part9, part10, hyp6, hyp7;
      end;
      ~(ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
        ring_0 f) /\
      ~(ring_sub f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
        ring_0 f)
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_add f
          (ring_mul f a
          (ring_pow f
           (ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
           (ring_add f (ring_1 f)
           (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          2))
          (ring_pow f
           (ring_div f
            (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
           (ring_sub f (ring_1 f)
           (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          2) =
          ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f
           (ring_pow f
            (ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
           2)
          (ring_pow f
           (ring_div f
            (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
           (ring_sub f (ring_1 f)
           (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          2))) [sufficient5] by REPEAT STRIP_TAC, part, part2, part3, part5, part6, part7, part8, part9, part10, branch, branch2, branch3;
      ~(ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
        ring_0 f) /\
      ~(ring_sub f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
        ring_0 f)
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_add f
          (ring_mul f a
          (ring_pow f
           (ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
           (ring_add f (ring_1 f)
           (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          2))
          (ring_pow f
           (ring_div f
            (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
           (ring_sub f (ring_1 f)
           (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          2) =
          ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f
           (ring_pow f
            (ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
           2)
          (ring_pow f
           (ring_div f
            (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
           (ring_sub f (ring_1 f)
           (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          2))) [sufficient4] by FIRST_X_ASSUM ((o) (K ALL_TAC) (GEN_REWRITE_RULE I [edwards_nonsingular])), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient5;
      (field f /\
       a IN ring_carrier f /\
       d IN ring_carrier f /\
       edwards_nonsingular (f,a,d) /\
       edwards_curve (f,a,d) (x1,y1) /\
       edwards_curve (f,a,d) (x2,y2)
       ==> ~(ring_add f (ring_1 f)
             (ring_mul f d
             (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
             ring_0 f) /\
           ~(ring_sub f (ring_1 f)
             (ring_mul f d
             (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
             ring_0 f))
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_add f
          (ring_mul f a
          (ring_pow f
           (ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
           (ring_add f (ring_1 f)
           (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          2))
          (ring_pow f
           (ring_div f
            (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
           (ring_sub f (ring_1 f)
           (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          2) =
          ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f
           (ring_pow f
            (ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
           2)
          (ring_pow f
           (ring_div f
            (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
           (ring_sub f (ring_1 f)
           (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          2))) [sufficient3] by ASM_REWRITE_TAC [edwards_curve], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient4;
    qed by MP_TAC
      (SPECL
         [`f:A ring`;
         `a:A`;
         `d:A`;
         `x1:A`;
         `y1:A`;
         `x2:A`;
         `y2:A`] EDWARDS_NONSINGULAR_DENOMINATORS), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient3;
  end;
  forall (f :(A)ring) a d p1 p2 p1' p2'.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      edwards_nonsingular ((f :(A)ring),a,d) /\
      (p1 IN ring_carrier (f :(A)ring) /\
       p2 IN ring_carrier (f :(A)ring) /\
       ring_add (f :(A)ring)
       (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
       (ring_pow (f :(A)ring) p2 2) =
       ring_add (f :(A)ring) (ring_1 (f :(A)ring))
       (ring_mul (f :(A)ring) d
       (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1 2)
       (ring_pow (f :(A)ring) p2 2)))) /\
      p1' IN ring_carrier (f :(A)ring) /\
      p2' IN ring_carrier (f :(A)ring) /\
      ring_add (f :(A)ring)
      (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1' 2))
      (ring_pow (f :(A)ring) p2' 2) =
      ring_add (f :(A)ring) (ring_1 (f :(A)ring))
      (ring_mul (f :(A)ring) d
      (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1' 2)
      (ring_pow (f :(A)ring) p2' 2)))
      ==> ring_div (f :(A)ring)
          (ring_add (f :(A)ring) (ring_mul (f :(A)ring) p1 p2')
          (ring_mul (f :(A)ring) p2 p1'))
          (ring_add (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring) p1
          (ring_mul (f :(A)ring) p2 (ring_mul (f :(A)ring) p1' p2'))))) IN
          ring_carrier (f :(A)ring) /\
          ring_div (f :(A)ring)
          (ring_sub (f :(A)ring) (ring_mul (f :(A)ring) p2 p2')
          (ring_mul (f :(A)ring) a (ring_mul (f :(A)ring) p1 p1')))
          (ring_sub (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring) p1
          (ring_mul (f :(A)ring) p2 (ring_mul (f :(A)ring) p1' p2'))))) IN
          ring_carrier (f :(A)ring) /\
          ring_add (f :(A)ring)
          (ring_mul (f :(A)ring) a
          (ring_pow (f :(A)ring)
           (ring_div (f :(A)ring)
            (ring_add (f :(A)ring) (ring_mul (f :(A)ring) p1 p2')
            (ring_mul (f :(A)ring) p2 p1'))
           (ring_add (f :(A)ring) (ring_1 (f :(A)ring))
           (ring_mul (f :(A)ring) d
           (ring_mul (f :(A)ring) p1
           (ring_mul (f :(A)ring) p2 (ring_mul (f :(A)ring) p1' p2'))))))
          2))
          (ring_pow (f :(A)ring)
           (ring_div (f :(A)ring)
            (ring_sub (f :(A)ring) (ring_mul (f :(A)ring) p2 p2')
            (ring_mul (f :(A)ring) a (ring_mul (f :(A)ring) p1 p1')))
           (ring_sub (f :(A)ring) (ring_1 (f :(A)ring))
           (ring_mul (f :(A)ring) d
           (ring_mul (f :(A)ring) p1
           (ring_mul (f :(A)ring) p2 (ring_mul (f :(A)ring) p1' p2'))))))
          2) =
          ring_add (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring)
           (ring_pow (f :(A)ring)
            (ring_div (f :(A)ring)
             (ring_add (f :(A)ring) (ring_mul (f :(A)ring) p1 p2')
             (ring_mul (f :(A)ring) p2 p1'))
            (ring_add (f :(A)ring) (ring_1 (f :(A)ring))
            (ring_mul (f :(A)ring) d
            (ring_mul (f :(A)ring) p1
            (ring_mul (f :(A)ring) p2 (ring_mul (f :(A)ring) p1' p2'))))))
           2)
          (ring_pow (f :(A)ring)
           (ring_div (f :(A)ring)
            (ring_sub (f :(A)ring) (ring_mul (f :(A)ring) p2 p2')
            (ring_mul (f :(A)ring) a (ring_mul (f :(A)ring) p1 p1')))
           (ring_sub (f :(A)ring) (ring_1 (f :(A)ring))
           (ring_mul (f :(A)ring) d
           (ring_mul (f :(A)ring) p1
           (ring_mul (f :(A)ring) p2 (ring_mul (f :(A)ring) p1' p2'))))))
          2))) [sufficient] by MAP_EVERY X_GEN_TAC
    [`f:A ring`;
    `a:A`;
    `d:A`;
    `x1:A`;
    `y1:A`;
    `x2:A`;
    `y2:A`], sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; edwards_curve; edwards_add; PAIR_EQ], sufficient;
|miz}));;

let EDWARDS_ADD_LID = Miz3_inline.prove
 (`!f a (d:A) p.
        field f /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_curve(f,a,d) p
        ==> edwards_add(f,a,d) (edwards_0 (f,a,d)) p = p`,
  ("@binding:EC/edwards.ml:187:4:EDWARDS_ADD_LID:0", {miz|!(f:(A)ring) a d p. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_curve (f,a,d) p
==> edwards_add (f,a,d) (edwards_0 (f,a,d)) p = p)
proof
  now [first]
    let a d p2 p1 be A;
    let f be (A)ring;
    assume field f [hyp];
    assume a IN ring_carrier f [hyp2];
    assume d IN ring_carrier f [hyp3];
    assume p1 IN ring_carrier f [hyp4];
    assume p2 IN ring_carrier f [hyp5];
    assume ring_add f (ring_mul f a (ring_pow f p1 2)) (ring_pow f p2 2) =
    ring_add f (ring_1 f)
    (ring_mul f d (ring_mul f (ring_pow f p1 2) (ring_pow f p2 2))) [hyp6];
    thus ring_div f
    (ring_add f (ring_mul f (ring_0 f) p2) (ring_mul f (ring_1 f) p1))
    (ring_add f (ring_1 f)
    (ring_mul f d
    (ring_mul f (ring_0 f) (ring_mul f (ring_1 f) (ring_mul f p1 p2))))) =
    p1 by FIELD_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
  end;
  now [second]
    let a d p1 p2 be A;
    let f be (A)ring;
    assume field f [hyp7];
    assume a IN ring_carrier f [hyp8];
    assume d IN ring_carrier f [hyp9];
    assume p1 IN ring_carrier f [hyp10];
    assume p2 IN ring_carrier f [hyp11];
    assume ring_add f (ring_mul f a (ring_pow f p1 2)) (ring_pow f p2 2) =
    ring_add f (ring_1 f)
    (ring_mul f d (ring_mul f (ring_pow f p1 2) (ring_pow f p2 2))) [hyp12];
    thus ring_div f
    (ring_sub f (ring_mul f (ring_1 f) p2)
    (ring_mul f a (ring_mul f (ring_0 f) p1)))
    (ring_sub f (ring_1 f)
    (ring_mul f d
    (ring_mul f (ring_0 f) (ring_mul f (ring_1 f) (ring_mul f p1 p2))))) =
    p2 by FIELD_TAC, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12;
  end;
  forall (f :(A)ring) a d p1 p2.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      ring_add (f :(A)ring)
      (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
      (ring_pow (f :(A)ring) p2 2) =
      ring_add (f :(A)ring) (ring_1 (f :(A)ring))
      (ring_mul (f :(A)ring) d
      (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1 2)
      (ring_pow (f :(A)ring) p2 2)))
      ==> ring_div (f :(A)ring)
          (ring_add (f :(A)ring)
           (ring_mul (f :(A)ring) (ring_0 (f :(A)ring)) p2)
          (ring_mul (f :(A)ring) (ring_1 (f :(A)ring)) p1))
          (ring_add (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring) (ring_0 (f :(A)ring))
          (ring_mul (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) p1 p2))))) =
          p1 /\
          ring_div (f :(A)ring)
          (ring_sub (f :(A)ring)
           (ring_mul (f :(A)ring) (ring_1 (f :(A)ring)) p2)
          (ring_mul (f :(A)ring) a
          (ring_mul (f :(A)ring) (ring_0 (f :(A)ring)) p1)))
          (ring_sub (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring) (ring_0 (f :(A)ring))
          (ring_mul (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) p1 p2))))) =
          p2 [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [FORALL_PAIR_THM; edwards_curve; edwards_add; edwards_0; PAIR_EQ], sufficient;
|miz}));;

let EDWARDS_ADD_LNEG = Miz3_inline.prove
 (`!f a (d:A) p.
        field f /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular (f,a,d) /\
        edwards_curve(f,a,d) p
        ==> edwards_add(f,a,d) (edwards_neg (f,a,d) p) p = edwards_0(f,a,d)`,
  ("@binding:EC/edwards.ml:197:4:EDWARDS_ADD_LNEG:0", {miz|!(f:(A)ring) a d p. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d) /\
edwards_curve (f,a,d) p
==> edwards_add (f,a,d) (edwards_neg (f,a,d) p) p = edwards_0 (f,a,d))
proof
  now [sufficient2]
    let a d x y be A;
    let f be (A)ring;
    thus field f /\
    a IN ring_carrier f /\
    d IN ring_carrier f /\
    edwards_nonsingular (f,a,d) /\
    x IN ring_carrier f /\
    y IN ring_carrier f /\
    ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
    ring_add f (ring_1 f)
    (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2)))
    ==> ring_div f
        (ring_add f (ring_mul f (ring_neg f x) y) (ring_mul f y x))
        (ring_add f (ring_1 f)
        (ring_mul f d
        (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y))))) =
        ring_0 f /\
        ring_div f
        (ring_sub f (ring_mul f y y)
        (ring_mul f a (ring_mul f (ring_neg f x) x)))
        (ring_sub f (ring_1 f)
        (ring_mul f d
        (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y))))) =
        ring_1 f
    proof
      assume field f /\
      a IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_nonsingular (f,a,d) /\
      x IN ring_carrier f /\
      y IN ring_carrier f /\
      ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
      ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2))) [hyp];
      field f [part] by MESON_TAC, hyp;
      a IN ring_carrier f [part2] by MESON_TAC, hyp;
      d IN ring_carrier f [part3] by MESON_TAC, hyp;
      edwards_nonsingular (f,a,d) [part4] by MESON_TAC, hyp;
      x IN ring_carrier f [part5] by MESON_TAC, hyp;
      y IN ring_carrier f [part6] by MESON_TAC, hyp;
      ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
      ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2))) [part7] by MESON_TAC, hyp;
      ring_neg f x IN ring_carrier f /\
      ring_add f (ring_mul f a (ring_pow f (ring_neg f x) 2))
      (ring_pow f y 2) =
      ring_add f (ring_1 f)
      (ring_mul f d
      (ring_mul f (ring_pow f (ring_neg f x) 2) (ring_pow f y 2))) [first]
      proof
        thus ring_neg f x IN ring_carrier f by TRY RING_CARRIER_TAC, part, part2, part3, part5, part6, part7;
        thus ring_add f (ring_mul f a (ring_pow f (ring_neg f x) 2))
        (ring_pow f y 2) =
        ring_add f (ring_1 f)
        (ring_mul f d
        (ring_mul f (ring_pow f (ring_neg f x) 2) (ring_pow f y 2))) by FIELD_TAC, part, part2, part3, part5, part6, part7;
      end;
      ~(ring_add f (ring_1 f)
        (ring_mul f d
        (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y)))) =
        ring_0 f) /\
      ~(ring_sub f (ring_1 f)
        (ring_mul f d
        (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y)))) =
        ring_0 f)
      ==> ring_div f
          (ring_add f (ring_mul f (ring_neg f x) y) (ring_mul f y x))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y))))) =
          ring_0 f /\
          ring_div f
          (ring_sub f (ring_mul f y y)
          (ring_mul f a (ring_mul f (ring_neg f x) x)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y))))) =
          ring_1 f [second]
      proof
        now [first2]
          assume ~(ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y)))) =
            ring_0 f) [hyp2];
          assume ~(ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y)))) =
            ring_0 f) [hyp3];
          thus ring_div f (ring_add f (ring_mul f (ring_neg f x) y) (ring_mul f y x))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y))))) =
          ring_0 f by FIELD_TAC, part, part2, part3, part5, part6, part7, hyp2, hyp3;
        end;
        now [second2]
          assume ~(ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y)))) =
            ring_0 f) [hyp4];
          assume ~(ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y)))) =
            ring_0 f) [hyp5];
          thus ring_div f
          (ring_sub f (ring_mul f y y)
          (ring_mul f a (ring_mul f (ring_neg f x) x)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y))))) =
          ring_1 f by FIELD_TAC, part, part2, part3, part5, part6, part7, hyp4, hyp5;
        end;
      qed by REPEAT STRIP_TAC, part, part2, part3, part5, part6, part7, first2, second2;
      (ring_neg f x IN ring_carrier f /\
       ring_add f (ring_mul f a (ring_pow f (ring_neg f x) 2))
       (ring_pow f y 2) =
       ring_add f (ring_1 f)
       (ring_mul f d
       (ring_mul f (ring_pow f (ring_neg f x) 2) (ring_pow f y 2)))
       ==> ~(ring_add f (ring_1 f)
             (ring_mul f d
             (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y)))) =
             ring_0 f) /\
           ~(ring_sub f (ring_1 f)
             (ring_mul f d
             (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y)))) =
             ring_0 f))
      ==> ring_div f
          (ring_add f (ring_mul f (ring_neg f x) y) (ring_mul f y x))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y))))) =
          ring_0 f /\
          ring_div f
          (ring_sub f (ring_mul f y y)
          (ring_mul f a (ring_mul f (ring_neg f x) x)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y))))) =
          ring_1 f [sufficient5] by ANTS_TAC, part, part2, part3, part5, part6, part7, first, second;
      (ring_neg f x IN ring_carrier f /\
       ring_add f (ring_mul f a (ring_pow f (ring_neg f x) 2))
       (ring_pow f y 2) =
       ring_add f (ring_1 f)
       (ring_mul f d
       (ring_mul f (ring_pow f (ring_neg f x) 2) (ring_pow f y 2)))
       ==> ~(ring_add f (ring_1 f)
             (ring_mul f d
             (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y)))) =
             ring_0 f) /\
           ~(ring_sub f (ring_1 f)
             (ring_mul f d
             (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y)))) =
             ring_0 f))
      ==> ring_div f
          (ring_add f (ring_mul f (ring_neg f x) y) (ring_mul f y x))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y))))) =
          ring_0 f /\
          ring_div f
          (ring_sub f (ring_mul f y y)
          (ring_mul f a (ring_mul f (ring_neg f x) x)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y))))) =
          ring_1 f [sufficient4] by FIRST_X_ASSUM ((o) (K ALL_TAC) (GEN_REWRITE_RULE I [edwards_nonsingular])), part, part2, part3, part4, part5, part6, part7, sufficient5;
      (field f /\
       a IN ring_carrier f /\
       d IN ring_carrier f /\
       edwards_nonsingular (f,a,d) /\
       edwards_curve (f,a,d)
       (FST (edwards_neg (f,a,d) (x,y)),SND (edwards_neg (f,a,d) (x,y))) /\
       edwards_curve (f,a,d) (FST (x,y),SND (x,y))
       ==> ~(ring_add f (ring_1 f)
             (ring_mul f d
             (ring_mul f (FST (edwards_neg (f,a,d) (x,y)))
             (ring_mul f (SND (edwards_neg (f,a,d) (x,y)))
             (ring_mul f (FST (x,y)) (SND (x,y)))))) =
             ring_0 f) /\
           ~(ring_sub f (ring_1 f)
             (ring_mul f d
             (ring_mul f (FST (edwards_neg (f,a,d) (x,y)))
             (ring_mul f (SND (edwards_neg (f,a,d) (x,y)))
             (ring_mul f (FST (x,y)) (SND (x,y)))))) =
             ring_0 f))
      ==> ring_div f
          (ring_add f (ring_mul f (ring_neg f x) y) (ring_mul f y x))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y))))) =
          ring_0 f /\
          ring_div f
          (ring_sub f (ring_mul f y y)
          (ring_mul f a (ring_mul f (ring_neg f x) x)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_neg f x) (ring_mul f y (ring_mul f x y))))) =
          ring_1 f [sufficient3] by ASM_REWRITE_TAC [edwards_curve; edwards_neg], part, part2, part3, part4, part5, part6, part7, sufficient4;
    qed by MP_TAC
      (SPECL
         [`f:A ring`;
         `a:A`;
         `d:A`;
         `edwards_neg (f,a,d) (x,y):A#A`;
         `(x,y):A#A`] EDWARDS_NONSINGULAR_DENOMINATORS_POINTS), part, part2, part3, part4, part5, part6, part7, sufficient3;
  end;
  forall (f :(A)ring) a d p1 p2.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      edwards_nonsingular ((f :(A)ring),a,d) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      ring_add (f :(A)ring)
      (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
      (ring_pow (f :(A)ring) p2 2) =
      ring_add (f :(A)ring) (ring_1 (f :(A)ring))
      (ring_mul (f :(A)ring) d
      (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1 2)
      (ring_pow (f :(A)ring) p2 2)))
      ==> ring_div (f :(A)ring)
          (ring_add (f :(A)ring)
           (ring_mul (f :(A)ring) (ring_neg (f :(A)ring) p1) p2)
          (ring_mul (f :(A)ring) p2 p1))
          (ring_add (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring) (ring_neg (f :(A)ring) p1)
          (ring_mul (f :(A)ring) p2 (ring_mul (f :(A)ring) p1 p2))))) =
          ring_0 (f :(A)ring) /\
          ring_div (f :(A)ring)
          (ring_sub (f :(A)ring) (ring_mul (f :(A)ring) p2 p2)
          (ring_mul (f :(A)ring) a
          (ring_mul (f :(A)ring) (ring_neg (f :(A)ring) p1) p1)))
          (ring_sub (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring) (ring_neg (f :(A)ring) p1)
          (ring_mul (f :(A)ring) p2 (ring_mul (f :(A)ring) p1 p2))))) =
          ring_1 (f :(A)ring) [sufficient] by MAP_EVERY X_GEN_TAC
    [`f:A ring`;
    `a:A`;
    `d:A`;
    `x:A`;
    `y:A`], sufficient2;
qed by REWRITE_TAC
  [FORALL_PAIR_THM;
  edwards_curve;
  edwards_add;
  edwards_neg;
  edwards_0;
  PAIR_EQ], sufficient;
|miz}));;

let EDWARDS_ADD_SYM = Miz3_inline.prove
 (`!f a (d:A) p q.
        field f /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular (f,a,d) /\
        edwards_curve(f,a,d) p /\ edwards_curve(f,a,d) q
        ==> edwards_add (f,a,d) p q = edwards_add (f,a,d) q p`,
  ("@binding:EC/edwards.ml:216:4:EDWARDS_ADD_SYM:0", {miz|!(f:(A)ring) a d p q. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d) /\
edwards_curve (f,a,d) p /\
edwards_curve (f,a,d) q
==> edwards_add (f,a,d) p q = edwards_add (f,a,d) q p)
proof
  now [sufficient2]
    let a d x2 y2 x1 y1 be A;
    let f be (A)ring;
    thus field f /\
    a IN ring_carrier f /\
    d IN ring_carrier f /\
    edwards_nonsingular (f,a,d) /\
    (x1 IN ring_carrier f /\
     y1 IN ring_carrier f /\
     ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
     ring_add f (ring_1 f)
     (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2)))) /\
    x2 IN ring_carrier f /\
    y2 IN ring_carrier f /\
    ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
    ring_add f (ring_1 f)
    (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2)))
    ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
        (ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
        ring_div f (ring_add f (ring_mul f x2 y1) (ring_mul f y2 x1))
        (ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1))))) /\
        ring_div f
        (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
        (ring_sub f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
        ring_div f
        (ring_sub f (ring_mul f y2 y1) (ring_mul f a (ring_mul f x2 x1)))
        (ring_sub f (ring_1 f)
        (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1)))))
    proof
      assume field f /\
      a IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_nonsingular (f,a,d) /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
       ring_add f (ring_1 f)
       (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2)))) /\
      x2 IN ring_carrier f /\
      y2 IN ring_carrier f /\
      ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
      ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) [hyp];
      field f [part] by MESON_TAC, hyp;
      a IN ring_carrier f [part2] by MESON_TAC, hyp;
      d IN ring_carrier f [part3] by MESON_TAC, hyp;
      edwards_nonsingular (f,a,d) [part4] by MESON_TAC, hyp;
      x1 IN ring_carrier f [part5] by MESON_TAC, hyp;
      y1 IN ring_carrier f [part6] by MESON_TAC, hyp;
      ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
      ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2))) [part7] by MESON_TAC, hyp;
      x2 IN ring_carrier f [part8] by MESON_TAC, hyp;
      y2 IN ring_carrier f [part9] by MESON_TAC, hyp;
      ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
      ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) [part10] by MESON_TAC, hyp;
      now [first]
        assume ~(ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1)))) =
          ring_0 f) [hyp2];
        assume ~(ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1)))) =
          ring_0 f) [hyp3];
        assume ~(ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f) [hyp4];
        assume ~(ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f) [hyp5];
        thus ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
        (ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
        ring_div f (ring_add f (ring_mul f x2 y1) (ring_mul f y2 x1))
        (ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1))))) by (RING_PULL_DIV_TAC THEN RING_TAC), part, part2, part3, part5, part6, part7, part8, part9, part10, hyp2, hyp3, hyp4, hyp5;
      end;
      now [second]
        assume ~(ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1)))) =
          ring_0 f) [hyp6];
        assume ~(ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1)))) =
          ring_0 f) [hyp7];
        assume ~(ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f) [hyp8];
        assume ~(ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f) [hyp9];
        thus ring_div f
        (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
        (ring_sub f (ring_1 f)
        (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
        ring_div f
        (ring_sub f (ring_mul f y2 y1) (ring_mul f a (ring_mul f x2 x1)))
        (ring_sub f (ring_1 f)
        (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1))))) by (RING_PULL_DIV_TAC THEN RING_TAC), part, part2, part3, part5, part6, part7, part8, part9, part10, hyp6, hyp7, hyp8, hyp9;
      end;
      ~(ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1)))) =
        ring_0 f) /\
      ~(ring_sub f (ring_1 f)
        (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1)))) =
        ring_0 f)
      ==> ~(ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
            ring_0 f) /\
          ~(ring_sub f (ring_1 f)
            (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
            ring_0 f)
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
          ring_div f (ring_add f (ring_mul f x2 y1) (ring_mul f y2 x1))
          (ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1))))) /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
          ring_div f
          (ring_sub f (ring_mul f y2 y1) (ring_mul f a (ring_mul f x2 x1)))
          (ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1))))) [sufficient6] by REPEAT STRIP_TAC, part, part2, part3, part5, part6, part7, part8, part9, part10, first, second;
      ~(ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1)))) =
        ring_0 f) /\
      ~(ring_sub f (ring_1 f)
        (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1)))) =
        ring_0 f)
      ==> ~(ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
            ring_0 f) /\
          ~(ring_sub f (ring_1 f)
            (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
            ring_0 f)
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
          ring_div f (ring_add f (ring_mul f x2 y1) (ring_mul f y2 x1))
          (ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1))))) /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
          ring_div f
          (ring_sub f (ring_mul f y2 y1) (ring_mul f a (ring_mul f x2 x1)))
          (ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1))))) [sufficient5] by FIRST_X_ASSUM ((o) (K ALL_TAC) (GEN_REWRITE_RULE I [edwards_nonsingular])), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient6;
      (field f /\
       a IN ring_carrier f /\
       d IN ring_carrier f /\
       edwards_nonsingular (f,a,d) /\
       edwards_curve (f,a,d) (x2,y2) /\
       edwards_curve (f,a,d) (x1,y1)
       ==> ~(ring_add f (ring_1 f)
             (ring_mul f d
             (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1)))) =
             ring_0 f) /\
           ~(ring_sub f (ring_1 f)
             (ring_mul f d
             (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1)))) =
             ring_0 f))
      ==> (field f /\
           a IN ring_carrier f /\
           d IN ring_carrier f /\
           edwards_nonsingular (f,a,d) /\
           edwards_curve (f,a,d) (x1,y1) /\
           edwards_curve (f,a,d) (x2,y2)
           ==> ~(ring_add f (ring_1 f)
                 (ring_mul f d
                 (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
                 ring_0 f) /\
               ~(ring_sub f (ring_1 f)
                 (ring_mul f d
                 (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
                 ring_0 f))
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
          ring_div f (ring_add f (ring_mul f x2 y1) (ring_mul f y2 x1))
          (ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1))))) /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
          ring_div f
          (ring_sub f (ring_mul f y2 y1) (ring_mul f a (ring_mul f x2 x1)))
          (ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1))))) [sufficient4] by ASM_REWRITE_TAC [edwards_curve], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient5;
      (field f /\
       a IN ring_carrier f /\
       d IN ring_carrier f /\
       edwards_nonsingular (f,a,d) /\
       edwards_curve (f,a,d) (x1,y1) /\
       edwards_curve (f,a,d) (x2,y2)
       ==> ~(ring_add f (ring_1 f)
             (ring_mul f d
             (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
             ring_0 f) /\
           ~(ring_sub f (ring_1 f)
             (ring_mul f d
             (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
             ring_0 f))
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
          ring_div f (ring_add f (ring_mul f x2 y1) (ring_mul f y2 x1))
          (ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1))))) /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
          ring_div f
          (ring_sub f (ring_mul f y2 y1) (ring_mul f a (ring_mul f x2 x1)))
          (ring_sub f (ring_1 f)
          (ring_mul f d (ring_mul f x2 (ring_mul f y2 (ring_mul f x1 y1))))) [sufficient3] by MP_TAC
        (SPECL
           [`f:A ring`;
           `a:A`;
           `d:A`;
           `x2:A`;
           `y2:A`;
           `x1:A`;
           `y1:A`] EDWARDS_NONSINGULAR_DENOMINATORS), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient4;
    qed by MP_TAC
      (SPECL
         [`f:A ring`;
         `a:A`;
         `d:A`;
         `x1:A`;
         `y1:A`;
         `x2:A`;
         `y2:A`] EDWARDS_NONSINGULAR_DENOMINATORS), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient3;
  end;
  forall (f :(A)ring) a d p1 p2 p1' p2'.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      edwards_nonsingular ((f :(A)ring),a,d) /\
      (p1 IN ring_carrier (f :(A)ring) /\
       p2 IN ring_carrier (f :(A)ring) /\
       ring_add (f :(A)ring)
       (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
       (ring_pow (f :(A)ring) p2 2) =
       ring_add (f :(A)ring) (ring_1 (f :(A)ring))
       (ring_mul (f :(A)ring) d
       (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1 2)
       (ring_pow (f :(A)ring) p2 2)))) /\
      p1' IN ring_carrier (f :(A)ring) /\
      p2' IN ring_carrier (f :(A)ring) /\
      ring_add (f :(A)ring)
      (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1' 2))
      (ring_pow (f :(A)ring) p2' 2) =
      ring_add (f :(A)ring) (ring_1 (f :(A)ring))
      (ring_mul (f :(A)ring) d
      (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1' 2)
      (ring_pow (f :(A)ring) p2' 2)))
      ==> ring_div (f :(A)ring)
          (ring_add (f :(A)ring) (ring_mul (f :(A)ring) p1 p2')
          (ring_mul (f :(A)ring) p2 p1'))
          (ring_add (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring) p1
          (ring_mul (f :(A)ring) p2 (ring_mul (f :(A)ring) p1' p2'))))) =
          ring_div (f :(A)ring)
          (ring_add (f :(A)ring) (ring_mul (f :(A)ring) p1' p2)
          (ring_mul (f :(A)ring) p2' p1))
          (ring_add (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring) p1'
          (ring_mul (f :(A)ring) p2' (ring_mul (f :(A)ring) p1 p2))))) /\
          ring_div (f :(A)ring)
          (ring_sub (f :(A)ring) (ring_mul (f :(A)ring) p2 p2')
          (ring_mul (f :(A)ring) a (ring_mul (f :(A)ring) p1 p1')))
          (ring_sub (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring) p1
          (ring_mul (f :(A)ring) p2 (ring_mul (f :(A)ring) p1' p2'))))) =
          ring_div (f :(A)ring)
          (ring_sub (f :(A)ring) (ring_mul (f :(A)ring) p2' p2)
          (ring_mul (f :(A)ring) a (ring_mul (f :(A)ring) p1' p1)))
          (ring_sub (f :(A)ring) (ring_1 (f :(A)ring))
          (ring_mul (f :(A)ring) d
          (ring_mul (f :(A)ring) p1'
          (ring_mul (f :(A)ring) p2' (ring_mul (f :(A)ring) p1 p2))))) [sufficient] by MAP_EVERY X_GEN_TAC
    [`f:A ring`;
    `a:A`;
    `d:A`;
    `x1:A`;
    `y1:A`;
    `x2:A`;
    `y2:A`], sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; edwards_curve; edwards_add; PAIR_EQ], sufficient;
|miz}));;

let EDWARDS_ADD_ASSOC = prove
 (`!f a (d:A) p q r.
        field f /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular (f,a,d) /\
        edwards_curve(f,a,d) p /\ edwards_curve(f,a,d) q /\
        edwards_curve(f,a,d) r
        ==> edwards_add (f,a,d) p (edwards_add (f,a,d) q r) =
            edwards_add (f,a,d) (edwards_add (f,a,d) p q) r`,
  let lemma = Miz3_inline.prove
   (`field f /\
     x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
     x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
     ~(y1 = ring_0 f \/ y2 = ring_0 f) /\
     ring_mul f x1 y2 = ring_mul f x2 y1
     ==> ring_div f x1 y1 = ring_div f x2 y2`,
    ("@binding:EC/edwards.ml:245:14:__miz3_local_10708:0", {miz|parameter x1 y1 x2 y2 be ?508471;
parameter f be (?508471)ring;
field f /\
x1 IN ring_carrier f /\
y1 IN ring_carrier f /\
x2 IN ring_carrier f /\
y2 IN ring_carrier f /\
~(y1 = ring_0 f \/ y2 = ring_0 f) /\
ring_mul f x1 y2 = ring_mul f x2 y1
==> ring_div f x1 y1 = ring_div f x2 y2 by FIELD_TAC;
|miz})) in
  (Miz3_inline.tactic ("@binding:EC/edwards.ml:236:4:EDWARDS_ADD_ASSOC:0", {miz|!(f:(A)ring) (a:A) (d:A) (p:A#A) (q:A#A) (r:A#A).
    (field:(A)ring->bool) (f:(A)ring) /\
    (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
    (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
    (edwards_nonsingular:(A)ring#A#A->bool) ((f:(A)ring),(a:A),(d:A)) /\
    (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
    (p:A#A) /\
    (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
    (q:A#A) /\
    (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
    (r:A#A)
    ==> (edwards_add:(A)ring#A#A->A#A->A#A->A#A)
        ((f:(A)ring),(a:A),(d:A))
        (p:A#A)
        ((edwards_add:(A)ring#A#A->A#A->A#A->A#A)
         ((f:(A)ring),(a:A),(d:A))
         (q:A#A)
        (r:A#A)) =
        (edwards_add:(A)ring#A#A->A#A->A#A->A#A)
        ((f:(A)ring),(a:A),(d:A))
        ((edwards_add:(A)ring#A#A->A#A->A#A->A#A)
         ((f:(A)ring),(a:A),(d:A))
         (p:A#A)
        (q:A#A))
        (r:A#A) [1]
proof
  !(a:A) (d:A) (x1:A) (y1:A) (x2:A) (y2:A) (x3:A) (y3:A) (f:(A)ring).
      (field:(A)ring->bool) (f:(A)ring) /\
      (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (edwards_nonsingular:(A)ring#A#A->bool) ((f:(A)ring),(a:A),(d:A)) /\
      ((x1:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (y1:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x1:A) 2))
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y1:A) 2) =
       (ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x1:A) 2)
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y1:A) 2)))) /\
      ((x2:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (y2:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x2:A) 2))
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y2:A) 2) =
       (ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x2:A) 2)
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y2:A) 2)))) /\
      (x3:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (y3:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_add:(A)ring->A->A->A) (f:(A)ring)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x3:A) 2))
      ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y3:A) 2) =
      (ring_add:(A)ring->A->A->A) (f:(A)ring)
      ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x3:A) 2)
      ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y3:A) 2)))
      ==> (ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) =
          (ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
           (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) /\
          (ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) =
          (ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
           (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) [2]
  proof
    let a d x1 y1 x2 y2 x3 y3 be A;
    let f be (A)ring;
    (ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x3:A) 2))
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y3:A) 2) =
    (ring_add:(A)ring->A->A->A) (f:(A)ring) ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x3:A) 2)
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y3:A) 2)))
    ==> (y3:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring)
    ==> (x3:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring)
    ==> (ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x2:A) 2))
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y2:A) 2) =
    (ring_add:(A)ring->A->A->A) (f:(A)ring) ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x2:A) 2)
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y2:A) 2)))
    ==> (y2:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring)
    ==> (x2:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring)
    ==> (ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x1:A) 2))
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y1:A) 2) =
    (ring_add:(A)ring->A->A->A) (f:(A)ring) ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x1:A) 2)
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y1:A) 2)))
    ==> (y1:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring)
    ==> (x1:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring)
    ==> (edwards_nonsingular:(A)ring#A#A->bool) ((f:(A)ring),(a:A),(d:A))
    ==> (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring)
    ==> (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring)
    ==> (field:(A)ring->bool) (f:(A)ring)
    ==> (ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) =
    (ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
    (y3:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
    (x3:A)))
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) /\
    (ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) =
    (ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
    (y3:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
    (x3:A))))
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_div:(A)ring->A->A->A) (f:(A)ring)
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
    ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
    ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) [3]
    proof
      assume (ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x3:A) 2))
             ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y3:A) 2) =
             (ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x3:A) 2)
             ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y3:A) 2))) [4];
      assume (y3:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) [5];
      assume (x3:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) [6];
      assume (ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x2:A) 2))
             ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y2:A) 2) =
             (ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x2:A) 2)
             ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y2:A) 2))) [7];
      assume (y2:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) [8];
      assume (x2:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) [9];
      assume (ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x1:A) 2))
             ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y1:A) 2) =
             (ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (x1:A) 2)
             ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y1:A) 2))) [10];
      assume (y1:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) [11];
      assume (x1:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) [12];
      assume (edwards_nonsingular:(A)ring#A#A->bool)
             ((f:(A)ring),(a:A),(d:A)) [13];
      assume (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) [14];
      assume (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) [15];
      assume (field:(A)ring->bool) (f:(A)ring) [16];
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((x1:A),(y1:A)) [17]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [edwards_curve]),16,15,14,13,12,11,10,9,8,7,6,5,4;
      (field:(A)ring->bool) (f:(A)ring) /\
      (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (edwards_nonsingular:(A)ring#A#A->bool) ((f:(A)ring),(a:A),(d:A)) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((x2:A),(y2:A)) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((x3:A),(y3:A)) [18]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [edwards_curve]),16,15,14,13,12,11,10,9,8,7,6,5,4;
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((edwards_add:(A)ring#A#A->A#A->A#A->A#A)
       ((f:(A)ring),(a:A),(d:A))
       ((x2:A),(y2:A))
      ((x3:A),(y3:A))) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRY (MATCH_MP_TAC EDWARDS_CURVE_ADD)),16,15,14,13,12,11,10,9,8,7,6,5,4,18;
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((x1:A),(y1:A)) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((edwards_add:(A)ring#A#A->A#A->A#A->A#A)
       ((f:(A)ring),(a:A),(d:A))
       ((x2:A),(y2:A))
      ((x3:A),(y3:A))) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT CONJ_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,17,19;
      (field:(A)ring->bool) (f:(A)ring) /\
      (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (edwards_nonsingular:(A)ring#A#A->bool) ((f:(A)ring),(a:A),(d:A)) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((x1:A),(y1:A)) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((edwards_add:(A)ring#A#A->A#A->A#A->A#A)
       ((f:(A)ring),(a:A),(d:A))
       ((x2:A),(y2:A))
      ((x3:A),(y3:A))) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,14,13,12,11,10,9,8,7,6,5,4,20;
      (field:(A)ring->bool) (f:(A)ring) /\
      (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (edwards_nonsingular:(A)ring#A#A->bool) ((f:(A)ring),(a:A),(d:A)) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((x1:A),(y1:A)) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))),
       (ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM edwards_add]),16,15,14,13,12,11,10,9,8,7,6,5,4,21;
      ((field:(A)ring->bool) (f:(A)ring) /\
       (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (edwards_nonsingular:(A)ring#A#A->bool)
       ((f:(A)ring),(a:A),(d:A)) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((x1:A),(y1:A)) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))),
        (ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
       ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
             (ring_0:(A)ring->A) (f:(A)ring)) /\
           ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
             (ring_0:(A)ring->A) (f:(A)ring)))
      ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
            (ring_0:(A)ring->A) (f:(A)ring)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ALL_TAC; DISCH_THEN ((o) ACCEPT_TAC CONJUNCT1)]),16,15,14,13,12,11,10,9,8,7,6,5,4,22;
      ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o)
     ((o) MP_TAC
        (PART_MATCH ((o) lhand rand) EDWARDS_NONSINGULAR_DENOMINATORS)) snd)),16,15,14,13,12,11,10,9,8,7,6,5,4,23;
      (field:(A)ring->bool) (f:(A)ring) /\
      (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (edwards_nonsingular:(A)ring#A#A->bool) ((f:(A)ring),(a:A),(d:A)) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((x1:A),(y1:A)) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((x2:A),(y2:A)) [25]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [edwards_curve]),16,15,14,13,12,11,10,9,8,7,6,5,4;
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((edwards_add:(A)ring#A#A->A#A->A#A->A#A)
       ((f:(A)ring),(a:A),(d:A))
       ((x1:A),(y1:A))
      ((x2:A),(y2:A))) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRY (MATCH_MP_TAC EDWARDS_CURVE_ADD)),16,15,14,13,12,11,10,9,8,7,6,5,4,25;
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((x3:A),(y3:A)) [27]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [edwards_curve]),16,15,14,13,12,11,10,9,8,7,6,5,4;
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((edwards_add:(A)ring#A#A->A#A->A#A->A#A)
       ((f:(A)ring),(a:A),(d:A))
       ((x1:A),(y1:A))
      ((x2:A),(y2:A))) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((x3:A),(y3:A)) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT CONJ_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,26,27;
      (field:(A)ring->bool) (f:(A)ring) /\
      (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (edwards_nonsingular:(A)ring#A#A->bool) ((f:(A)ring),(a:A),(d:A)) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((edwards_add:(A)ring#A#A->A#A->A#A->A#A)
       ((f:(A)ring),(a:A),(d:A))
       ((x1:A),(y1:A))
      ((x2:A),(y2:A))) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((x3:A),(y3:A)) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,14,13,12,11,10,9,8,7,6,5,4,28;
      (field:(A)ring->bool) (f:(A)ring) /\
      (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (edwards_nonsingular:(A)ring#A#A->bool) ((f:(A)ring),(a:A),(d:A)) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))),
       (ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))))) /\
      (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
      ((x3:A),(y3:A)) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM edwards_add]),16,15,14,13,12,11,10,9,8,7,6,5,4,29;
      ((field:(A)ring->bool) (f:(A)ring) /\
       (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (edwards_nonsingular:(A)ring#A#A->bool)
       ((f:(A)ring),(a:A),(d:A)) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))),
        (ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))))) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((x3:A),(y3:A))
       ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
             (ring_0:(A)ring->A) (f:(A)ring)) /\
           ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
             (ring_0:(A)ring->A) (f:(A)ring)))
      ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
            (ring_0:(A)ring->A) (f:(A)ring)) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ALL_TAC; DISCH_THEN ((o) ACCEPT_TAC CONJUNCT1)]),16,15,14,13,12,11,10,9,8,7,6,5,4,30;
      ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o)
     ((o) MP_TAC
        (PART_MATCH ((o) lhand rand) EDWARDS_NONSINGULAR_DENOMINATORS)) snd)),16,15,14,13,12,11,10,9,8,7,6,5,4,31;
      ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) /\
      ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,24,32;
      ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
        (ring_0:(A)ring->A) (f:(A)ring) \/
        (ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DE_MORGAN_THM]),16,15,14,13,12,11,10,9,8,7,6,5,4,33;
      ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring))
      ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
            (ring_0:(A)ring->A) (f:(A)ring))
      ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))) =
            (ring_0:(A)ring->A) (f:(A)ring)) /\
          ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))) =
            (ring_0:(A)ring->A) (f:(A)ring))
      ==> (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
           (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [35]
      proof
        assume ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                 ((ring_1:(A)ring->A) (f:(A)ring))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A)
                 (y3:A))))) =
                 (ring_0:(A)ring->A) (f:(A)ring)) [36];
        assume ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
                 ((ring_1:(A)ring->A) (f:(A)ring))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A)
                 (y3:A))))) =
                 (ring_0:(A)ring->A) (f:(A)ring)) [37];
        ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))) =
          (ring_0:(A)ring->A) (f:(A)ring))
        ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))) =
              (ring_0:(A)ring->A) (f:(A)ring))
        ==> (ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
            (ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
             (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
            (x3:A)))
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [38]
        proof
          assume ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                   ((ring_1:(A)ring->A) (f:(A)ring))
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
                   (y2:A))))) =
                   (ring_0:(A)ring->A) (f:(A)ring)) [39];
          assume ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
                   ((ring_1:(A)ring->A) (f:(A)ring))
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
                   (y2:A))))) =
                   (ring_0:(A)ring->A) (f:(A)ring)) [40];
          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A)))))
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
               ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
              (y3:A))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
             (x3:A))
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))))))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))))))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) [41]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (RING_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,37,36,40,39;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RING_PULL_DIV_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,37,36,40,39,41;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,37,36,38;
      ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) /\
      ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring))
      ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))) =
            (ring_0:(A)ring->A) (f:(A)ring)) /\
          ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))) =
            (ring_0:(A)ring->A) (f:(A)ring))
      ==> (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
           (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [42]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,35;
      ((field:(A)ring->bool) (f:(A)ring) /\
       (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (edwards_nonsingular:(A)ring#A#A->bool)
       ((f:(A)ring),(a:A),(d:A)) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((FST:A#A->A) ((x2:A),(y2:A)),(SND:A#A->A) ((x2:A),(y2:A))) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((FST:A#A->A) ((x3:A),(y3:A)),(SND:A#A->A) ((x3:A),(y3:A)))
       ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x2:A),(y2:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((SND:A#A->A) ((x2:A),(y2:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x3:A),(y3:A)))
             ((SND:A#A->A) ((x3:A),(y3:A))))))) =
             (ring_0:(A)ring->A) (f:(A)ring)) /\
           ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x2:A),(y2:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((SND:A#A->A) ((x2:A),(y2:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x3:A),(y3:A)))
             ((SND:A#A->A) ((x3:A),(y3:A))))))) =
             (ring_0:(A)ring->A) (f:(A)ring)))
      ==> ((field:(A)ring->bool) (f:(A)ring) /\
           (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
           (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
           (edwards_nonsingular:(A)ring#A#A->bool)
           ((f:(A)ring),(a:A),(d:A)) /\
           (edwards_curve:(A)ring#A#A->A#A->bool)
           ((f:(A)ring),(a:A),(d:A))
           ((FST:A#A->A) ((x1:A),(y1:A)),(SND:A#A->A) ((x1:A),(y1:A))) /\
           (edwards_curve:(A)ring#A#A->A#A->bool)
           ((f:(A)ring),(a:A),(d:A))
           ((FST:A#A->A) ((x2:A),(y2:A)),(SND:A#A->A) ((x2:A),(y2:A)))
           ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
                 ((ring_1:(A)ring->A) (f:(A)ring))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                  ((FST:A#A->A) ((x1:A),(y1:A)))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                  ((SND:A#A->A) ((x1:A),(y1:A)))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                  ((FST:A#A->A) ((x2:A),(y2:A)))
                 ((SND:A#A->A) ((x2:A),(y2:A))))))) =
                 (ring_0:(A)ring->A) (f:(A)ring)) /\
               ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                 ((ring_1:(A)ring->A) (f:(A)ring))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                  ((FST:A#A->A) ((x1:A),(y1:A)))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                  ((SND:A#A->A) ((x1:A),(y1:A)))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                  ((FST:A#A->A) ((x2:A),(y2:A)))
                 ((SND:A#A->A) ((x2:A),(y2:A))))))) =
                 (ring_0:(A)ring->A) (f:(A)ring)))
      ==> (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
           (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [43]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [edwards_curve]),16,15,14,13,12,11,10,9,8,7,6,5,4,42;
      ((field:(A)ring->bool) (f:(A)ring) /\
       (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (edwards_nonsingular:(A)ring#A#A->bool)
       ((f:(A)ring),(a:A),(d:A)) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((FST:A#A->A) ((x1:A),(y1:A)),(SND:A#A->A) ((x1:A),(y1:A))) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((FST:A#A->A) ((x2:A),(y2:A)),(SND:A#A->A) ((x2:A),(y2:A)))
       ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x1:A),(y1:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((SND:A#A->A) ((x1:A),(y1:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x2:A),(y2:A)))
             ((SND:A#A->A) ((x2:A),(y2:A))))))) =
             (ring_0:(A)ring->A) (f:(A)ring)) /\
           ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x1:A),(y1:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((SND:A#A->A) ((x1:A),(y1:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x2:A),(y2:A)))
             ((SND:A#A->A) ((x2:A),(y2:A))))))) =
             (ring_0:(A)ring->A) (f:(A)ring)))
      ==> (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
           (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [44]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A ring";
     parse_term "a:A";
     parse_term "d:A";
     parse_term "(x2,y2):A#A";
     parse_term "(x3,y3):A#A"] EDWARDS_NONSINGULAR_DENOMINATORS_POINTS)),16,15,14,13,12,11,10,9,8,7,6,5,4,43;
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
       (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A ring";
     parse_term "a:A";
     parse_term "d:A";
     parse_term "(x1,y1):A#A";
     parse_term "(x2,y2):A#A"] EDWARDS_NONSINGULAR_DENOMINATORS_POINTS)),16,15,14,13,12,11,10,9,8,7,6,5,4,44;
      ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
        (ring_0:(A)ring->A) (f:(A)ring) \/
        (ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) /\
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
       (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [46]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,34,45;
      (ring_add:(A)ring->A->A->A) (f:(A)ring)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_add:(A)ring->A->A->A) (f:(A)ring)
      ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_add:(A)ring->A->A->A) (f:(A)ring)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A)) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_add:(A)ring->A->A->A) (f:(A)ring)
      ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
        (ring_0:(A)ring->A) (f:(A)ring) \/
        (ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) /\
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
       (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [47]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 4 (thenl_ CONJ_TAC [RING_CARRIER_TAC; ALL_TAC])),16,15,14,13,12,11,10,9,8,7,6,5,4,46;
      (field:(A)ring->bool) (f:(A)ring) /\
      (ring_add:(A)ring->A->A->A) (f:(A)ring)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_add:(A)ring->A->A->A) (f:(A)ring)
      ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_add:(A)ring->A->A->A) (f:(A)ring)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A)) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_add:(A)ring->A->A->A) (f:(A)ring)
      ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
        (ring_0:(A)ring->A) (f:(A)ring) \/
        (ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) /\
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
       (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [48]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,14,13,12,11,10,9,8,7,6,5,4,47;
      (ring_div:(A)ring->A->A->A) (f:(A)ring)
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) =
      (ring_div:(A)ring->A->A->A) (f:(A)ring)
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
       (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) [49]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"field f /\\\\\\n     x1 IN ring_carrier f /\\\\ y1 IN ring_carrier f /\\\\\\n     x2 IN ring_carrier f /\\\\ y2 IN ring_carrier f /\\\\\\n     ~(y1 = ring_0 f \\\\/ y2 = ring_0 f) /\\\\\\n     ring_mul f x1 y2 = ring_mul f x2 y1\\n     ==> ring_div f x1 y1 = ring_div f x2 y2\"),\n      FIELD_TAC) in\nMATCH_MP_TAC lemma"),16,15,14,13,12,11,10,9,8,7,6,5,4,48;
      ((field:(A)ring->bool) (f:(A)ring) /\
       (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (edwards_nonsingular:(A)ring#A#A->bool)
       ((f:(A)ring),(a:A),(d:A)) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((x1:A),(y1:A)) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))),
        (ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
       ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
             (ring_0:(A)ring->A) (f:(A)ring)) /\
           ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
             (ring_0:(A)ring->A) (f:(A)ring)))
      ==> ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
            (ring_0:(A)ring->A) (f:(A)ring)) [50]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ALL_TAC; DISCH_THEN ((o) ACCEPT_TAC CONJUNCT2)]),16,15,14,13,12,11,10,9,8,7,6,5,4,22;
      ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) [51]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o)
     ((o) MP_TAC
        (PART_MATCH ((o) rand rand) EDWARDS_NONSINGULAR_DENOMINATORS)) snd)),16,15,14,13,12,11,10,9,8,7,6,5,4,50;
      ((field:(A)ring->bool) (f:(A)ring) /\
       (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (edwards_nonsingular:(A)ring#A#A->bool)
       ((f:(A)ring),(a:A),(d:A)) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))),
        (ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))))) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((x3:A),(y3:A))
       ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
             (ring_0:(A)ring->A) (f:(A)ring)) /\
           ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
             (ring_0:(A)ring->A) (f:(A)ring)))
      ==> ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
            (ring_0:(A)ring->A) (f:(A)ring)) [52]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (thenl_ ANTS_TAC [ALL_TAC; DISCH_THEN ((o) ACCEPT_TAC CONJUNCT2)]),16,15,14,13,12,11,10,9,8,7,6,5,4,30;
      ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) [53]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o)
     ((o) MP_TAC
        (PART_MATCH ((o) rand rand) EDWARDS_NONSINGULAR_DENOMINATORS)) snd)),16,15,14,13,12,11,10,9,8,7,6,5,4,52;
      ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) /\
      ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) [54]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,51,53;
      ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
        (ring_0:(A)ring->A) (f:(A)ring) \/
        (ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) [55]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DE_MORGAN_THM]),16,15,14,13,12,11,10,9,8,7,6,5,4,54;
      ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring))
      ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
            (ring_0:(A)ring->A) (f:(A)ring))
      ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))) =
            (ring_0:(A)ring->A) (f:(A)ring)) /\
          ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))) =
            (ring_0:(A)ring->A) (f:(A)ring))
      ==> (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
           (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [56]
      proof
        assume ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                 ((ring_1:(A)ring->A) (f:(A)ring))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A)
                 (y3:A))))) =
                 (ring_0:(A)ring->A) (f:(A)ring)) [57];
        assume ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
                 ((ring_1:(A)ring->A) (f:(A)ring))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A)
                 (y3:A))))) =
                 (ring_0:(A)ring->A) (f:(A)ring)) [58];
        ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))) =
          (ring_0:(A)ring->A) (f:(A)ring))
        ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))) =
              (ring_0:(A)ring->A) (f:(A)ring))
        ==> (ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
            (ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_div:(A)ring->A->A->A) (f:(A)ring)
               ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
             (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
            (x3:A))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_div:(A)ring->A->A->A) (f:(A)ring)
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [59]
        proof
          assume ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                   ((ring_1:(A)ring->A) (f:(A)ring))
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
                   (y2:A))))) =
                   (ring_0:(A)ring->A) (f:(A)ring)) [60];
          assume ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
                   ((ring_1:(A)ring->A) (f:(A)ring))
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
                   ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
                   (y2:A))))) =
                   (ring_0:(A)ring->A) (f:(A)ring)) [61];
          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
               ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A)))))
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
                 (y2:A))
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
               (y3:A))
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
               ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
               ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
              (x3:A)))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
               ((ring_1:(A)ring->A) (f:(A)ring))
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))))))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))) [62]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (RING_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,58,57,61,60;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RING_PULL_DIV_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,58,57,61,60,62;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,58,57,59;
      ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) /\
      ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring))
      ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))) =
            (ring_0:(A)ring->A) (f:(A)ring)) /\
          ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A))))) =
            (ring_0:(A)ring->A) (f:(A)ring))
      ==> (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
           (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [63]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,56;
      ((field:(A)ring->bool) (f:(A)ring) /\
       (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (edwards_nonsingular:(A)ring#A#A->bool)
       ((f:(A)ring),(a:A),(d:A)) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((FST:A#A->A) ((x2:A),(y2:A)),(SND:A#A->A) ((x2:A),(y2:A))) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((FST:A#A->A) ((x3:A),(y3:A)),(SND:A#A->A) ((x3:A),(y3:A)))
       ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x2:A),(y2:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((SND:A#A->A) ((x2:A),(y2:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x3:A),(y3:A)))
             ((SND:A#A->A) ((x3:A),(y3:A))))))) =
             (ring_0:(A)ring->A) (f:(A)ring)) /\
           ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x2:A),(y2:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((SND:A#A->A) ((x2:A),(y2:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x3:A),(y3:A)))
             ((SND:A#A->A) ((x3:A),(y3:A))))))) =
             (ring_0:(A)ring->A) (f:(A)ring)))
      ==> ((field:(A)ring->bool) (f:(A)ring) /\
           (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
           (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
           (edwards_nonsingular:(A)ring#A#A->bool)
           ((f:(A)ring),(a:A),(d:A)) /\
           (edwards_curve:(A)ring#A#A->A#A->bool)
           ((f:(A)ring),(a:A),(d:A))
           ((FST:A#A->A) ((x1:A),(y1:A)),(SND:A#A->A) ((x1:A),(y1:A))) /\
           (edwards_curve:(A)ring#A#A->A#A->bool)
           ((f:(A)ring),(a:A),(d:A))
           ((FST:A#A->A) ((x2:A),(y2:A)),(SND:A#A->A) ((x2:A),(y2:A)))
           ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
                 ((ring_1:(A)ring->A) (f:(A)ring))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                  ((FST:A#A->A) ((x1:A),(y1:A)))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                  ((SND:A#A->A) ((x1:A),(y1:A)))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                  ((FST:A#A->A) ((x2:A),(y2:A)))
                 ((SND:A#A->A) ((x2:A),(y2:A))))))) =
                 (ring_0:(A)ring->A) (f:(A)ring)) /\
               ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                 ((ring_1:(A)ring->A) (f:(A)ring))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                  ((FST:A#A->A) ((x1:A),(y1:A)))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                  ((SND:A#A->A) ((x1:A),(y1:A)))
                 ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                  ((FST:A#A->A) ((x2:A),(y2:A)))
                 ((SND:A#A->A) ((x2:A),(y2:A))))))) =
                 (ring_0:(A)ring->A) (f:(A)ring)))
      ==> (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
           (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [64]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [edwards_curve]),16,15,14,13,12,11,10,9,8,7,6,5,4,63;
      ((field:(A)ring->bool) (f:(A)ring) /\
       (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (edwards_nonsingular:(A)ring#A#A->bool)
       ((f:(A)ring),(a:A),(d:A)) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((FST:A#A->A) ((x1:A),(y1:A)),(SND:A#A->A) ((x1:A),(y1:A))) /\
       (edwards_curve:(A)ring#A#A->A#A->bool) ((f:(A)ring),(a:A),(d:A))
       ((FST:A#A->A) ((x2:A),(y2:A)),(SND:A#A->A) ((x2:A),(y2:A)))
       ==> ~((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x1:A),(y1:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((SND:A#A->A) ((x1:A),(y1:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x2:A),(y2:A)))
             ((SND:A#A->A) ((x2:A),(y2:A))))))) =
             (ring_0:(A)ring->A) (f:(A)ring)) /\
           ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x1:A),(y1:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((SND:A#A->A) ((x1:A),(y1:A)))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
              ((FST:A#A->A) ((x2:A),(y2:A)))
             ((SND:A#A->A) ((x2:A),(y2:A))))))) =
             (ring_0:(A)ring->A) (f:(A)ring)))
      ==> (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
           (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
          (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [65]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A ring";
     parse_term "a:A";
     parse_term "d:A";
     parse_term "(x2,y2):A#A";
     parse_term "(x3,y3):A#A"] EDWARDS_NONSINGULAR_DENOMINATORS_POINTS)),16,15,14,13,12,11,10,9,8,7,6,5,4,64;
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
       (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [66]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A ring";
     parse_term "a:A";
     parse_term "d:A";
     parse_term "(x1,y1):A#A";
     parse_term "(x2,y2):A#A"] EDWARDS_NONSINGULAR_DENOMINATORS_POINTS)),16,15,14,13,12,11,10,9,8,7,6,5,4,65;
      ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
        (ring_0:(A)ring->A) (f:(A)ring) \/
        (ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) /\
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
       (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [67]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,55,66;
      (ring_sub:(A)ring->A->A->A) (f:(A)ring)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_sub:(A)ring->A->A->A) (f:(A)ring)
      ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_sub:(A)ring->A->A->A) (f:(A)ring)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_sub:(A)ring->A->A->A) (f:(A)ring)
      ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
        (ring_0:(A)ring->A) (f:(A)ring) \/
        (ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) /\
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
       (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [68]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 4 (thenl_ CONJ_TAC [RING_CARRIER_TAC; ALL_TAC])),16,15,14,13,12,11,10,9,8,7,6,5,4,67;
      (field:(A)ring->bool) (f:(A)ring) /\
      (ring_sub:(A)ring->A->A->A) (f:(A)ring)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_sub:(A)ring->A->A->A) (f:(A)ring)
      ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_sub:(A)ring->A->A->A) (f:(A)ring)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_sub:(A)ring->A->A->A) (f:(A)ring)
      ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      ~((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))) =
        (ring_0:(A)ring->A) (f:(A)ring) \/
        (ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
         ((ring_add:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
         ((ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_1:(A)ring->A) (f:(A)ring))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))) =
        (ring_0:(A)ring->A) (f:(A)ring)) /\
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) =
      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
       (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) [69]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,14,13,12,11,10,9,8,7,6,5,4,68;
      (ring_div:(A)ring->A->A->A) (f:(A)ring)
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
      ((ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A))))))))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y3:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (x3:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))
      ((ring_div:(A)ring->A->A->A) (f:(A)ring)
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A) (y3:A))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y2:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))))))))) =
      (ring_div:(A)ring->A->A->A) (f:(A)ring)
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_div:(A)ring->A->A->A) (f:(A)ring)
         ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_1:(A)ring->A) (f:(A)ring))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
       (y3:A))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      (x3:A))))
      ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (x2:A)))
       ((ring_add:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_div:(A)ring->A->A->A) (f:(A)ring)
        ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A) (y2:A))
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
        ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A) (x2:A))))
       ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (y1:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x2:A) (y2:A)))))))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (x3:A) (y3:A)))))) [70]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"field f /\\\\\\n     x1 IN ring_carrier f /\\\\ y1 IN ring_carrier f /\\\\\\n     x2 IN ring_carrier f /\\\\ y2 IN ring_carrier f /\\\\\\n     ~(y1 = ring_0 f \\\\/ y2 = ring_0 f) /\\\\\\n     ring_mul f x1 y2 = ring_mul f x2 y1\\n     ==> ring_div f x1 y1 = ring_div f x2 y2\"),\n      FIELD_TAC) in\nMATCH_MP_TAC lemma"),16,15,14,13,12,11,10,9,8,7,6,5,4,69;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,49,70;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(f:(A)ring) (a:A) (d:A) (p1:A) (p2:A) (p1':A) (p2':A) (p1'':A) (p2'':A).
      (field:(A)ring->bool) (f:(A)ring) /\
      (a:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (d:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (edwards_nonsingular:(A)ring#A#A->bool) ((f:(A)ring),(a:A),(d:A)) /\
      ((p1:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (p2:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (p1:A) 2))
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (p2:A) 2) =
       (ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (p1:A) 2)
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (p2:A) 2)))) /\
      ((p1':A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (p2':A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
       (ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (p1':A) 2))
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (p2':A) 2) =
       (ring_add:(A)ring->A->A->A) (f:(A)ring)
       ((ring_1:(A)ring->A) (f:(A)ring))
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
       ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
        ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (p1':A) 2)
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (p2':A) 2)))) /\
      (p1'':A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (p2'':A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_add:(A)ring->A->A->A) (f:(A)ring)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
      ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (p1'':A) 2))
      ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (p2'':A) 2) =
      (ring_add:(A)ring->A->A->A) (f:(A)ring)
      ((ring_1:(A)ring->A) (f:(A)ring))
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
      ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
       ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (p1'':A) 2)
      ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (p2'':A) 2)))
      ==> (ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A) (p2'':A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p1'':A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1'':A) (p2'':A))))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A)
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p2'':A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A) (p1'':A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1'':A) (p2'':A)))))))))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p2'':A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A) (p1'':A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1'':A) (p2'':A)))))))
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A) (p2'':A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p1'':A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1'':A) (p2'':A)))))))))))) =
          (ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_add:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A) (p2':A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A) (p1':A)))
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p2':A)))))))
           (p2'':A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A) (p2':A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A) (p1':A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p2':A)))))))
          (p1'':A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A) (p2':A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A) (p1':A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p2':A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A) (p2':A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A) (p1':A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p2':A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1'':A) (p2'':A)))))) /\
          (ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A) (p2'':A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p1'':A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1'':A) (p2'':A))))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A)
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p2'':A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A) (p1'':A)))
          ((ring_add:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1'':A) (p2'':A))))))))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p2'':A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A) (p1'':A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1'':A) (p2'':A)))))))
          ((ring_div:(A)ring->A->A->A) (f:(A)ring)
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A) (p2'':A))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p1'':A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2':A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1'':A) (p2'':A)))))))))))) =
          (ring_div:(A)ring->A->A->A) (f:(A)ring)
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
            ((ring_div:(A)ring->A->A->A) (f:(A)ring)
             ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A) (p2':A))
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A) (p1':A))))
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_1:(A)ring->A) (f:(A)ring))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p2':A)))))))
           (p2'':A))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A) (p2':A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A) (p1':A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p2':A)))))))
          (p1'':A))))
          ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
           ((ring_1:(A)ring->A) (f:(A)ring))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_add:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A) (p2':A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A) (p1':A)))
           ((ring_add:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p2':A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
           ((ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A) (p2':A))
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (a:A)
            ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A) (p1':A))))
           ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
            ((ring_1:(A)ring->A) (f:(A)ring))
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (d:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p2:A)
           ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1':A) (p2':A)))))))
          ((ring_mul:(A)ring->A->A->A) (f:(A)ring) (p1'':A) (p2'':A)))))) [71] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "f:A ring";
  parse_term "a:A";
  parse_term "d:A";
  parse_term "x1:A";
  parse_term "y1:A";
  parse_term "x2:A";
  parse_term "y2:A";
  parse_term "x3:A";
  parse_term "y3:A"]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM; edwards_curve; edwards_add; PAIR_EQ]),71;
|miz})));;

let EDWARDS_GROUP = Miz3_inline.prove
 (`!f a (d:A).
      field f /\
      a IN ring_carrier f /\ d IN ring_carrier f /\
      edwards_nonsingular(f,a,d)
      ==> group_carrier(edwards_group(f,a,d)) = edwards_curve(f,a,d) /\
          group_id(edwards_group(f,a,d)) = edwards_0(f,a,d) /\
          group_inv(edwards_group(f,a,d)) = edwards_neg(f,a,d) /\
          group_mul(edwards_group(f,a,d)) = edwards_add(f,a,d)`,
  ("@binding:EC/edwards.ml:284:4:EDWARDS_GROUP:0", {miz|!(f:(A)ring) a d. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d)
==> group_carrier (edwards_group (f,a,d)) = edwards_curve (f,a,d) /\
    group_id (edwards_group (f,a,d)) = edwards_0 (f,a,d) /\
    group_inv (edwards_group (f,a,d)) = edwards_neg (f,a,d) /\
    group_mul (edwards_group (f,a,d)) = edwards_add (f,a,d))
proof
  let f be (A)ring;
  let a d be A;
  assume field f /\
  a IN ring_carrier f /\
  d IN ring_carrier f /\
  edwards_nonsingular (f,a,d) [hyp];
  edwards_0 (f,a,d) IN edwards_curve (f,a,d) [branch]
  proof
    ring_0 f IN ring_carrier f /\
    ring_1 f IN ring_carrier f /\
    ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2))
    (ring_pow f (ring_1 f) 2) =
    ring_add f (ring_1 f)
    (ring_mul f d
    (ring_mul f (ring_pow f (ring_0 f) 2) (ring_pow f (ring_1 f) 2))) [sufficient4] by (REWRITE_TAC [RING_0; RING_1] THEN RING_TAC), hyp;
    edwards_curve (f,a,d) (edwards_0 (f,a,d)) [sufficient3] by REWRITE_TAC [edwards_curve; edwards_0], sufficient4;
  qed by REWRITE_TAC [IN], sufficient3;
  forall x.
      x IN edwards_curve (f,a,d)
      ==> edwards_neg (f,a,d) x IN edwards_curve (f,a,d) [branch2] by (REWRITE_TAC [IN] THEN ASM_SIMP_TAC [EDWARDS_CURVE_NEG; FIELD_IMP_INTEGRAL_DOMAIN]), hyp;
  forall x y.
      x IN edwards_curve (f,a,d) /\ y IN edwards_curve (f,a,d)
      ==> edwards_add (f,a,d) x y IN edwards_curve (f,a,d) [branch3] by (REWRITE_TAC [IN] THEN ASM_SIMP_TAC [EDWARDS_CURVE_ADD]), hyp;
  forall x y z.
      x IN edwards_curve (f,a,d) /\
      y IN edwards_curve (f,a,d) /\
      z IN edwards_curve (f,a,d)
      ==> edwards_add (f,a,d) x (edwards_add (f,a,d) y z) =
          edwards_add (f,a,d) (edwards_add (f,a,d) x y) z [branch4] by (REWRITE_TAC [IN] THEN ASM_SIMP_TAC [EDWARDS_ADD_ASSOC]), hyp;
  forall x.
      x IN edwards_curve (f,a,d)
      ==> edwards_add (f,a,d) (edwards_0 (f,a,d)) x = x /\
          edwards_add (f,a,d) x (edwards_0 (f,a,d)) = x [branch5] by (REWRITE_TAC [IN] THEN ASM_MESON_TAC [EDWARDS_ADD_LID; EDWARDS_ADD_SYM; EDWARDS_CURVE_0]), hyp;
  forall x.
      x IN edwards_curve (f,a,d)
      ==> edwards_add (f,a,d) (edwards_neg (f,a,d) x) x =
          edwards_0 (f,a,d) /\
          edwards_add (f,a,d) x (edwards_neg (f,a,d) x) =
          edwards_0 (f,a,d) [branch6] by (REWRITE_TAC [IN] THEN ASM_MESON_TAC
    [EDWARDS_ADD_LNEG;
    EDWARDS_ADD_SYM;
    EDWARDS_CURVE_NEG;
    FIELD_IMP_INTEGRAL_DOMAIN]), hyp;
  edwards_0 (f,a,d) IN edwards_curve (f,a,d) /\
  (forall x.
       x IN edwards_curve (f,a,d)
       ==> edwards_neg (f,a,d) x IN edwards_curve (f,a,d)) /\
  (forall x y.
       x IN edwards_curve (f,a,d) /\ y IN edwards_curve (f,a,d)
       ==> edwards_add (f,a,d) x y IN edwards_curve (f,a,d)) /\
  (forall x y z.
       x IN edwards_curve (f,a,d) /\
       y IN edwards_curve (f,a,d) /\
       z IN edwards_curve (f,a,d)
       ==> edwards_add (f,a,d) x (edwards_add (f,a,d) y z) =
           edwards_add (f,a,d) (edwards_add (f,a,d) x y) z) /\
  (forall x.
       x IN edwards_curve (f,a,d)
       ==> edwards_add (f,a,d) (edwards_0 (f,a,d)) x = x /\
           edwards_add (f,a,d) x (edwards_0 (f,a,d)) = x) /\
  (forall x.
       x IN edwards_curve (f,a,d)
       ==> edwards_add (f,a,d) (edwards_neg (f,a,d) x) x =
           edwards_0 (f,a,d) /\
           edwards_add (f,a,d) x (edwards_neg (f,a,d) x) =
           edwards_0 (f,a,d)) [sufficient2] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3, branch4, branch5, branch6;
  group_operations (edwards_group (f,a,d)) =
  edwards_curve (f,a,d),
  edwards_0 (f,a,d),
  edwards_neg (f,a,d),
  edwards_add (f,a,d) [sufficient] by REWRITE_TAC [edwards_group; GSYM (CONJUNCT2 group_tybij)], sufficient2;
qed by REWRITE_TAC [group_carrier; group_id; group_inv; group_mul; GSYM PAIR_EQ], sufficient;
|miz}));;

let ABELIAN_EDWARDS_GROUP = Miz3_inline.prove
 (`!f a (d:A).
      field f /\
      a IN ring_carrier f /\ d IN ring_carrier f /\
      edwards_nonsingular(f,a,d)
      ==> abelian_group(edwards_group(f,a,d))`,
  ("@binding:EC/edwards.ml:309:4:ABELIAN_EDWARDS_GROUP:0", {miz|!(f:(A)ring) a d. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d)
==> abelian_group (edwards_group (f,a,d)))
proof
  let f be (A)ring;
  let a d be A;
  assume field f /\
  a IN ring_carrier f /\
  d IN ring_carrier f /\
  edwards_nonsingular (f,a,d) [hyp];
  forall x y.
      x IN edwards_curve (f,a,d) /\ y IN edwards_curve (f,a,d)
      ==> edwards_add (f,a,d) x y = edwards_add (f,a,d) y x [sufficient] by (REWRITE_TAC [IN] THEN ASM_MESON_TAC [EDWARDS_ADD_SYM]), hyp;
qed by ASM_SIMP_TAC [abelian_group; EDWARDS_GROUP], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Characterizing low-order points on an Edwards curve.                      *)
(* ------------------------------------------------------------------------- *)

let EDWARDS_GROUP_ELEMENT_ORDER_EQ_2 = Miz3_inline.prove
 (`!f (a:A) d p.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular (f,a,d) /\
        p IN group_carrier (edwards_group(f,a,d))
        ==> (group_element_order (edwards_group(f,a,d)) p = 2 <=>
             p = (ring_0 f,ring_neg f (ring_1 f)))`,
  ("@binding:EC/edwards.ml:322:4:EDWARDS_GROUP_ELEMENT_ORDER_EQ_2:0", {miz|!(f:(A)ring) a d p. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d) /\
p IN group_carrier (edwards_group (f,a,d))
==> (group_element_order (edwards_group (f,a,d)) p = 2 <=>
     p = ring_0 f,ring_neg f (ring_1 f)))
proof
  let f be (A)ring;
  let a d be A;
  field f
  ==> ~(ring_char f divides 2)
  ==> a IN ring_carrier f
  ==> d IN ring_carrier f
  ==> edwards_nonsingular (f,a,d)
  ==> (forall p.
           p IN group_carrier (edwards_group (f,a,d))
           ==> (group_element_order (edwards_group (f,a,d)) p = 2 <=>
                p = ring_0 f,ring_neg f (ring_1 f))) [sufficient2]
  proof
    assume field f [hyp];
    assume ~(ring_char f divides 2) [hyp2];
    assume a IN ring_carrier f [hyp3];
    assume d IN ring_carrier f [hyp4];
    assume edwards_nonsingular (f,a,d) [hyp5];
    forall p1 p2.
        edwards_curve (f,a,d) (p1,p2)
        ==> (~(p1 = ring_0 f /\ p2 = ring_1 f) /\ ring_neg f p1 = p1 <=>
             p1 = ring_0 f /\ p2 = ring_neg f (ring_1 f)) [sufficient5] by (REWRITE_TAC [edwards_curve] THEN FIELD_TAC), hyp, hyp2, hyp3, hyp4, hyp5;
    forall p.
        p IN edwards_curve (f,a,d)
        ==> (~(p = edwards_0 (f,a,d)) /\ edwards_neg (f,a,d) p = p <=>
             p = ring_0 f,ring_neg f (ring_1 f)) [sufficient4] by REWRITE_TAC [FORALL_PAIR_THM; edwards_0; edwards_neg; PAIR_EQ; IN], sufficient5;
    forall p.
        p IN group_carrier (edwards_group (f,a,d))
        ==> (~(p = group_id (edwards_group (f,a,d))) /\
             group_inv (edwards_group (f,a,d)) p = p <=>
             p = ring_0 f,ring_neg f (ring_1 f)) [sufficient3] by ASM_SIMP_TAC [EDWARDS_GROUP; IMP_CONJ], hyp, hyp2, hyp3, hyp4, hyp5, sufficient4;
  qed by ASM_SIMP_TAC [GROUP_ELEMENT_ORDER_EQ_2_ALT], hyp, hyp2, hyp3, hyp4, hyp5, sufficient3;
  forall p.
      field f /\
      ~(ring_char f divides 2) /\
      a IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_nonsingular (f,a,d) /\
      p IN group_carrier (edwards_group (f,a,d))
      ==> (group_element_order (edwards_group (f,a,d)) p = 2 <=>
           p = ring_0 f,ring_neg f (ring_1 f)) [sufficient] by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient2;
qed by REWRITE_TAC [FIELD_CHAR_NOT2], sufficient;
|miz}));;

let EDWARDS_GROUP_ELEMENT_ORDER_EQ_4_EQUIV = Miz3_inline.prove
 (`!f (a:A) d x y.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular (f,a,d) /\
        (x,y) IN group_carrier (edwards_group(f,a,d))
        ==> (group_element_order (edwards_group(f,a,d)) (x,y) = 4 <=>
             ring_mul f a (ring_pow f x 2) = ring_1 f /\ y = ring_0 f)`,
  ("@binding:EC/edwards.ml:337:4:EDWARDS_GROUP_ELEMENT_ORDER_EQ_4_EQUIV:0", {miz|!(f:(A)ring) a d x y. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d) /\
x,y IN group_carrier (edwards_group (f,a,d))
==> (group_element_order (edwards_group (f,a,d)) (x,y) = 4 <=>
     ring_mul f a (ring_pow f x 2) = ring_1 f /\ y = ring_0 f))
proof
  forall (f :(A)ring) a d x y.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      edwards_nonsingular ((f :(A)ring),a,d) /\
      x,y IN group_carrier (edwards_group ((f :(A)ring),a,d))
      ==> (group_pow (edwards_group ((f :(A)ring),a,d)) (x,y) 2 =
           ring_0 (f :(A)ring),
           ring_neg (f :(A)ring) (ring_1 (f :(A)ring)) <=>
           ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) x 2) =
           ring_1 (f :(A)ring) /\
           y = ring_0 (f :(A)ring)) [sufficient3]
  proof
    let f be (A)ring;
    let a d be A;
    field f
    ==> ~(ring_char f divides 2)
    ==> a IN ring_carrier f
    ==> d IN ring_carrier f
    ==> edwards_nonsingular (f,a,d)
    ==> (forall x y.
             x,y IN group_carrier (edwards_group (f,a,d))
             ==> (group_pow (edwards_group (f,a,d)) (x,y) 2 =
                  ring_0 f,ring_neg f (ring_1 f) <=>
                  ring_mul f a (ring_pow f x 2) = ring_1 f /\ y = ring_0 f)) [sufficient5]
    proof
      assume field f [hyp];
      assume ~(ring_char f divides 2) [hyp2];
      assume a IN ring_carrier f [hyp3];
      assume d IN ring_carrier f [hyp4];
      assume edwards_nonsingular (f,a,d) [hyp5];
      forall x y.
          x IN ring_carrier f /\
          y IN ring_carrier f /\
          ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
          ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2)))
          ==> (ring_div f (ring_add f (ring_mul f x y) (ring_mul f y x))
               (ring_add f (ring_1 f)
               (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y))))) =
               ring_0 f /\
               ring_div f
               (ring_sub f (ring_mul f y y) (ring_mul f a (ring_mul f x x)))
               (ring_sub f (ring_1 f)
               (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y))))) =
               ring_neg f (ring_1 f) <=>
               ring_mul f a (ring_pow f x 2) = ring_1 f /\ y = ring_0 f) [sufficient9]
      proof
        let x y be A;
        assume x IN ring_carrier f /\
        y IN ring_carrier f /\
        ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
        ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2))) [hyp6];
        (field f /\
         a IN ring_carrier f /\
         d IN ring_carrier f /\
         edwards_nonsingular (f,a,d) /\
         edwards_curve (f,a,d) (x,y) /\
         edwards_curve (f,a,d) (x,y)
         ==> ~(ring_add f (ring_1 f)
               (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y)))) =
               ring_0 f) /\
             ~(ring_sub f (ring_1 f)
               (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y)))) =
               ring_0 f))
        ==> (ring_div f (ring_add f (ring_mul f x y) (ring_mul f y x))
             (ring_add f (ring_1 f)
             (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y))))) =
             ring_0 f /\
             ring_div f
             (ring_sub f (ring_mul f y y) (ring_mul f a (ring_mul f x x)))
             (ring_sub f (ring_1 f)
             (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y))))) =
             ring_neg f (ring_1 f) <=>
             ring_mul f a (ring_pow f x 2) = ring_1 f /\ y = ring_0 f) [sufficient10] by (ASM_REWRITE_TAC [edwards_curve] THEN FIELD_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
      qed by MP_TAC
        (ISPECL
           [`f:A ring`;
           `a:A`;
           `d:A`;
           `x:A`;
           `y:A`;
           `x:A`;
           `y:A`] EDWARDS_NONSINGULAR_DENOMINATORS), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient10;
      forall x y.
          edwards_curve (f,a,d) (x,y)
          ==> (edwards_add (f,a,d) (x,y) (x,y) =
               ring_0 f,ring_neg f (ring_1 f) <=>
               ring_mul f a (ring_pow f x 2) = ring_1 f /\ y = ring_0 f) [sufficient8] by REWRITE_TAC [edwards_curve; edwards_add; PAIR_EQ], sufficient9;
      forall x y.
          x,y IN edwards_curve (f,a,d)
          ==> (edwards_add (f,a,d) (x,y) (x,y) =
               ring_0 f,ring_neg f (ring_1 f) <=>
               ring_mul f a (ring_pow f x 2) = ring_1 f /\ y = ring_0 f) [sufficient7] by REWRITE_TAC [IN], sufficient8;
      forall x y.
          x,y IN group_carrier (edwards_group (f,a,d))
          ==> (group_mul (edwards_group (f,a,d)) (x,y) (x,y) =
               ring_0 f,ring_neg f (ring_1 f) <=>
               ring_mul f a (ring_pow f x 2) = ring_1 f /\ y = ring_0 f) [sufficient6] by ASM_SIMP_TAC [EDWARDS_GROUP], hyp, hyp2, hyp3, hyp4, hyp5, sufficient7;
    qed by ASM_SIMP_TAC [GROUP_POW_2; FORALL_PAIR_THM], hyp, hyp2, hyp3, hyp4, hyp5, sufficient6;
    forall x y.
        field f /\
        ~(ring_char f divides 2) /\
        a IN ring_carrier f /\
        d IN ring_carrier f /\
        edwards_nonsingular (f,a,d) /\
        x,y IN group_carrier (edwards_group (f,a,d))
        ==> (group_pow (edwards_group (f,a,d)) (x,y) 2 =
             ring_0 f,ring_neg f (ring_1 f) <=>
             ring_mul f a (ring_pow f x 2) = ring_1 f /\ y = ring_0 f) [sufficient4] by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient5;
  qed by REWRITE_TAC [FIELD_CHAR_NOT2], sufficient4;
  forall (f :(A)ring) a d x y.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      edwards_nonsingular ((f :(A)ring),a,d) /\
      x,y IN group_carrier (edwards_group ((f :(A)ring),a,d))
      ==> (group_element_order (edwards_group ((f :(A)ring),a,d))
           (group_pow (edwards_group ((f :(A)ring),a,d)) (x,y) 2) =
           2 <=>
           ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) x 2) =
           ring_1 (f :(A)ring) /\
           y = ring_0 (f :(A)ring)) [sufficient2] by SIMP_TAC [EDWARDS_GROUP_ELEMENT_ORDER_EQ_2; GROUP_POW], sufficient3;
  forall (f :(A)ring) a d x y.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      edwards_nonsingular ((f :(A)ring),a,d) /\
      x,y IN group_carrier (edwards_group ((f :(A)ring),a,d))
      ==> (group_element_order (edwards_group ((f :(A)ring),a,d)) (x,y) =
           2 * 2 <=>
           ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) x 2) =
           ring_1 (f :(A)ring) /\
           y = ring_0 (f :(A)ring)) [sufficient] by SIMP_TAC [GROUP_ELEMENT_ORDER_EQ_MUL; DIVIDES_2; ARITH_EQ; ARITH_EVEN], sufficient2;
qed by REWRITE_TAC [ARITH_RULE `4 = 2 * 2`], sufficient;
|miz}));;

let EDWARDS_GROUP_ELEMENT_ORDER_EQ_4 = Miz3_inline.prove
 (`!f (a:A) d a' p.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        a' IN ring_carrier f /\ ring_mul f a (ring_pow f a' 2) = ring_1 f /\
        edwards_nonsingular (f,a,d) /\
        p IN group_carrier (edwards_group(f,a,d))
        ==> (group_element_order (edwards_group(f,a,d)) p = 4 <=>
             p = (a',ring_0 f) \/ p = (ring_neg f a',ring_0 f))`,
  ("@binding:EC/edwards.ml:358:4:EDWARDS_GROUP_ELEMENT_ORDER_EQ_4:0", {miz|!(f:(A)ring) a d a' p. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
d IN ring_carrier f /\
a' IN ring_carrier f /\
ring_mul f a (ring_pow f a' 2) = ring_1 f /\
edwards_nonsingular (f,a,d) /\
p IN group_carrier (edwards_group (f,a,d))
==> (group_element_order (edwards_group (f,a,d)) p = 4 <=>
     p = a',ring_0 f \/ p = ring_neg f a',ring_0 f))
proof
  forall (f :(A)ring) a d a' p.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      a' IN ring_carrier (f :(A)ring) /\
      ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) a' 2) =
      ring_1 (f :(A)ring) /\
      edwards_nonsingular ((f :(A)ring),a,d) /\
      p IN group_carrier (edwards_group ((f :(A)ring),a,d))
      ==> (group_pow (edwards_group ((f :(A)ring),a,d)) p 2 =
           ring_0 (f :(A)ring),
           ring_neg (f :(A)ring) (ring_1 (f :(A)ring)) <=>
           p = a',ring_0 (f :(A)ring) \/
           p = ring_neg (f :(A)ring) a',ring_0 (f :(A)ring)) [sufficient3]
  proof
    let f be (A)ring;
    let a d a' be A;
    field f
    ==> ~(ring_char f divides 2)
    ==> a IN ring_carrier f
    ==> d IN ring_carrier f
    ==> a' IN ring_carrier f
    ==> ring_mul f a (ring_pow f a' 2) = ring_1 f
    ==> edwards_nonsingular (f,a,d)
    ==> (forall p.
             p IN group_carrier (edwards_group (f,a,d))
             ==> (group_pow (edwards_group (f,a,d)) p 2 =
                  ring_0 f,ring_neg f (ring_1 f) <=>
                  p = a',ring_0 f \/ p = ring_neg f a',ring_0 f)) [sufficient5]
    proof
      assume field f [hyp];
      assume ~(ring_char f divides 2) [hyp2];
      assume a IN ring_carrier f [hyp3];
      assume d IN ring_carrier f [hyp4];
      assume a' IN ring_carrier f [hyp5];
      assume ring_mul f a (ring_pow f a' 2) = ring_1 f [hyp6];
      assume edwards_nonsingular (f,a,d) [hyp7];
      now [sufficient10]
        let x y be A;
        thus x IN ring_carrier f /\
        y IN ring_carrier f /\
        ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
        ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2)))
        ==> (ring_div f (ring_add f (ring_mul f x y) (ring_mul f y x))
             (ring_add f (ring_1 f)
             (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y))))) =
             ring_0 f /\
             ring_div f
             (ring_sub f (ring_mul f y y) (ring_mul f a (ring_mul f x x)))
             (ring_sub f (ring_1 f)
             (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y))))) =
             ring_neg f (ring_1 f) <=>
             x = a' /\ y = ring_0 f \/ x = ring_neg f a' /\ y = ring_0 f)
        proof
          assume x IN ring_carrier f /\
          y IN ring_carrier f /\
          ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
          ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2))) [hyp8];
          (field f /\
           a IN ring_carrier f /\
           d IN ring_carrier f /\
           edwards_nonsingular (f,a,d) /\
           edwards_curve (f,a,d) (x,y) /\
           edwards_curve (f,a,d) (x,y)
           ==> ~(ring_add f (ring_1 f)
                 (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y)))) =
                 ring_0 f) /\
               ~(ring_sub f (ring_1 f)
                 (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y)))) =
                 ring_0 f))
          ==> (ring_div f (ring_add f (ring_mul f x y) (ring_mul f y x))
               (ring_add f (ring_1 f)
               (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y))))) =
               ring_0 f /\
               ring_div f
               (ring_sub f (ring_mul f y y) (ring_mul f a (ring_mul f x x)))
               (ring_sub f (ring_1 f)
               (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y))))) =
               ring_neg f (ring_1 f) <=>
               x = a' /\ y = ring_0 f \/ x = ring_neg f a' /\ y = ring_0 f) [sufficient11] by (ASM_REWRITE_TAC [edwards_curve] THEN FIELD_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
        qed by MP_TAC
          (ISPECL
             [`f:A ring`;
             `a:A`;
             `d:A`;
             `x:A`;
             `y:A`;
             `x:A`;
             `y:A`] EDWARDS_NONSINGULAR_DENOMINATORS), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient11;
      end;
      forall p1 p2.
          p1 IN ring_carrier f /\
          p2 IN ring_carrier f /\
          ring_add f (ring_mul f a (ring_pow f p1 2)) (ring_pow f p2 2) =
          ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f (ring_pow f p1 2) (ring_pow f p2 2)))
          ==> (ring_div f (ring_add f (ring_mul f p1 p2) (ring_mul f p2 p1))
               (ring_add f (ring_1 f)
               (ring_mul f d
               (ring_mul f p1 (ring_mul f p2 (ring_mul f p1 p2))))) =
               ring_0 f /\
               ring_div f
               (ring_sub f (ring_mul f p2 p2)
               (ring_mul f a (ring_mul f p1 p1)))
               (ring_sub f (ring_1 f)
               (ring_mul f d
               (ring_mul f p1 (ring_mul f p2 (ring_mul f p1 p2))))) =
               ring_neg f (ring_1 f) <=>
               p1 = a' /\ p2 = ring_0 f \/
               p1 = ring_neg f a' /\ p2 = ring_0 f) [sufficient9] by MAP_EVERY X_GEN_TAC [`x:A`; `y:A`], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient10;
      forall p1 p2.
          edwards_curve (f,a,d) (p1,p2)
          ==> (edwards_add (f,a,d) (p1,p2) (p1,p2) =
               ring_0 f,ring_neg f (ring_1 f) <=>
               p1,p2 = a',ring_0 f \/ p1,p2 = ring_neg f a',ring_0 f) [sufficient8] by REWRITE_TAC [edwards_curve; edwards_add; PAIR_EQ], sufficient9;
      forall p1 p2.
          p1,p2 IN edwards_curve (f,a,d)
          ==> (edwards_add (f,a,d) (p1,p2) (p1,p2) =
               ring_0 f,ring_neg f (ring_1 f) <=>
               p1,p2 = a',ring_0 f \/ p1,p2 = ring_neg f a',ring_0 f) [sufficient7] by REWRITE_TAC [IN], sufficient8;
      forall p1 p2.
          p1,p2 IN group_carrier (edwards_group (f,a,d))
          ==> (group_mul (edwards_group (f,a,d)) (p1,p2) (p1,p2) =
               ring_0 f,ring_neg f (ring_1 f) <=>
               p1,p2 = a',ring_0 f \/ p1,p2 = ring_neg f a',ring_0 f) [sufficient6] by ASM_SIMP_TAC [EDWARDS_GROUP], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient7;
    qed by ASM_SIMP_TAC [GROUP_POW_2; FORALL_PAIR_THM], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient6;
    forall p.
        field f /\
        ~(ring_char f divides 2) /\
        a IN ring_carrier f /\
        d IN ring_carrier f /\
        a' IN ring_carrier f /\
        ring_mul f a (ring_pow f a' 2) = ring_1 f /\
        edwards_nonsingular (f,a,d) /\
        p IN group_carrier (edwards_group (f,a,d))
        ==> (group_pow (edwards_group (f,a,d)) p 2 =
             ring_0 f,ring_neg f (ring_1 f) <=>
             p = a',ring_0 f \/ p = ring_neg f a',ring_0 f) [sufficient4] by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient5;
  qed by REWRITE_TAC [FIELD_CHAR_NOT2], sufficient4;
  forall (f :(A)ring) a d a' p.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      a' IN ring_carrier (f :(A)ring) /\
      ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) a' 2) =
      ring_1 (f :(A)ring) /\
      edwards_nonsingular ((f :(A)ring),a,d) /\
      p IN group_carrier (edwards_group ((f :(A)ring),a,d))
      ==> (group_element_order (edwards_group ((f :(A)ring),a,d))
           (group_pow (edwards_group ((f :(A)ring),a,d)) p 2) =
           2 <=>
           p = a',ring_0 (f :(A)ring) \/
           p = ring_neg (f :(A)ring) a',ring_0 (f :(A)ring)) [sufficient2] by SIMP_TAC [EDWARDS_GROUP_ELEMENT_ORDER_EQ_2; GROUP_POW], sufficient3;
  forall (f :(A)ring) a d a' p.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      a' IN ring_carrier (f :(A)ring) /\
      ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) a' 2) =
      ring_1 (f :(A)ring) /\
      edwards_nonsingular ((f :(A)ring),a,d) /\
      p IN group_carrier (edwards_group ((f :(A)ring),a,d))
      ==> (group_element_order (edwards_group ((f :(A)ring),a,d)) p =
           2 * 2 <=>
           p = a',ring_0 (f :(A)ring) \/
           p = ring_neg (f :(A)ring) a',ring_0 (f :(A)ring)) [sufficient] by SIMP_TAC [GROUP_ELEMENT_ORDER_EQ_MUL; DIVIDES_2; ARITH_EQ; ARITH_EVEN], sufficient2;
qed by REWRITE_TAC [ARITH_RULE `4 = 2 * 2`], sufficient;
|miz}));;

let EDWARDS_GROUP_ELEMENT_ORDER_EQ_8_EQUIV = Miz3_inline.prove
 (`!f (a:A) d x y.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular (f,a,d) /\
        (x,y) IN group_carrier (edwards_group(f,a,d))
        ==> (group_element_order (edwards_group(f,a,d)) (x,y) = 8 <=>
             ring_mul f a (ring_pow f x 2) = ring_pow f y 2 /\
             ring_mul f (ring_of_num f 4)
                        (ring_mul f (ring_pow f a 2) (ring_pow f x 4)) =
             ring_pow f (ring_add f (ring_1 f)
                          (ring_mul f a (ring_mul f d (ring_pow f x 4)))) 2)`,
  ("@binding:EC/edwards.ml:380:4:EDWARDS_GROUP_ELEMENT_ORDER_EQ_8_EQUIV:0", {miz|!(f:(A)ring) a d x y. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d) /\
x,y IN group_carrier (edwards_group (f,a,d))
==> (group_element_order (edwards_group (f,a,d)) (x,y) = 8 <=>
     ring_mul f a (ring_pow f x 2) = ring_pow f y 2 /\
     ring_mul f (ring_of_num f 4)
     (ring_mul f (ring_pow f a 2) (ring_pow f x 4)) =
     ring_pow f
     (ring_add f (ring_1 f)
     (ring_mul f a (ring_mul f d (ring_pow f x 4))))
     2))
proof
  forall (f :(A)ring) a d x y.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      edwards_nonsingular ((f :(A)ring),a,d) /\
      x,y IN group_carrier (edwards_group ((f :(A)ring),a,d))
      ==> (ring_mul (f :(A)ring) a
           (ring_pow (f :(A)ring)
            (FST (group_pow (edwards_group ((f :(A)ring),a,d)) (x,y) 2))
           2) =
           ring_1 (f :(A)ring) /\
           SND (group_pow (edwards_group ((f :(A)ring),a,d)) (x,y) 2) =
           ring_0 (f :(A)ring) <=>
           ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) x 2) =
           ring_pow (f :(A)ring) y 2 /\
           ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 4)
           (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) a 2)
           (ring_pow (f :(A)ring) x 4)) =
           ring_pow (f :(A)ring)
           (ring_add (f :(A)ring) (ring_1 (f :(A)ring))
           (ring_mul (f :(A)ring) a
           (ring_mul (f :(A)ring) d (ring_pow (f :(A)ring) x 4))))
           2) [sufficient3]
  proof
    let f be (A)ring;
    let a d be A;
    field f
    ==> ~(ring_char f divides 2)
    ==> a IN ring_carrier f
    ==> d IN ring_carrier f
    ==> edwards_nonsingular (f,a,d)
    ==> (forall x y.
             x,y IN group_carrier (edwards_group (f,a,d))
             ==> (ring_mul f a
                  (ring_pow f
                   (FST (group_pow (edwards_group (f,a,d)) (x,y) 2))
                  2) =
                  ring_1 f /\
                  SND (group_pow (edwards_group (f,a,d)) (x,y) 2) =
                  ring_0 f <=>
                  ring_mul f a (ring_pow f x 2) = ring_pow f y 2 /\
                  ring_mul f (ring_of_num f 4)
                  (ring_mul f (ring_pow f a 2) (ring_pow f x 4)) =
                  ring_pow f
                  (ring_add f (ring_1 f)
                  (ring_mul f a (ring_mul f d (ring_pow f x 4))))
                  2)) [sufficient5]
    proof
      assume field f [hyp];
      assume ~(ring_char f divides 2) [hyp2];
      assume a IN ring_carrier f [hyp3];
      assume d IN ring_carrier f [hyp4];
      assume edwards_nonsingular (f,a,d) [hyp5];
      forall x y.
          x IN ring_carrier f /\
          y IN ring_carrier f /\
          ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
          ring_add f (ring_1 f)
          (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2)))
          ==> (ring_mul f a
               (ring_pow f
                (ring_div f (ring_add f (ring_mul f x y) (ring_mul f y x))
                (ring_add f (ring_1 f)
                (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y))))))
               2) =
               ring_1 f /\
               ring_div f
               (ring_sub f (ring_mul f y y) (ring_mul f a (ring_mul f x x)))
               (ring_sub f (ring_1 f)
               (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y))))) =
               ring_0 f <=>
               ring_mul f a (ring_pow f x 2) = ring_pow f y 2 /\
               ring_mul f (ring_of_num f 4)
               (ring_mul f (ring_pow f a 2) (ring_pow f x 4)) =
               ring_pow f
               (ring_add f (ring_1 f)
               (ring_mul f a (ring_mul f d (ring_pow f x 4))))
               2) [sufficient9]
      proof
        let x y be A;
        assume x IN ring_carrier f /\
        y IN ring_carrier f /\
        ring_add f (ring_mul f a (ring_pow f x 2)) (ring_pow f y 2) =
        ring_add f (ring_1 f)
        (ring_mul f d (ring_mul f (ring_pow f x 2) (ring_pow f y 2))) [hyp6];
        (field f /\
         a IN ring_carrier f /\
         d IN ring_carrier f /\
         edwards_nonsingular (f,a,d) /\
         edwards_curve (f,a,d) (x,y) /\
         edwards_curve (f,a,d) (x,y)
         ==> ~(ring_add f (ring_1 f)
               (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y)))) =
               ring_0 f) /\
             ~(ring_sub f (ring_1 f)
               (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y)))) =
               ring_0 f))
        ==> (ring_mul f a
             (ring_pow f
              (ring_div f (ring_add f (ring_mul f x y) (ring_mul f y x))
              (ring_add f (ring_1 f)
              (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y))))))
             2) =
             ring_1 f /\
             ring_div f
             (ring_sub f (ring_mul f y y) (ring_mul f a (ring_mul f x x)))
             (ring_sub f (ring_1 f)
             (ring_mul f d (ring_mul f x (ring_mul f y (ring_mul f x y))))) =
             ring_0 f <=>
             ring_mul f a (ring_pow f x 2) = ring_pow f y 2 /\
             ring_mul f (ring_of_num f 4)
             (ring_mul f (ring_pow f a 2) (ring_pow f x 4)) =
             ring_pow f
             (ring_add f (ring_1 f)
             (ring_mul f a (ring_mul f d (ring_pow f x 4))))
             2) [sufficient10] by (ASM_REWRITE_TAC [edwards_curve] THEN FIELD_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
      qed by MP_TAC
        (ISPECL
           [`f:A ring`;
           `a:A`;
           `d:A`;
           `x:A`;
           `y:A`;
           `x:A`;
           `y:A`] EDWARDS_NONSINGULAR_DENOMINATORS), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient10;
      forall x y.
          edwards_curve (f,a,d) (x,y)
          ==> (ring_mul f a
               (ring_pow f (FST (edwards_add (f,a,d) (x,y) (x,y))) 2) =
               ring_1 f /\
               SND (edwards_add (f,a,d) (x,y) (x,y)) = ring_0 f <=>
               ring_mul f a (ring_pow f x 2) = ring_pow f y 2 /\
               ring_mul f (ring_of_num f 4)
               (ring_mul f (ring_pow f a 2) (ring_pow f x 4)) =
               ring_pow f
               (ring_add f (ring_1 f)
               (ring_mul f a (ring_mul f d (ring_pow f x 4))))
               2) [sufficient8] by REWRITE_TAC [edwards_curve; edwards_add; PAIR_EQ], sufficient9;
      forall x y.
          x,y IN edwards_curve (f,a,d)
          ==> (ring_mul f a
               (ring_pow f (FST (edwards_add (f,a,d) (x,y) (x,y))) 2) =
               ring_1 f /\
               SND (edwards_add (f,a,d) (x,y) (x,y)) = ring_0 f <=>
               ring_mul f a (ring_pow f x 2) = ring_pow f y 2 /\
               ring_mul f (ring_of_num f 4)
               (ring_mul f (ring_pow f a 2) (ring_pow f x 4)) =
               ring_pow f
               (ring_add f (ring_1 f)
               (ring_mul f a (ring_mul f d (ring_pow f x 4))))
               2) [sufficient7] by REWRITE_TAC [IN], sufficient8;
      forall x y.
          x,y IN group_carrier (edwards_group (f,a,d))
          ==> (ring_mul f a
               (ring_pow f
                (FST (group_mul (edwards_group (f,a,d)) (x,y) (x,y)))
               2) =
               ring_1 f /\
               SND (group_mul (edwards_group (f,a,d)) (x,y) (x,y)) = ring_0 f <=>
               ring_mul f a (ring_pow f x 2) = ring_pow f y 2 /\
               ring_mul f (ring_of_num f 4)
               (ring_mul f (ring_pow f a 2) (ring_pow f x 4)) =
               ring_pow f
               (ring_add f (ring_1 f)
               (ring_mul f a (ring_mul f d (ring_pow f x 4))))
               2) [sufficient6] by ASM_SIMP_TAC [EDWARDS_GROUP], hyp, hyp2, hyp3, hyp4, hyp5, sufficient7;
    qed by ASM_SIMP_TAC [GROUP_POW_2; FORALL_PAIR_THM], hyp, hyp2, hyp3, hyp4, hyp5, sufficient6;
    forall x y.
        field f /\
        ~(ring_char f divides 2) /\
        a IN ring_carrier f /\
        d IN ring_carrier f /\
        edwards_nonsingular (f,a,d) /\
        x,y IN group_carrier (edwards_group (f,a,d))
        ==> (ring_mul f a
             (ring_pow f (FST (group_pow (edwards_group (f,a,d)) (x,y) 2))
             2) =
             ring_1 f /\
             SND (group_pow (edwards_group (f,a,d)) (x,y) 2) = ring_0 f <=>
             ring_mul f a (ring_pow f x 2) = ring_pow f y 2 /\
             ring_mul f (ring_of_num f 4)
             (ring_mul f (ring_pow f a 2) (ring_pow f x 4)) =
             ring_pow f
             (ring_add f (ring_1 f)
             (ring_mul f a (ring_mul f d (ring_pow f x 4))))
             2) [sufficient4] by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient5;
  qed by REWRITE_TAC [FIELD_CHAR_NOT2], sufficient4;
  forall (f :(A)ring) a d x y.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      edwards_nonsingular ((f :(A)ring),a,d) /\
      x,y IN group_carrier (edwards_group ((f :(A)ring),a,d))
      ==> (group_element_order (edwards_group ((f :(A)ring),a,d))
           (group_pow (edwards_group ((f :(A)ring),a,d)) (x,y) 2) =
           4 <=>
           ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) x 2) =
           ring_pow (f :(A)ring) y 2 /\
           ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 4)
           (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) a 2)
           (ring_pow (f :(A)ring) x 4)) =
           ring_pow (f :(A)ring)
           (ring_add (f :(A)ring) (ring_1 (f :(A)ring))
           (ring_mul (f :(A)ring) a
           (ring_mul (f :(A)ring) d (ring_pow (f :(A)ring) x 4))))
           2) [sufficient2] by SIMP_TAC
    [GROUP_POW;
    REWRITE_RULE [PAIR]
      (GEN_REWRITE_RULE (funpow 3 BINDER_CONV) [FORALL_UNPAIR_THM]
         EDWARDS_GROUP_ELEMENT_ORDER_EQ_4_EQUIV)], sufficient3;
  forall (f :(A)ring) a d x y.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      edwards_nonsingular ((f :(A)ring),a,d) /\
      x,y IN group_carrier (edwards_group ((f :(A)ring),a,d))
      ==> (group_element_order (edwards_group ((f :(A)ring),a,d)) (x,y) =
           2 * 4 <=>
           ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) x 2) =
           ring_pow (f :(A)ring) y 2 /\
           ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 4)
           (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) a 2)
           (ring_pow (f :(A)ring) x 4)) =
           ring_pow (f :(A)ring)
           (ring_add (f :(A)ring) (ring_1 (f :(A)ring))
           (ring_mul (f :(A)ring) a
           (ring_mul (f :(A)ring) d (ring_pow (f :(A)ring) x 4))))
           2) [sufficient] by SIMP_TAC [GROUP_ELEMENT_ORDER_EQ_MUL; DIVIDES_2; ARITH_EQ; ARITH_EVEN], sufficient2;
qed by REWRITE_TAC [ARITH_RULE `8 = 2 * 4`], sufficient;
|miz}));;

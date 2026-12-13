(* ========================================================================= *)
(* Montgomery curves in general, B * y^2 = x^3 + A * x^2 + x.                *)
(* ========================================================================= *)

needs "EC/misc.ml";;

(* ------------------------------------------------------------------------- *)
(* Basic definitions and naive cardinality bounds.                           *)
(* ------------------------------------------------------------------------- *)

let montgomery_point = define
 `(montgomery_point f NONE <=> T) /\
  (montgomery_point f (SOME(x:A,y)) <=>
        x IN ring_carrier f /\ y IN ring_carrier f)`;;

let montgomery_curve = define
 `(montgomery_curve(f:A ring,a:A,b:A) NONE <=> T) /\
  (montgomery_curve(f:A ring,a:A,b:A) (SOME(x,y)) <=>
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_mul f b (ring_pow f y 2) =
        ring_add f (ring_pow f x 3)
                   (ring_add f (ring_mul f a (ring_pow f x 2)) x))`;;

let montgomery_nonsingular = define
 `montgomery_nonsingular (f:A ring,a:A,b:A) <=>
        ~(b = ring_0 f) /\ ~(ring_pow f a 2 = ring_of_num f 4)`;;

let montgomery_neg = define
 `(montgomery_neg (f:A ring,a:A,b:A) NONE = NONE) /\
  (montgomery_neg (f:A ring,a:A,b:A) (SOME(x:A,y)) = SOME(x,ring_neg f y))`;;

let montgomery_add = define
 `(!y. montgomery_add (f:A ring,a:A,b:A) NONE y = y) /\
  (!x. montgomery_add (f:A ring,a:A,b:A) x NONE = x) /\
  (!x1 y1 x2 y2.
        montgomery_add (f:A ring,a:A,b:A) (SOME(x1,y1)) (SOME(x2,y2)) =
        if x1 = x2 then
          if y1 = y2 /\ ~(y1 = ring_0 f) then
            let l = ring_div f
                (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                            (ring_add f (ring_mul f (ring_of_num f 2)
                                                    (ring_mul f a x1))
                                        (ring_of_num f 1)))
                (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) in
            let x3 = ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                                (ring_mul f (ring_of_num f 2) x1) in
            let y3 = ring_sub f (ring_mul f l (ring_sub f x1 x3)) y1 in
            SOME(x3,y3)
          else NONE
        else
          let l = ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
          let x3 = ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                              (ring_add f x1 x2) in
          let y3 = ring_sub f (ring_mul f l (ring_sub f x1 x3)) y1 in
          SOME(x3,y3))`;;

let montgomery_group = define
 `montgomery_group (f:A ring,a:A,b:A) =
        group(montgomery_curve(f,a,b),
              NONE,
              montgomery_neg(f,a,b),
              montgomery_add(f,a,b))`;;

let FINITE_MONTGOMERY_CURVE = Miz3_inline.prove
 (`!f a b:A. field f /\ FINITE(ring_carrier f)
             ==> FINITE(montgomery_curve(f,a,b))`,
  ("@binding:EC/montgomery.ml:64:4:FINITE_MONTGOMERY_CURVE:0", {miz|!(f:(A)ring) a b. (field f /\ FINITE (ring_carrier f)
==> FINITE (montgomery_curve (f,a,b)))
proof
  let f be (A)ring;
  let a b be A;
  assume field f /\ FINITE (ring_carrier f) [hyp];
  exists t. FINITE t /\ montgomery_curve (f,a,b) SUBSET t [sufficient]
  proof
    take IMAGE SOME {x,y | x IN ring_carrier f /\ y IN ring_carrier f} UNION
    {NONE};
    forall p1 p2.
        SOME (p1,p2) IN montgomery_curve (f,a,b)
        ==> p1 IN ring_carrier f /\ p2 IN ring_carrier f \/
            SOME (p1,p2) = NONE [sufficient3] by SIMP_TAC [montgomery_curve; IN];
    montgomery_curve (f,a,b) SUBSET
    IMAGE SOME {x,y | x IN ring_carrier f /\ y IN ring_carrier f} UNION
    {NONE} [sufficient2] by REWRITE_TAC
      [montgomery_curve;
      SUBSET;
      FORALL_OPTION_THM;
      IN_UNION;
      IN_SING;
      IN_IMAGE;
      option_INJ;
      FORALL_PAIR_THM;
      IN_ELIM_PAIR_THM;
      UNWIND_THM1], sufficient3;
  qed by ASM_SIMP_TAC [FINITE_UNION; FINITE_IMAGE; FINITE_SING; FINITE_PRODUCT], hyp, sufficient2;
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let CARD_BOUND_MONTGOMERY_CURVE = Miz3_inline.prove
 (`!f a b:A. field f /\ FINITE(ring_carrier f) /\
             a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)
             ==> CARD(montgomery_curve(f,a,b))
                   <= 2 * CARD(ring_carrier f) + 1`,
  ("@binding:EC/montgomery.ml:77:4:CARD_BOUND_MONTGOMERY_CURVE:0", {miz|!(f:(A)ring) a b. (field f /\
FINITE (ring_carrier f) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
~(b = ring_0 f)
==> CARD (montgomery_curve (f,a,b)) <= 2 * CARD (ring_carrier f) + 1)
proof
  let f be (A)ring;
  let a b be A;
  assume field f /\
  FINITE (ring_carrier f) /\
  a IN ring_carrier f /\
  b IN ring_carrier f /\
  ~(b = ring_0 f) [hyp];
  field f [part] by MESON_TAC, hyp;
  FINITE (ring_carrier f) [part2] by MESON_TAC, hyp;
  a IN ring_carrier f [part3] by MESON_TAC, hyp;
  b IN ring_carrier f [part4] by MESON_TAC, hyp;
  ~(b = ring_0 f) [part5] by MESON_TAC, hyp;
  exists s.
      montgomery_curve (f,a,b) SUBSET s /\
      FINITE s /\
      CARD s <= 2 * CARD (ring_carrier f) + 1 [sufficient]
  proof
    take IMAGE SOME
    {x,y | x IN ring_carrier f /\
           y IN ring_carrier f /\
           ring_pow f y 2 =
           ring_div f
           (ring_add f (ring_pow f x 3)
           (ring_add f (ring_mul f a (ring_pow f x 2)) x))
           b} UNION
    {NONE};
    thus montgomery_curve (f,a,b) SUBSET
    IMAGE SOME
    {x,y | x IN ring_carrier f /\
           y IN ring_carrier f /\
           ring_pow f y 2 =
           ring_div f
           (ring_add f (ring_pow f x 3)
           (ring_add f (ring_mul f a (ring_pow f x 2)) x))
           b} UNION
    {NONE}
    proof
      forall p1 p2.
          SOME (p1,p2) IN montgomery_curve (f,a,b)
          ==> p1 IN ring_carrier f /\
              p2 IN ring_carrier f /\
              ring_pow f p2 2 =
              ring_div f
              (ring_add f (ring_pow f p1 3)
              (ring_add f (ring_mul f a (ring_pow f p1 2)) p1))
              b [sufficient7]
      proof
        let p1 p2 be A;
        p1 IN ring_carrier f /\
        p2 IN ring_carrier f /\
        ring_mul f b (ring_pow f p2 2) =
        ring_add f (ring_pow f p1 3)
        (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)
        ==> p1 IN ring_carrier f /\
            p2 IN ring_carrier f /\
            ring_pow f p2 2 =
            ring_div f
            (ring_add f (ring_pow f p1 3)
            (ring_add f (ring_mul f a (ring_pow f p1 2)) p1))
            b [sufficient9]
        proof
          assume p1 IN ring_carrier f /\
          p2 IN ring_carrier f /\
          ring_mul f b (ring_pow f p2 2) =
          ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_pow f p1 2)) p1) [hyp2];
          p1 IN ring_carrier f [part6] by MESON_TAC, hyp2;
          p2 IN ring_carrier f [part7] by MESON_TAC, hyp2;
          ring_mul f b (ring_pow f p2 2) =
          ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_pow f p1 2)) p1) [part8] by MESON_TAC, hyp2;
        qed by (ASM_REWRITE_TAC [] THEN FIELD_TAC), part, part2, part3, part4, part5, part6, part7, part8;
        montgomery_curve (f,a,b) (SOME (p1,p2))
        ==> p1 IN ring_carrier f /\
            p2 IN ring_carrier f /\
            ring_pow f p2 2 =
            ring_div f
            (ring_add f (ring_pow f p1 3)
            (ring_add f (ring_mul f a (ring_pow f p1 2)) p1))
            b [sufficient8] by ASM_REWRITE_TAC [montgomery_curve], part, part2, part3, part4, part5, sufficient9;
      qed by GEN_REWRITE_TAC LAND_CONV [IN], part, part2, part3, part4, part5, sufficient8;
      forall p1 p2.
          SOME (p1,p2) IN montgomery_curve (f,a,b)
          ==> p1 IN ring_carrier f /\
              p2 IN ring_carrier f /\
              ring_pow f p2 2 =
              ring_div f
              (ring_add f (ring_pow f p1 3)
              (ring_add f (ring_mul f a (ring_pow f p1 2)) p1))
              b \/
              SOME (p1,p2) = NONE [sufficient6] by REWRITE_TAC [option_DISTINCT; IN_CROSS], sufficient7;
    qed by REWRITE_TAC
      [montgomery_curve;
      SUBSET;
      FORALL_OPTION_THM;
      IN_UNION;
      IN_SING;
      IN_IMAGE;
      option_INJ;
      FORALL_PAIR_THM;
      IN_ELIM_PAIR_THM;
      UNWIND_THM1], sufficient6;
    thus FINITE
    (IMAGE SOME
     {x,y | x IN ring_carrier f /\
            y IN ring_carrier f /\
            ring_pow f y 2 =
            ring_div f
            (ring_add f (ring_pow f x 3)
            (ring_add f (ring_mul f a (ring_pow f x 2)) x))
            b} UNION
     {NONE}) /\
    CARD
    (IMAGE SOME
     {x,y | x IN ring_carrier f /\
            y IN ring_carrier f /\
            ring_pow f y 2 =
            ring_div f
            (ring_add f (ring_pow f x 3)
            (ring_add f (ring_mul f a (ring_pow f x 2)) x))
            b} UNION
     {NONE}) <=
    2 * CARD (ring_carrier f) + 1
    proof
      integral_domain f /\ FINITE (ring_carrier f) [sufficient5] by ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN], part, part2;
      FINITE
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_div f
             (ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a (ring_pow f x 2)) x))
             b} /\
      CARD
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_div f
             (ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a (ring_pow f x 2)) x))
             b} <=
      2 * CARD (ring_carrier f) [sufficient4] by MATCH_MP_TAC FINITE_QUADRATIC_CURVE, sufficient5;
      FINITE
      (IMAGE SOME
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_div f
             (ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a (ring_pow f x 2)) x))
             b}) /\
      CARD
      (IMAGE SOME
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_div f
             (ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a (ring_pow f x 2)) x))
             b}) <=
      2 * CARD (ring_carrier f) [sufficient3] by MATCH_MP_TAC FINITE_CARD_LE_IMAGE, sufficient4;
      (FINITE
       (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_div f
              (ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a (ring_pow f x 2)) x))
              b}) /\
       CARD
       (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_div f
              (ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a (ring_pow f x 2)) x))
              b}) <=
       2 * CARD (ring_carrier f)) /\
      FINITE {(NONE :(A#A)option)} /\
      CARD {(NONE :(A#A)option)} <= 1 [sufficient2] by REWRITE_TAC [FINITE_SING; CARD_SING; LE_REFL], sufficient3;
    qed by MATCH_MP_TAC FINITE_CARD_LE_UNION, sufficient2;
  end;
qed by MATCH_MP_TAC
  (MESON [FINITE_SUBSET; CARD_SUBSET; LE_TRANS]
     `!s. t SUBSET s /\ FINITE s /\ CARD s <= n ==> CARD t <= n`), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A stronger form of nonsingularity, implying not only that the core cubic  *)
(* doesn't have repeated roots but has no roots at all except for (0,0).     *)
(* ------------------------------------------------------------------------- *)

let montgomery_strongly_nonsingular = define
  `montgomery_strongly_nonsingular(f,a:A,b:A) <=>
      ~(b = ring_0 f) /\
      ~(?z. z IN ring_carrier f /\
            ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4))`;;

let MONTGOMERY_STRONGLY_NONSINGULAR = Miz3_inline.prove
 (`!f a b:A.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f
        ==> (montgomery_strongly_nonsingular(f,a,b) <=>
             !x y. montgomery_curve(f,a,b) (SOME(x,y))
                   ==> (y = ring_0 f <=> x = ring_0 f))`,
  ("@binding:EC/montgomery.ml:117:4:MONTGOMERY_STRONGLY_NONSINGULAR:0", {miz|!(f:(A)ring) a b. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
b IN ring_carrier f
==> (montgomery_strongly_nonsingular (f,a,b) <=>
     (forall x y.
          montgomery_curve (f,a,b) (SOME (x,y))
          ==> (y = ring_0 f <=> x = ring_0 f))))
proof
  forall (f :(A)ring) a b.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) divides 2) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring)
      ==> (montgomery_strongly_nonsingular ((f :(A)ring),a,b) <=>
           (forall x y.
                montgomery_curve ((f :(A)ring),a,b) (SOME (x,y))
                ==> (y = ring_0 (f :(A)ring) <=> x = ring_0 (f :(A)ring)))) [sufficient]
  proof
    let f be (A)ring;
    let a b be A;
    assume field f /\
    ~(ring_char f divides 2) /\
    a IN ring_carrier f /\
    b IN ring_carrier f [hyp];
    field f [part] by MESON_TAC, hyp;
    ~(ring_char f divides 2) [part2] by MESON_TAC, hyp;
    a IN ring_carrier f [part3] by MESON_TAC, hyp;
    b IN ring_carrier f [part4] by MESON_TAC, hyp;
    ~(b = ring_0 f) <=>
    (forall y.
         ring_0 f IN ring_carrier f /\
         y IN ring_carrier f /\
         ring_mul f b (ring_pow f y 2) =
         ring_add f (ring_pow f (ring_0 f) 3)
         (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2)) (ring_0 f))
         ==> y = ring_0 f) [first]
    proof
      (~(b = ring_0 f)
       ==> (forall y.
                ring_0 f IN ring_carrier f /\
                y IN ring_carrier f /\
                ring_mul f b (ring_pow f y 2) =
                ring_add f (ring_pow f (ring_0 f) 3)
                (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2))
                (ring_0 f))
                ==> y = ring_0 f)) /\
      (b = ring_0 f
       ==> ~(forall y.
                 ring_0 f IN ring_carrier f /\
                 y IN ring_carrier f /\
                 ring_mul f b (ring_pow f y 2) =
                 ring_add f (ring_pow f (ring_0 f) 3)
                 (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2))
                 (ring_0 f))
                 ==> y = ring_0 f)) [sufficient6]
      proof
        thus ~(b = ring_0 f)
        ==> (forall y.
                 ring_0 f IN ring_carrier f /\
                 y IN ring_carrier f /\
                 ring_mul f b (ring_pow f y 2) =
                 ring_add f (ring_pow f (ring_0 f) 3)
                 (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2))
                 (ring_0 f))
                 ==> y = ring_0 f)
        proof
          assume ~(b = ring_0 f) [hyp3];
          let y be A;
          assume ring_0 f IN ring_carrier f /\
          y IN ring_carrier f /\
          ring_mul f b (ring_pow f y 2) =
          ring_add f (ring_pow f (ring_0 f) 3)
          (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2)) (ring_0 f)) [hyp4];
          ring_0 f IN ring_carrier f [part5] by MESON_TAC, hyp4;
          y IN ring_carrier f [part6] by MESON_TAC, hyp4;
          ring_mul f b (ring_pow f y 2) =
          ring_add f (ring_pow f (ring_0 f) 3)
          (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2)) (ring_0 f)) [part7] by MESON_TAC, hyp4;
        qed by FIELD_TAC, part, part2, part3, part4, hyp3, part5, part6, part7;
        thus b = ring_0 f
        ==> ~(forall y.
                  ring_0 f IN ring_carrier f /\
                  y IN ring_carrier f /\
                  ring_mul f b (ring_pow f y 2) =
                  ring_add f (ring_pow f (ring_0 f) 3)
                  (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2))
                  (ring_0 f))
                  ==> y = ring_0 f)
        proof
          ring_0 f IN ring_carrier f [branch] by TRY RING_CARRIER_TAC, part, part2, part3, part4;
          ring_1 f IN ring_carrier f [branch2] by TRY RING_CARRIER_TAC, part, part2, part3, part4;
          ring_mul f (ring_0 f) (ring_pow f (ring_1 f) 2) =
          ring_add f (ring_pow f (ring_0 f) 3)
          (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2)) (ring_0 f)) [branch3] by FIELD_TAC, part, part2, part3, part4;
          now [branch4]
            assume ring_1 f = ring_0 f [hyp2];
            thus false by FIELD_TAC, part, part2, part3, part4, hyp2;
          end;
          (ring_0 f IN ring_carrier f /\
           ring_1 f IN ring_carrier f /\
           ring_mul f (ring_0 f) (ring_pow f (ring_1 f) 2) =
           ring_add f (ring_pow f (ring_0 f) 3)
           (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2)) (ring_0 f))) /\
          ~(ring_1 f = ring_0 f) [sufficient9] by REPEAT STRIP_TAC, part, part2, part3, part4, branch, branch2, branch3, branch4;
          (ring_0 f IN ring_carrier f /\
           ring_1 f IN ring_carrier f /\
           ring_mul f (ring_0 f) (ring_pow f (ring_1 f) 2) =
           ring_add f (ring_pow f (ring_0 f) 3)
           (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2)) (ring_0 f))
           ==> ring_1 f = ring_0 f)
          ==> false [sufficient8] by REWRITE_TAC [NOT_IMP], sufficient9;
          ~(forall y.
                ring_0 f IN ring_carrier f /\
                y IN ring_carrier f /\
                ring_mul f (ring_0 f) (ring_pow f y 2) =
                ring_add f (ring_pow f (ring_0 f) 3)
                (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2)) (ring_0 f))
                ==> y = ring_0 f) [sufficient7] by DISCH_THEN ((o) MP_TAC (SPEC `ring_1 f:A`)), part, part2, part3, part4, sufficient8;
        qed by DISCH_THEN SUBST1_TAC, part, part2, part3, part4, sufficient7;
      end;
    qed by MATCH_MP_TAC (TAUT `(~p ==> q) /\ (p ==> ~q) ==> (~p <=> q)`), sufficient6;
    ~(exists z.
          z IN ring_carrier f /\
          ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4)) <=>
    (forall x.
         x IN ring_carrier f /\
         ring_0 f IN ring_carrier f /\
         ring_mul f b (ring_pow f (ring_0 f) 2) =
         ring_add f (ring_pow f x 3)
         (ring_add f (ring_mul f a (ring_pow f x 2)) x)
         ==> x = ring_0 f) [second]
    proof
      (exists z.
           z IN ring_carrier f /\
           ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4))
      ==> (exists x.
               (x IN ring_carrier f /\
                ring_0 f IN ring_carrier f /\
                ring_mul f b (ring_pow f (ring_0 f) 2) =
                ring_add f (ring_pow f x 3)
                (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
               ~(x = ring_0 f)) [forward]
      proof
        now [sufficient12]
          let z be A;
          assume z IN ring_carrier f [hyp5];
          assume ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4) [hyp6];
          thus exists x.
              (x IN ring_carrier f /\
               ring_0 f IN ring_carrier f /\
               ring_mul f b (ring_pow f (ring_0 f) 2) =
               ring_add f (ring_pow f x 3)
               (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
              ~(x = ring_0 f)
          proof
            take ring_div f (ring_sub f z a) (ring_of_num f 2);
            ring_div f (ring_sub f z a) (ring_of_num f 2) IN ring_carrier f [branch5] by TRY RING_CARRIER_TAC, part, part2, part3, part4, hyp5, hyp6;
            ring_0 f IN ring_carrier f [branch6] by TRY RING_CARRIER_TAC, part, part2, part3, part4, hyp5, hyp6;
            ring_mul f b (ring_pow f (ring_0 f) 2) =
            ring_add f
            (ring_pow f (ring_div f (ring_sub f z a) (ring_of_num f 2)) 3)
            (ring_add f
             (ring_mul f a
             (ring_pow f (ring_div f (ring_sub f z a) (ring_of_num f 2)) 2))
            (ring_div f (ring_sub f z a) (ring_of_num f 2))) [branch7]
            proof
              now [sufficient13]
                let z'' z' be A;
                assume z' IN ring_carrier f [hyp7];
                assume z'' IN ring_carrier f [hyp8];
                thus ~(ring_char f divides 8) by NOT_RING_CHAR_DIVIDES_TAC, part, part2, part3, part4, hyp5, hyp7, hyp8;
              end;
            qed by FIELD_TAC, part, part2, part3, part4, hyp5, hyp6, sufficient13;
            now [branch8]
              assume ring_div f (ring_sub f z a) (ring_of_num f 2) = ring_0 f [hyp9];
              thus false
              proof
                now [sufficient14]
                  let z' be A;
                  assume z' IN ring_carrier f [hyp10];
                  thus ~(ring_char f divides 8) by NOT_RING_CHAR_DIVIDES_TAC, part, part2, part3, part4, hyp5, hyp10;
                end;
              qed by FIELD_TAC, part, part2, part3, part4, hyp5, hyp6, hyp9, sufficient14;
            end;
          qed by REPEAT STRIP_TAC, part, part2, part3, part4, hyp5, hyp6, branch5, branch6, branch7, branch8;
        end;
      qed by DISCH_THEN (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC), part, part2, part3, part4, sufficient12;
      (exists x.
           (x IN ring_carrier f /\
            ring_0 f IN ring_carrier f /\
            ring_mul f b (ring_pow f (ring_0 f) 2) =
            ring_add f (ring_pow f x 3)
            (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
           ~(x = ring_0 f))
      ==> (exists z.
               z IN ring_carrier f /\
               ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4)) [backward]
      proof
        now [sufficient15]
          let x be A;
          assume x IN ring_carrier f [hyp11];
          assume ring_0 f IN ring_carrier f [hyp12];
          assume ring_mul f b (ring_pow f (ring_0 f) 2) =
          ring_add f (ring_pow f x 3)
          (ring_add f (ring_mul f a (ring_pow f x 2)) x) [hyp13];
          assume ~(x = ring_0 f) [hyp14];
          thus exists z.
              z IN ring_carrier f /\
              ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4)
          proof
            take ring_add f (ring_mul f (ring_of_num f 2) x) a;
            thus ring_add f (ring_mul f (ring_of_num f 2) x) a IN ring_carrier f by TRY RING_CARRIER_TAC, part, part2, part3, part4, hyp11, hyp12, hyp13, hyp14;
            thus ring_pow f (ring_add f (ring_mul f (ring_of_num f 2) x) a) 2 =
            ring_sub f (ring_pow f a 2) (ring_of_num f 4)
            proof
              now [sufficient16]
                let z' z be A;
                assume z IN ring_carrier f [hyp15];
                assume z' IN ring_carrier f [hyp16];
                thus ~(ring_char f divides 4) by NOT_RING_CHAR_DIVIDES_TAC, part, part2, part3, part4, hyp11, hyp12, hyp15, hyp16;
              end;
            qed by FIELD_TAC, part, part2, part3, part4, hyp11, hyp12, hyp13, hyp14, sufficient16;
          end;
        end;
      qed by DISCH_THEN (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC), part, part2, part3, part4, sufficient15;
      (exists z.
           z IN ring_carrier f /\
           ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4)) <=>
      (exists x.
           (x IN ring_carrier f /\
            ring_0 f IN ring_carrier f /\
            ring_mul f b (ring_pow f (ring_0 f) 2) =
            ring_add f (ring_pow f x 3)
            (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
           ~(x = ring_0 f)) [sufficient11] by EQ_TAC, forward, backward;
      ~(exists z.
            z IN ring_carrier f /\
            ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4)) <=>
      ~(exists x.
            (x IN ring_carrier f /\
             ring_0 f IN ring_carrier f /\
             ring_mul f b (ring_pow f (ring_0 f) 2) =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
            ~(x = ring_0 f)) [sufficient10] by AP_TERM_TAC, sufficient11;
    qed by REWRITE_TAC
      [GSYM NOT_EXISTS_THM;
      montgomery_curve;
      TAUT `p ==> q <=> ~(p /\ ~q)`], sufficient10;
    ~(b = ring_0 f) /\
    ~(exists z.
          z IN ring_carrier f /\
          ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4)) <=>
    (forall y.
         ring_0 f IN ring_carrier f /\
         y IN ring_carrier f /\
         ring_mul f b (ring_pow f y 2) =
         ring_add f (ring_pow f (ring_0 f) 3)
         (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2)) (ring_0 f))
         ==> y = ring_0 f) /\
    (forall x.
         x IN ring_carrier f /\
         ring_0 f IN ring_carrier f /\
         ring_mul f b (ring_pow f (ring_0 f) 2) =
         ring_add f (ring_pow f x 3)
         (ring_add f (ring_mul f a (ring_pow f x 2)) x)
         ==> x = ring_0 f) [sufficient5] by BINOP_TAC, part, part2, part3, part4, first, second;
    ~(b = ring_0 f) /\
    ~(exists z.
          z IN ring_carrier f /\
          ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4)) <=>
    (forall y.
         montgomery_curve (f,a,b) (SOME (ring_0 f,y)) ==> y = ring_0 f) /\
    (forall x.
         montgomery_curve (f,a,b) (SOME (x,ring_0 f)) ==> x = ring_0 f) [sufficient4] by REWRITE_TAC [montgomery_curve], sufficient5;
    ~(b = ring_0 f) /\
    ~(exists z.
          z IN ring_carrier f /\
          ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4)) <=>
    (forall x y.
         x = ring_0 f
         ==> montgomery_curve (f,a,b) (SOME (x,y))
         ==> y = ring_0 f) /\
    (forall x y.
         y = ring_0 f
         ==> montgomery_curve (f,a,b) (SOME (x,y))
         ==> x = ring_0 f) [sufficient3] by REWRITE_TAC [RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2], sufficient4;
    ~(b = ring_0 f) /\
    ~(exists z.
          z IN ring_carrier f /\
          ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4)) <=>
    (forall x y.
         montgomery_curve (f,a,b) (SOME (x,y))
         ==> (y = ring_0 f <=> x = ring_0 f)) [sufficient2] by REWRITE_TAC
      [FORALL_AND_THM;
      TAUT `p ==> (q <=> r) <=> (r ==> p ==> q) /\ (q ==> p ==> r)`], sufficient3;
  qed by REWRITE_TAC [montgomery_strongly_nonsingular], sufficient2;
qed by REWRITE_TAC [FIELD_CHAR_NOT2], sufficient;
|miz}));;

let MONTGOMERY_STRONGLY_NONSINGULAR_IMP_NONSINGULAR = Miz3_inline.prove
 (`!f a b:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_strongly_nonsingular(f,a,b)
        ==> montgomery_nonsingular(f,a,b)`,
  ("@binding:EC/montgomery.ml:146:4:MONTGOMERY_STRONGLY_NONSINGULAR_IMP_NONSINGULAR:0", {miz|!f (a :A) b.
    (a :A) IN ring_carrier f /\
    b IN ring_carrier f /\
    montgomery_strongly_nonsingular (f,(a :A),b)
    ==> montgomery_nonsingular (f,(a :A),b) [1]
proof
  !b (a :A) f.
      (a :A) IN ring_carrier f /\
      b IN ring_carrier f /\
      ~(b = ring_0 f) /\
      ~(?z.
            z IN ring_carrier f /\
            ring_pow f z 2 =
            ring_sub f (ring_pow f (a :A) 2) (ring_of_num f 4))
      ==> ~(b = ring_0 f) /\ ~(ring_pow f (a :A) 2 = ring_of_num f 4) [2]
  proof
    let b a be A;
    let f be (A)ring;
    (!z.
    ~(z IN ring_carrier f /\
    ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4)))
    ==> ~(b = ring_0 f)
    ==> b IN ring_carrier f
    ==> a IN ring_carrier f
    ==> ~(b = ring_0 f) /\ ~(ring_pow f a 2 = ring_of_num f 4) [3]
    proof
      assume !z.
                 ~(z IN ring_carrier f /\
                   ring_pow f z 2 =
                   ring_sub f (ring_pow f a 2) (ring_of_num f 4)) [4];
      assume ~(b = ring_0 f) [5];
      assume b IN ring_carrier f [6];
      assume a IN ring_carrier f [7];
      ~(ring_pow f (ring_0 f) 2 =
        ring_sub f (ring_pow f a 2) (ring_of_num f 4))
      ==> ~(ring_pow f a 2 = ring_of_num f 4) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (RING_TAC),7,6,5;
      ~(ring_0 f IN ring_carrier f /\
        ring_pow f (ring_0 f) 2 =
        ring_sub f (ring_pow f a 2) (ring_of_num f 4))
      ==> ~(b = ring_0 f) /\ ~(ring_pow f a 2 = ring_of_num f 4) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [RING_0]),7,6,5,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "ring_0 f:A")))),7,6,5,4,9;
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
    (!z.
    ~(z IN ring_carrier f /\
    ring_pow f z 2 = ring_sub f (ring_pow f a 2) (ring_of_num f 4)))
    ==> ~(b = ring_0 f) /\ ~(ring_pow f a 2 = ring_of_num f 4) [10]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_EXISTS_THM]),10;
  !f (a :A) b.
      (a :A) IN ring_carrier f /\
      b IN ring_carrier f /\
      ~(b = ring_0 f) /\
      ~(?z.
            z IN ring_carrier f /\
            ring_pow f z 2 =
            ring_sub f (ring_pow f (a :A) 2) (ring_of_num f 4))
      ==> ~(b = ring_0 f) /\ ~(ring_pow f (a :A) 2 = ring_of_num f 4) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [montgomery_strongly_nonsingular; montgomery_nonsingular]),11;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proof of the group properties. This is just done by algebraic brute       *)
(* force except for the use of ASSOCIATIVITY_LEMMA to reduce the explosion   *)
(* of case distinctions.                                                     *)
(* ------------------------------------------------------------------------- *)

let MONTGOMERY_CURVE_IMP_POINT = Miz3_inline.prove
 (`!f a b p. montgomery_curve(f,a,b) p ==> montgomery_point f p`,
  ("@binding:EC/montgomery.ml:162:4:MONTGOMERY_CURVE_IMP_POINT:0", {miz|!(f:(?500696)ring) a b p. (montgomery_curve (f,a,b) p ==> montgomery_point f p) by (REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM] THEN SIMP_TAC [montgomery_curve; montgomery_point]);
|miz}));;

let MONTGOMERY_POINT_NEG = Miz3_inline.prove
 (`!(f:A ring) a b p.
        montgomery_point f p
        ==> montgomery_point f (montgomery_neg (f,a,b) p)`,
  ("@binding:EC/montgomery.ml:167:4:MONTGOMERY_POINT_NEG:0", {miz|!(f:(A)ring) a b p. (montgomery_point f p ==> montgomery_point f (montgomery_neg (f,a,b) p)) by (REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM] THEN SIMP_TAC [montgomery_neg; montgomery_point; RING_NEG]);
|miz}));;

let MONTGOMERY_POINT_ADD = Miz3_inline.prove
 (`!(f:A ring) a b p q.
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_point f p /\ montgomery_point f q
        ==> montgomery_point f (montgomery_add (f,a,b) p q)`,
  ("@binding:EC/montgomery.ml:174:4:MONTGOMERY_POINT_ADD:0", {miz|!(f:(A)ring) a b p q. (a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_point f p /\
montgomery_point f q
==> montgomery_point f (montgomery_add (f,a,b) p q))
proof
  forall f (a :A) b p1 p2 p1' p2'.
      (a :A) IN ring_carrier f /\
      b IN ring_carrier f /\
      (p1 IN ring_carrier f /\ p2 IN ring_carrier f) /\
      p1' IN ring_carrier f /\
      p2' IN ring_carrier f
      ==> montgomery_point f
          (if p1 = p1'
           then if p2 = p2' /\ ~(p2 = ring_0 f)
                then SOME
                     (ring_sub f
                      (ring_sub f
                       (ring_mul f b
                       (ring_pow f
                        (ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f p1' 2))
                         (ring_add f
                          (ring_mul f (ring_of_num f 2)
                          (ring_mul f (a :A) p1'))
                         (ring_of_num f 1)))
                        (ring_mul f (ring_of_num f 2) (ring_mul f b p2')))
                       2))
                      (a :A))
                      (ring_mul f (ring_of_num f 2) p1'),
                      ring_sub f
                      (ring_mul f
                       (ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f p1' 2))
                        (ring_add f
                         (ring_mul f (ring_of_num f 2)
                         (ring_mul f (a :A) p1'))
                        (ring_of_num f 1)))
                       (ring_mul f (ring_of_num f 2) (ring_mul f b p2')))
                      (ring_sub f p1'
                      (ring_sub f
                       (ring_sub f
                        (ring_mul f b
                        (ring_pow f
                         (ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f p1' 2))
                          (ring_add f
                           (ring_mul f (ring_of_num f 2)
                           (ring_mul f (a :A) p1'))
                          (ring_of_num f 1)))
                         (ring_mul f (ring_of_num f 2)
                         (ring_mul f b p2')))
                        2))
                       (a :A))
                      (ring_mul f (ring_of_num f 2) p1'))))
                      p2')
                else NONE
           else SOME
                (ring_sub f
                 (ring_sub f
                  (ring_mul f b
                  (ring_pow f
                   (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1))
                  2))
                 (a :A))
                 (ring_add f p1 p1'),
                 ring_sub f
                 (ring_mul f
                  (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1))
                 (ring_sub f p1
                 (ring_sub f
                  (ring_sub f
                   (ring_mul f b
                   (ring_pow f
                    (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1))
                   2))
                  (a :A))
                 (ring_add f p1 p1'))))
                 p2)) [sufficient2]
  proof
    let f be (A)ring;
    let a b p1 p2 p1' p2' be A;
    assume a IN ring_carrier f /\
    b IN ring_carrier f /\
    (p1 IN ring_carrier f /\ p2 IN ring_carrier f) /\
    p1' IN ring_carrier f /\
    p2' IN ring_carrier f [hyp];
    now [first]
      assume p1 = p1' [hyp2];
      assume p2 = p2' /\ ~(p2 = ring_0 f) [hyp3];
      thus ring_sub f
      (ring_sub f
       (ring_mul f b
       (ring_pow f
        (ring_div f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
         (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
         (ring_of_num f 1)))
        (ring_mul f (ring_of_num f 2) (ring_mul f b p2')))
       2))
      a)
      (ring_mul f (ring_of_num f 2) p1') IN
      ring_carrier f /\
      ring_sub f
      (ring_mul f
       (ring_div f
        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
        (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
        (ring_of_num f 1)))
       (ring_mul f (ring_of_num f 2) (ring_mul f b p2')))
      (ring_sub f p1'
      (ring_sub f
       (ring_sub f
        (ring_mul f b
        (ring_pow f
         (ring_div f
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
          (ring_of_num f 1)))
         (ring_mul f (ring_of_num f 2) (ring_mul f b p2')))
        2))
       a)
      (ring_mul f (ring_of_num f 2) p1'))))
      p2' IN
      ring_carrier f
      proof
        thus ring_sub f
        (ring_sub f
         (ring_mul f b
         (ring_pow f
          (ring_div f
           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
           (ring_of_num f 1)))
          (ring_mul f (ring_of_num f 2) (ring_mul f b p2')))
         2))
        a)
        (ring_mul f (ring_of_num f 2) p1') IN
        ring_carrier f by RING_CARRIER_TAC, hyp, hyp2, hyp3;
        thus ring_sub f
        (ring_mul f
         (ring_div f
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
          (ring_of_num f 1)))
         (ring_mul f (ring_of_num f 2) (ring_mul f b p2')))
        (ring_sub f p1'
        (ring_sub f
         (ring_sub f
          (ring_mul f b
          (ring_pow f
           (ring_div f
            (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
            (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
            (ring_of_num f 1)))
           (ring_mul f (ring_of_num f 2) (ring_mul f b p2')))
          2))
         a)
        (ring_mul f (ring_of_num f 2) p1'))))
        p2' IN
        ring_carrier f by RING_CARRIER_TAC, hyp, hyp2, hyp3;
      end;
    end;
    now [second]
      assume ~(p1 = p1') [hyp4];
      thus ring_sub f
      (ring_sub f
       (ring_mul f b
       (ring_pow f (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1)) 2))
      a)
      (ring_add f p1 p1') IN
      ring_carrier f /\
      ring_sub f
      (ring_mul f (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1))
      (ring_sub f p1
      (ring_sub f
       (ring_sub f
        (ring_mul f b
        (ring_pow f (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1)) 2))
       a)
      (ring_add f p1 p1'))))
      p2 IN
      ring_carrier f
      proof
        thus ring_sub f
        (ring_sub f
         (ring_mul f b
         (ring_pow f (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1)) 2))
        a)
        (ring_add f p1 p1') IN
        ring_carrier f by RING_CARRIER_TAC, hyp, hyp4;
        thus ring_sub f
        (ring_mul f (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1))
        (ring_sub f p1
        (ring_sub f
         (ring_sub f
          (ring_mul f b
          (ring_pow f (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1)) 2))
         a)
        (ring_add f p1 p1'))))
        p2 IN
        ring_carrier f by RING_CARRIER_TAC, hyp, hyp4;
      end;
    end;
  qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [montgomery_point])), hyp, first, second;
  forall f (a :A) b.
      (((a :A) IN ring_carrier f /\
        b IN ring_carrier f /\
        montgomery_point f NONE
        ==> montgomery_point f (montgomery_add (f,(a :A),b) NONE NONE)) /\
       (forall p1 p2.
            (a :A) IN ring_carrier f /\
            b IN ring_carrier f /\
            montgomery_point f NONE /\
            montgomery_point f (SOME (p1,p2))
            ==> montgomery_point f
                (montgomery_add (f,(a :A),b) NONE (SOME (p1,p2))))) /\
      (forall p1 p2.
           ((a :A) IN ring_carrier f /\
            b IN ring_carrier f /\
            montgomery_point f (SOME (p1,p2)) /\
            montgomery_point f NONE
            ==> montgomery_point f
                (montgomery_add (f,(a :A),b) (SOME (p1,p2)) NONE)) /\
           (forall p1' p2'.
                (a :A) IN ring_carrier f /\
                b IN ring_carrier f /\
                montgomery_point f (SOME (p1,p2)) /\
                montgomery_point f (SOME (p1',p2'))
                ==> montgomery_point f
                    (montgomery_add (f,(a :A),b) (SOME (p1,p2))
                    (SOME (p1',p2'))))) [sufficient] by SIMP_TAC [montgomery_add; montgomery_point; LET_DEF; LET_END_DEF], sufficient2;
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM], sufficient;
|miz}));;

let MONTGOMERY_CURVE_0 = Miz3_inline.prove
 (`!f a b:A. montgomery_curve(f,a,b) NONE`,
  ("@binding:EC/montgomery.ml:185:4:MONTGOMERY_CURVE_0:0", {miz|!(f:(A)ring) a b. (montgomery_curve (f,a,b) NONE) by REWRITE_TAC [montgomery_curve];
|miz}));;

let MONTGOMERY_CURVE_NEG = Miz3_inline.prove
 (`!f a (b:A) p.
        integral_domain f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_curve(f,a,b) p
        ==> montgomery_curve(f,a,b) (montgomery_neg (f,a,b) p)`,
  ("@binding:EC/montgomery.ml:189:4:MONTGOMERY_CURVE_NEG:0", {miz|!(f:(A)ring) a b p. (integral_domain f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_curve (f,a,b) p
==> montgomery_curve (f,a,b) (montgomery_neg (f,a,b) p))
proof
  forall (f :(A)ring) a b p1 p2.
      integral_domain (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 2) =
      ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
      (ring_add (f :(A)ring)
       (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
      p1)
      ==> ring_mul (f :(A)ring) b
          (ring_pow (f :(A)ring) (ring_neg (f :(A)ring) p2) 2) =
          ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
          (ring_add (f :(A)ring)
           (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
          p1) [sufficient]
  proof
    let f be (A)ring;
    let a b p1 p2 be A;
  qed by CONV_TAC INTEGRAL_DOMAIN_RULE;
qed by SIMP_TAC
  [FORALL_OPTION_THM;
  FORALL_PAIR_THM;
  RING_NEG;
  montgomery_curve;
  montgomery_neg], sufficient;
|miz}));;

let MONTGOMERY_CURVE_ADD = Miz3_inline.prove
 (`!f a (b:A) p q.
        field f /\ ~(ring_char f = 2) /\
        montgomery_nonsingular(f,a,b) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_curve(f,a,b) p /\ montgomery_curve(f,a,b) q
        ==> montgomery_curve(f,a,b) (montgomery_add (f,a,b) p q)`,
  ("@binding:EC/montgomery.ml:198:4:MONTGOMERY_CURVE_ADD:0", {miz|!(f :(A)ring) a b p q.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    montgomery_nonsingular ((f :(A)ring),a,b) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    montgomery_curve ((f :(A)ring),a,b) p /\
    montgomery_curve ((f :(A)ring),a,b) q
    ==> montgomery_curve ((f :(A)ring),a,b)
        (montgomery_add ((f :(A)ring),a,b) p q) [1]
proof
  !(f :(A)ring) a b p q.
      field (f :(A)ring) /\
      ~num_divides (ring_char (f :(A)ring)) 2 /\
      montgomery_nonsingular ((f :(A)ring),a,b) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      montgomery_curve ((f :(A)ring),a,b) p /\
      montgomery_curve ((f :(A)ring),a,b) q
      ==> montgomery_curve ((f :(A)ring),a,b)
          (montgomery_add ((f :(A)ring),a,b) p q) [2]
  proof
    let f be (A)ring;
    let a b be A;
    !y2 y1 x2 x1.
    field f /\
    ~num_divides (ring_char f) 2 /\
    ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (x1 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    ring_mul f b (ring_pow f y1 2) =
    ring_add f (ring_pow f x1 3)
    (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
    x2 IN ring_carrier f /\
    y2 IN ring_carrier f /\
    ring_mul f b (ring_pow f y2 2) =
    ring_add f (ring_pow f x2 3)
    (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
    ==> montgomery_curve (f,a,b)
    (if x1 = x2
     then if y1 = y2 /\ ~(y1 = ring_0 f)
        then let l =
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                 (ring_add f
                  (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                 (ring_of_num f 1)))
                 (ring_mul f (ring_of_num f 2) (ring_mul f b y2)) in
             let x3 =
                 ring_sub f
                 (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                 (ring_mul f (ring_of_num f 2) x2) in
             let y3 = ring_sub f (ring_mul f l (ring_sub f x2 x3)) y2 in
             SOME (x3,y3)
        else NONE
     else let l = ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
        let x3 =
            ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
            (ring_add f x1 x2) in
        let y3 = ring_sub f (ring_mul f l (ring_sub f x1 x3)) y1 in
        SOME (x3,y3)) [3]
    proof
      let y2 y1 x2 x1 be A;
      y1 = y2 /\ ~(y1 = ring_0 f)
      ==> x1 = x2
      ==> field f /\
          ~num_divides (ring_char f) 2 /\
          ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          x2 IN ring_carrier f /\
          y2 IN ring_carrier f /\
          ring_mul f b (ring_pow f y2 2) =
          ring_add f (ring_pow f x2 3)
          (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
      ==> montgomery_curve (f,a,b)
          (let l =
               ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
               (ring_add f
                (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
               (ring_of_num f 1)))
               (ring_mul f (ring_of_num f 2) (ring_mul f b y2)) in
           let x3 =
               ring_sub f
               (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
               (ring_mul f (ring_of_num f 2) x2) in
           let y3 = ring_sub f (ring_mul f l (ring_sub f x2 x3)) y2 in
           SOME (x3,y3)) [4]
      proof
        assume y1 = y2 /\ ~(y1 = ring_0 f) [5];
        assume x1 = x2 [6];
        ~(y1 = ring_0 f)
        ==> y1 = y2
        ==> field f /\
            ~num_divides (ring_char f) 2 /\
            ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
            a IN ring_carrier f /\
            b IN ring_carrier f /\
            x2 IN ring_carrier f /\
            y2 IN ring_carrier f /\
            ring_mul f b (ring_pow f y2 2) =
            ring_add f (ring_pow f x2 3)
            (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
        ==> montgomery_curve (f,a,b)
            (let l =
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                 (ring_add f
                  (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                 (ring_of_num f 1)))
                 (ring_mul f (ring_of_num f 2) (ring_mul f b y2)) in
             let x3 =
                 ring_sub f
                 (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                 (ring_mul f (ring_of_num f 2) x2) in
             let y3 = ring_sub f (ring_mul f l (ring_sub f x2 x3)) y2 in
             SOME (x3,y3)) [7]
        proof
          assume ~(y1 = ring_0 f) [8];
          assume y1 = y2 [9];
          ~(y2 = ring_0 f)
          ==> field f /\
              ~num_divides (ring_char f) 2 /\
              ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              x2 IN ring_carrier f /\
              y2 IN ring_carrier f /\
              ring_mul f b (ring_pow f y2 2) =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
          ==> montgomery_curve (f,a,b)
              (let l =
                   ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                   (ring_add f
                    (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                   (ring_of_num f 1)))
                   (ring_mul f (ring_of_num f 2) (ring_mul f b y2)) in
               let x3 =
                   ring_sub f
                   (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                   (ring_mul f (ring_of_num f 2) x2) in
               let y3 = ring_sub f (ring_mul f l (ring_sub f x2 x3)) y2 in
               SOME (x3,y3)) [10]
          proof
            assume ~(y2 = ring_0 f) [11];
            !l x3 y3.
                ring_sub f (ring_mul f l (ring_sub f x2 x3)) y2 = y3
                ==> ring_sub f
                    (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                    (ring_mul f (ring_of_num f 2) x2) =
                    x3
                ==> ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                    (ring_add f
                     (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                    (ring_of_num f 1)))
                    (ring_mul f (ring_of_num f 2) (ring_mul f b y2)) =
                    l
                ==> field f /\
                    ~num_divides (ring_char f) 2 /\
                    ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
                    a IN ring_carrier f /\
                    b IN ring_carrier f /\
                    x2 IN ring_carrier f /\
                    y2 IN ring_carrier f /\
                    ring_mul f b (ring_pow f y2 2) =
                    ring_add f (ring_pow f x2 3)
                    (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
                ==> montgomery_curve (f,a,b) (SOME (x3,y3)) [12]
            proof
              let l x3 y3 be A;
              assume ring_sub f (ring_mul f l (ring_sub f x2 x3)) y2 =
                     y3 [13];
              assume ring_sub f
                     (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                     (ring_mul f (ring_of_num f 2) x2) =
                     x3 [14];
              assume ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                     (ring_add f
                      (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                     (ring_of_num f 1)))
                     (ring_mul f (ring_of_num f 2) (ring_mul f b y2)) =
                     l [15];
              ring_mul f b (ring_pow f y2 2) =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
              ==> y2 IN ring_carrier f
              ==> x2 IN ring_carrier f
              ==> b IN ring_carrier f
              ==> a IN ring_carrier f
              ==> ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4)
              ==> ~num_divides (ring_char f) 2
              ==> field f
              ==> x3 IN ring_carrier f [16]
              proof
                assume ring_mul f b (ring_pow f y2 2) =
                       ring_add f (ring_pow f x2 3)
                       (ring_add f (ring_mul f a (ring_pow f x2 2)) x2) [17];
                assume y2 IN ring_carrier f [18];
                assume x2 IN ring_carrier f [19];
                assume b IN ring_carrier f [20];
                assume a IN ring_carrier f [21];
                assume ~(b = ring_0 f \/
                         ring_pow f a 2 = ring_of_num f 4) [22];
                assume ~num_divides (ring_char f) 2 [23];
                assume field f [24];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),11,15,14,13,24,23,22,21,20,19,18,17;
              ring_mul f b (ring_pow f y2 2) =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
              ==> y2 IN ring_carrier f
              ==> x2 IN ring_carrier f
              ==> b IN ring_carrier f
              ==> a IN ring_carrier f
              ==> ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4)
              ==> ~num_divides (ring_char f) 2
              ==> field f
              ==> y3 IN ring_carrier f [25]
              proof
                assume ring_mul f b (ring_pow f y2 2) =
                       ring_add f (ring_pow f x2 3)
                       (ring_add f (ring_mul f a (ring_pow f x2 2)) x2) [26];
                assume y2 IN ring_carrier f [27];
                assume x2 IN ring_carrier f [28];
                assume b IN ring_carrier f [29];
                assume a IN ring_carrier f [30];
                assume ~(b = ring_0 f \/
                         ring_pow f a 2 = ring_of_num f 4) [31];
                assume ~num_divides (ring_char f) 2 [32];
                assume field f [33];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),11,15,14,13,33,32,31,30,29,28,27,26;
              ring_mul f b (ring_pow f y2 2) =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
              ==> y2 IN ring_carrier f
              ==> x2 IN ring_carrier f
              ==> b IN ring_carrier f
              ==> a IN ring_carrier f
              ==> ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4)
              ==> ~num_divides (ring_char f) 2
              ==> field f
              ==> ring_mul f b (ring_pow f y3 2) =
                  ring_add f (ring_pow f x3 3)
                  (ring_add f (ring_mul f a (ring_pow f x3 2)) x3) [34]
              proof
                assume ring_mul f b (ring_pow f y2 2) =
                       ring_add f (ring_pow f x2 3)
                       (ring_add f (ring_mul f a (ring_pow f x2 2)) x2) [35];
                assume y2 IN ring_carrier f [36];
                assume x2 IN ring_carrier f [37];
                assume b IN ring_carrier f [38];
                assume a IN ring_carrier f [39];
                assume ~(b = ring_0 f \/
                         ring_pow f a 2 = ring_of_num f 4) [40];
                assume ~num_divides (ring_char f) 2 [41];
                assume field f [42];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),11,15,14,13,42,41,40,39,38,37,36,35;
              field f /\
              ~num_divides (ring_char f) 2 /\
              ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              x2 IN ring_carrier f /\
              y2 IN ring_carrier f /\
              ring_mul f b (ring_pow f y2 2) =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
              ==> x3 IN ring_carrier f /\
                  y3 IN ring_carrier f /\
                  ring_mul f b (ring_pow f y3 2) =
                  ring_add f (ring_pow f x3 3)
                  (ring_add f (ring_mul f a (ring_pow f x3 2)) x3) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 3 (REPEAT STRIP_TAC),11,15,14,13,16,25,34;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [montgomery_curve]),11,15,14,13,43;
          qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT LET_TAC),11,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),6,9,8,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,7;
      ~(y1 = y2 /\ ~(y1 = ring_0 f))
      ==> x1 = x2
      ==> field f /\
          ~num_divides (ring_char f) 2 /\
          ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          (x2 IN ring_carrier f /\
           y1 IN ring_carrier f /\
           ring_mul f b (ring_pow f y1 2) =
           ring_add f (ring_pow f x2 3)
           (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)) /\
          x2 IN ring_carrier f /\
          y2 IN ring_carrier f /\
          ring_mul f b (ring_pow f y2 2) =
          ring_add f (ring_pow f x2 3)
          (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
      ==> montgomery_curve (f,a,b) NONE [44]
      proof
        assume ~(y1 = y2 /\ ~(y1 = ring_0 f)) [45];
        assume x1 = x2 [46];
        ~(y1 = y2) \/ y1 = ring_0 f
        ==> field f /\
            ~num_divides (ring_char f) 2 /\
            ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
            a IN ring_carrier f /\
            b IN ring_carrier f /\
            (x2 IN ring_carrier f /\
             y1 IN ring_carrier f /\
             ring_mul f b (ring_pow f y1 2) =
             ring_add f (ring_pow f x2 3)
             (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)) /\
            x2 IN ring_carrier f /\
            y2 IN ring_carrier f /\
            ring_mul f b (ring_pow f y2 2) =
            ring_add f (ring_pow f x2 3)
            (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
        ==> montgomery_curve (f,a,b) NONE [47]
        proof
          assume ~(y1 = y2) \/ y1 = ring_0 f [48];
          ~(y1 = y2)
          ==> field f /\
              ~num_divides (ring_char f) 2 /\
              ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              (x2 IN ring_carrier f /\
               y1 IN ring_carrier f /\
               ring_mul f b (ring_pow f y1 2) =
               ring_add f (ring_pow f x2 3)
               (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)) /\
              x2 IN ring_carrier f /\
              y2 IN ring_carrier f /\
              ring_mul f b (ring_pow f y2 2) =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
          ==> montgomery_curve (f,a,b) NONE [49]
          proof
            assume ~(y1 = y2) [50];
            field f /\
            ~num_divides (ring_char f) 2 /\
            ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
            a IN ring_carrier f /\
            b IN ring_carrier f /\
            (x2 IN ring_carrier f /\
             y1 IN ring_carrier f /\
             ring_mul f b (ring_pow f y1 2) =
             ring_add f (ring_pow f x2 3)
             (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)) /\
            x2 IN ring_carrier f /\
            y2 IN ring_carrier f /\
            ring_mul f b (ring_pow f y2 2) =
            ring_add f (ring_pow f x2 3)
            (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
            ==> montgomery_curve (f,a,b) NONE [51]
              by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [montgomery_curve]),50;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),46,50,51;
          y1 = ring_0 f
          ==> field f /\
              ~num_divides (ring_char f) 2 /\
              ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              (x2 IN ring_carrier f /\
               y1 IN ring_carrier f /\
               ring_mul f b (ring_pow f y1 2) =
               ring_add f (ring_pow f x2 3)
               (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)) /\
              x2 IN ring_carrier f /\
              y2 IN ring_carrier f /\
              ring_mul f b (ring_pow f y2 2) =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
          ==> montgomery_curve (f,a,b) NONE [52]
          proof
            assume y1 = ring_0 f [53];
            field f /\
            ~num_divides (ring_char f) 2 /\
            ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
            a IN ring_carrier f /\
            b IN ring_carrier f /\
            (x2 IN ring_carrier f /\
             ring_0 f IN ring_carrier f /\
             ring_mul f b (ring_pow f (ring_0 f) 2) =
             ring_add f (ring_pow f x2 3)
             (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)) /\
            x2 IN ring_carrier f /\
            y2 IN ring_carrier f /\
            ring_mul f b (ring_pow f y2 2) =
            ring_add f (ring_pow f x2 3)
            (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
            ==> montgomery_curve (f,a,b) NONE [54]
              from REWRITE_TAC [montgomery_curve];
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),46,53,54;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT (FIRST_X_ASSUM (DISJ_CASES_THEN ASSUME_TAC))),46,48,49,52;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),46,45,47;
      ~(x1 = x2)
      ==> field f /\
          ~num_divides (ring_char f) 2 /\
          ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          (x1 IN ring_carrier f /\
           y1 IN ring_carrier f /\
           ring_mul f b (ring_pow f y1 2) =
           ring_add f (ring_pow f x1 3)
           (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
          x2 IN ring_carrier f /\
          y2 IN ring_carrier f /\
          ring_mul f b (ring_pow f y2 2) =
          ring_add f (ring_pow f x2 3)
          (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
      ==> montgomery_curve (f,a,b)
          (let l = ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
           let x3 =
               ring_sub f
               (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
               (ring_add f x1 x2) in
           let y3 = ring_sub f (ring_mul f l (ring_sub f x1 x3)) y1 in
           SOME (x3,y3)) [55]
      proof
        assume ~(x1 = x2) [56];
        !l x3 y3.
            ring_sub f (ring_mul f l (ring_sub f x1 x3)) y1 = y3
            ==> ring_sub f
                (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                (ring_add f x1 x2) =
                x3
            ==> ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) = l
            ==> field f /\
                ~num_divides (ring_char f) 2 /\
                ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
                a IN ring_carrier f /\
                b IN ring_carrier f /\
                (x1 IN ring_carrier f /\
                 y1 IN ring_carrier f /\
                 ring_mul f b (ring_pow f y1 2) =
                 ring_add f (ring_pow f x1 3)
                 (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
                x2 IN ring_carrier f /\
                y2 IN ring_carrier f /\
                ring_mul f b (ring_pow f y2 2) =
                ring_add f (ring_pow f x2 3)
                (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
            ==> montgomery_curve (f,a,b) (SOME (x3,y3)) [57]
        proof
          let l x3 y3 be A;
          assume ring_sub f (ring_mul f l (ring_sub f x1 x3)) y1 = y3 [58];
          assume ring_sub f
                 (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                 (ring_add f x1 x2) =
                 x3 [59];
          assume ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) = l [60];
          ring_mul f b (ring_pow f y2 2) =
          ring_add f (ring_pow f x2 3)
          (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
          ==> y2 IN ring_carrier f
          ==> x2 IN ring_carrier f
          ==> ring_mul f b (ring_pow f y1 2) =
              ring_add f (ring_pow f x1 3)
              (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)
          ==> y1 IN ring_carrier f
          ==> x1 IN ring_carrier f
          ==> b IN ring_carrier f
          ==> a IN ring_carrier f
          ==> ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4)
          ==> ~num_divides (ring_char f) 2
          ==> field f
          ==> x3 IN ring_carrier f [61]
          proof
            assume ring_mul f b (ring_pow f y2 2) =
                   ring_add f (ring_pow f x2 3)
                   (ring_add f (ring_mul f a (ring_pow f x2 2)) x2) [62];
            assume y2 IN ring_carrier f [63];
            assume x2 IN ring_carrier f [64];
            assume ring_mul f b (ring_pow f y1 2) =
                   ring_add f (ring_pow f x1 3)
                   (ring_add f (ring_mul f a (ring_pow f x1 2)) x1) [65];
            assume y1 IN ring_carrier f [66];
            assume x1 IN ring_carrier f [67];
            assume b IN ring_carrier f [68];
            assume a IN ring_carrier f [69];
            assume ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) [70];
            assume ~num_divides (ring_char f) 2 [71];
            assume field f [72];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),56,60,59,58,72,71,70,69,68,67,66,65,64,63,62;
          ring_mul f b (ring_pow f y2 2) =
          ring_add f (ring_pow f x2 3)
          (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
          ==> y2 IN ring_carrier f
          ==> x2 IN ring_carrier f
          ==> ring_mul f b (ring_pow f y1 2) =
              ring_add f (ring_pow f x1 3)
              (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)
          ==> y1 IN ring_carrier f
          ==> x1 IN ring_carrier f
          ==> b IN ring_carrier f
          ==> a IN ring_carrier f
          ==> ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4)
          ==> ~num_divides (ring_char f) 2
          ==> field f
          ==> y3 IN ring_carrier f [73]
          proof
            assume ring_mul f b (ring_pow f y2 2) =
                   ring_add f (ring_pow f x2 3)
                   (ring_add f (ring_mul f a (ring_pow f x2 2)) x2) [74];
            assume y2 IN ring_carrier f [75];
            assume x2 IN ring_carrier f [76];
            assume ring_mul f b (ring_pow f y1 2) =
                   ring_add f (ring_pow f x1 3)
                   (ring_add f (ring_mul f a (ring_pow f x1 2)) x1) [77];
            assume y1 IN ring_carrier f [78];
            assume x1 IN ring_carrier f [79];
            assume b IN ring_carrier f [80];
            assume a IN ring_carrier f [81];
            assume ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) [82];
            assume ~num_divides (ring_char f) 2 [83];
            assume field f [84];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),56,60,59,58,84,83,82,81,80,79,78,77,76,75,74;
          ring_mul f b (ring_pow f y2 2) =
          ring_add f (ring_pow f x2 3)
          (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
          ==> y2 IN ring_carrier f
          ==> x2 IN ring_carrier f
          ==> ring_mul f b (ring_pow f y1 2) =
              ring_add f (ring_pow f x1 3)
              (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)
          ==> y1 IN ring_carrier f
          ==> x1 IN ring_carrier f
          ==> b IN ring_carrier f
          ==> a IN ring_carrier f
          ==> ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4)
          ==> ~num_divides (ring_char f) 2
          ==> field f
          ==> ring_mul f b (ring_pow f y3 2) =
              ring_add f (ring_pow f x3 3)
              (ring_add f (ring_mul f a (ring_pow f x3 2)) x3) [85]
          proof
            assume ring_mul f b (ring_pow f y2 2) =
                   ring_add f (ring_pow f x2 3)
                   (ring_add f (ring_mul f a (ring_pow f x2 2)) x2) [86];
            assume y2 IN ring_carrier f [87];
            assume x2 IN ring_carrier f [88];
            assume ring_mul f b (ring_pow f y1 2) =
                   ring_add f (ring_pow f x1 3)
                   (ring_add f (ring_mul f a (ring_pow f x1 2)) x1) [89];
            assume y1 IN ring_carrier f [90];
            assume x1 IN ring_carrier f [91];
            assume b IN ring_carrier f [92];
            assume a IN ring_carrier f [93];
            assume ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) [94];
            assume ~num_divides (ring_char f) 2 [95];
            assume field f [96];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),56,60,59,58,96,95,94,93,92,91,90,89,88,87,86;
          field f /\
          ~num_divides (ring_char f) 2 /\
          ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          (x1 IN ring_carrier f /\
           y1 IN ring_carrier f /\
           ring_mul f b (ring_pow f y1 2) =
           ring_add f (ring_pow f x1 3)
           (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
          x2 IN ring_carrier f /\
          y2 IN ring_carrier f /\
          ring_mul f b (ring_pow f y2 2) =
          ring_add f (ring_pow f x2 3)
          (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
          ==> x3 IN ring_carrier f /\
              y3 IN ring_carrier f /\
              ring_mul f b (ring_pow f y3 2) =
              ring_add f (ring_pow f x3 3)
              (ring_add f (ring_mul f a (ring_pow f x3 2)) x3) [97]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 3 (REPEAT STRIP_TAC),56,60,59,58,61,73,85;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [montgomery_curve]),56,60,59,58,97;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT LET_TAC),56,57;
    qed
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),4,44,55;
    !p1 p2 p1' p2'.
    field f /\
    ~num_divides (ring_char f) 2 /\
    ~(b = ring_0 f \/ ring_pow f a 2 = ring_of_num f 4) /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (p1 IN ring_carrier f /\
    p2 IN ring_carrier f /\
    ring_mul f b (ring_pow f p2 2) =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)) /\
    p1' IN ring_carrier f /\
    p2' IN ring_carrier f /\
    ring_mul f b (ring_pow f p2' 2) =
    ring_add f (ring_pow f p1' 3)
    (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
    ==> montgomery_curve (f,a,b)
    (if p1 = p1'
     then if p2 = p2' /\ ~(p2 = ring_0 f)
        then let l =
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                 (ring_add f
                  (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
                 (ring_of_num f 1)))
                 (ring_mul f (ring_of_num f 2) (ring_mul f b p2')) in
             let x3 =
                 ring_sub f
                 (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                 (ring_mul f (ring_of_num f 2) p1') in
             let y3 = ring_sub f (ring_mul f l (ring_sub f p1' x3)) p2' in
             SOME (x3,y3)
        else NONE
     else let l = ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
        let x3 =
            ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
            (ring_add f p1 p1') in
        let y3 = ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 in
        SOME (x3,y3)) [98] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x1:A";
  parse_term "y1:A";
  parse_term "x2:A";
  parse_term "y2:A"]),3;
    !p1 p2 p1' p2'.
    field f /\
    ~num_divides (ring_char f) 2 /\
    (~(b = ring_0 f) /\ ~(ring_pow f a 2 = ring_of_num f 4)) /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (p1 IN ring_carrier f /\
    p2 IN ring_carrier f /\
    ring_mul f b (ring_pow f p2 2) =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)) /\
    p1' IN ring_carrier f /\
    p2' IN ring_carrier f /\
    ring_mul f b (ring_pow f p2' 2) =
    ring_add f (ring_pow f p1' 3)
    (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
    ==> montgomery_curve (f,a,b)
    (if p1 = p1'
     then if p2 = p2' /\ ~(p2 = ring_0 f)
        then let l =
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                 (ring_add f
                  (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
                 (ring_of_num f 1)))
                 (ring_mul f (ring_of_num f 2) (ring_mul f b p2')) in
             let x3 =
                 ring_sub f
                 (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                 (ring_mul f (ring_of_num f 2) p1') in
             let y3 = ring_sub f (ring_mul f l (ring_sub f p1' x3)) p2' in
             SOME (x3,y3)
        else NONE
     else let l = ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
        let x3 =
            ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
            (ring_add f p1 p1') in
        let y3 = ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 in
        SOME (x3,y3)) [99]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM DE_MORGAN_THM]),98;
  qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [FORALL_OPTION_THM;
  FORALL_PAIR_THM;
  RING_ADD;
  montgomery_nonsingular;
  montgomery_curve;
  montgomery_add]),99;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FIELD_CHAR_NOT2]),2;
|miz}));;

let MONTGOMERY_ADD_LNEG = Miz3_inline.prove
 (`!f a (b:A) p.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_curve(f,a,b) p
        ==> montgomery_add(f,a,b) (montgomery_neg (f,a,b) p) p = NONE`,
  ("@binding:EC/montgomery.ml:219:4:MONTGOMERY_ADD_LNEG:0", {miz|!(f:(A)ring) a b p. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_curve (f,a,b) p
==> montgomery_add (f,a,b) (montgomery_neg (f,a,b) p) p = NONE)
proof
  forall (f :(A)ring) a b p.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) divides 2) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      montgomery_curve ((f :(A)ring),a,b) p
      ==> montgomery_add ((f :(A)ring),a,b)
          (montgomery_neg ((f :(A)ring),a,b) p)
          p =
          NONE [sufficient]
  proof
    let f be (A)ring;
    let a b be A;
    now [sufficient3]
      let x y be A;
      thus field f /\
      ~(ring_char f divides 2) /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      x IN ring_carrier f /\
      y IN ring_carrier f /\
      ring_mul f b (ring_pow f y 2) =
      ring_add f (ring_pow f x 3)
      (ring_add f (ring_mul f a (ring_pow f x 2)) x)
      ==> (if ring_neg f y = y /\ ~(ring_neg f y = ring_0 f)
           then let l =
                    ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                    (ring_add f
                     (ring_mul f (ring_of_num f 2) (ring_mul f a x))
                    (ring_of_num f 1)))
                    (ring_mul f (ring_of_num f 2) (ring_mul f b y)) in
                let x3 =
                    ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                    (ring_mul f (ring_of_num f 2) x) in
                let y3 = ring_sub f (ring_mul f l (ring_sub f x x3)) y in
                SOME (x3,y3)
           else NONE) =
          NONE
      proof
        now [sufficient4]
          assume ring_neg f y = y /\ ~(ring_neg f y = ring_0 f) [hyp];
          thus field f /\
          ~(ring_char f divides 2) /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          x IN ring_carrier f /\
          y IN ring_carrier f /\
          ring_mul f b (ring_pow f y 2) =
          ring_add f (ring_pow f x 3)
          (ring_add f (ring_mul f a (ring_pow f x 2)) x)
          ==> (let l =
                   ring_div f
                   (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                   (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x))
                   (ring_of_num f 1)))
                   (ring_mul f (ring_of_num f 2) (ring_mul f b y)) in
               let x3 =
                   ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                   (ring_mul f (ring_of_num f 2) x) in
               let y3 = ring_sub f (ring_mul f l (ring_sub f x x3)) y in
               SOME (x3,y3)) =
              NONE
          proof
            now [sufficient5]
              assume ring_neg f y = y [hyp2];
              assume ~(ring_neg f y = ring_0 f) [hyp3];
              thus field f /\
              ~(ring_char f divides 2) /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_mul f b (ring_pow f y 2) =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a (ring_pow f x 2)) x)
              ==> (let l =
                       ring_div f
                       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                       (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x))
                       (ring_of_num f 1)))
                       (ring_mul f (ring_of_num f 2) (ring_mul f b y)) in
                   let x3 =
                       ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                       (ring_mul f (ring_of_num f 2) x) in
                   let y3 = ring_sub f (ring_mul f l (ring_sub f x x3)) y in
                   SOME (x3,y3)) =
                  NONE
              proof
                now [sufficient6]
                  let l x3 y3 be A;
                  assume ring_div f
                  (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                  (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x))
                  (ring_of_num f 1)))
                  (ring_mul f (ring_of_num f 2) (ring_mul f b y)) =
                  l [hyp4];
                  assume ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                  (ring_mul f (ring_of_num f 2) x) =
                  x3 [hyp5];
                  assume ring_sub f (ring_mul f l (ring_sub f x x3)) y = y3 [hyp6];
                  thus field f /\
                  ~(ring_char f divides 2) /\
                  a IN ring_carrier f /\
                  b IN ring_carrier f /\
                  x IN ring_carrier f /\
                  y IN ring_carrier f /\
                  ring_mul f b (ring_pow f y 2) =
                  ring_add f (ring_pow f x 3)
                  (ring_add f (ring_mul f a (ring_pow f x 2)) x)
                  ==> SOME (x3,y3) = NONE
                  proof
                    now [sufficient8]
                      assume field f [hyp7];
                      assume ~(ring_char f divides 2) [hyp8];
                      assume a IN ring_carrier f [hyp9];
                      assume b IN ring_carrier f [hyp10];
                      assume x IN ring_carrier f [hyp11];
                      assume y IN ring_carrier f [hyp12];
                      assume ring_mul f b (ring_pow f y 2) =
                      ring_add f (ring_pow f x 3)
                      (ring_add f (ring_mul f a (ring_pow f x 2)) x) [hyp13];
                      thus false by FIELD_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13;
                    end;
                    ~(field f /\
                      ~(ring_char f divides 2) /\
                      a IN ring_carrier f /\
                      b IN ring_carrier f /\
                      x IN ring_carrier f /\
                      y IN ring_carrier f /\
                      ring_mul f b (ring_pow f y 2) =
                      ring_add f (ring_pow f x 3)
                      (ring_add f (ring_mul f a (ring_pow f x 2)) x)) [sufficient7] by REPEAT STRIP_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient8;
                  qed by REWRITE_TAC [option_DISTINCT], sufficient7;
                end;
              qed by REPEAT LET_TAC, hyp2, hyp3, sufficient6;
            end;
          qed by REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)), hyp, sufficient5;
        end;
      qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [])), sufficient4;
    end;
    forall p1 p2.
        field f /\
        ~(ring_char f divides 2) /\
        a IN ring_carrier f /\
        b IN ring_carrier f /\
        p1 IN ring_carrier f /\
        p2 IN ring_carrier f /\
        ring_mul f b (ring_pow f p2 2) =
        ring_add f (ring_pow f p1 3)
        (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)
        ==> (if ring_neg f p2 = p2 /\ ~(ring_neg f p2 = ring_0 f)
             then let l =
                      ring_div f
                      (ring_add f
                       (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
                      (ring_add f
                       (ring_mul f (ring_of_num f 2) (ring_mul f a p1))
                      (ring_of_num f 1)))
                      (ring_mul f (ring_of_num f 2) (ring_mul f b p2)) in
                  let x3 =
                      ring_sub f
                      (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                      (ring_mul f (ring_of_num f 2) p1) in
                  let y3 = ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 in
                  SOME (x3,y3)
             else NONE) =
            NONE [sufficient2] by MAP_EVERY X_GEN_TAC [`x:A`; `y:A`], sufficient3;
  qed by SIMP_TAC
    [FORALL_OPTION_THM;
    FORALL_PAIR_THM;
    RING_ADD;
    montgomery_curve;
    montgomery_neg;
    montgomery_add], sufficient2;
qed by REWRITE_TAC [FIELD_CHAR_NOT2], sufficient;
|miz}));;

let MONTGOMERY_ADD_SYM = Miz3_inline.prove
 (`!f a (b:A) p q.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_curve(f,a,b) p /\ montgomery_curve(f,a,b) q
        ==> montgomery_add (f,a,b) p q = montgomery_add (f,a,b) q p`,
  ("@binding:EC/montgomery.ml:237:4:MONTGOMERY_ADD_SYM:0", {miz|!(f :(A)ring) a b p q.
    field (f :(A)ring) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    montgomery_curve ((f :(A)ring),a,b) p /\
    montgomery_curve ((f :(A)ring),a,b) q
    ==> montgomery_add ((f :(A)ring),a,b) p q =
        montgomery_add ((f :(A)ring),a,b) q p [1]
proof
  let f be (A)ring;
  let a b be A;
  !y1 y2 x1 x2.
      field f /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_mul f b (ring_pow f y1 2) =
       ring_add f (ring_pow f x1 3)
       (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
      x2 IN ring_carrier f /\
      y2 IN ring_carrier f /\
      ring_mul f b (ring_pow f y2 2) =
      ring_add f (ring_pow f x2 3)
      (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
      ==> (if x1 = x2
           then if y1 = y2 /\ ~(y1 = ring_0 f)
                then let l =
                         ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x2 2))
                         (ring_add f
                          (ring_mul f (ring_of_num f 2)
                          (ring_mul f a x2))
                         (ring_of_num f 1)))
                         (ring_mul f (ring_of_num f 2)
                         (ring_mul f b y2)) in
                     let x3 =
                         ring_sub f
                         (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                         (ring_mul f (ring_of_num f 2) x2) in
                     let y3 =
                         ring_sub f (ring_mul f l (ring_sub f x2 x3))
                         y2 in
                     SOME (x3,y3)
                else NONE
           else let l =
                    ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
                let x3 =
                    ring_sub f
                    (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                    (ring_add f x1 x2) in
                let y3 =
                    ring_sub f (ring_mul f l (ring_sub f x1 x3)) y1 in
                SOME (x3,y3)) =
          (if x2 = x1
           then if y2 = y1 /\ ~(y2 = ring_0 f)
                then let l =
                         ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x1 2))
                         (ring_add f
                          (ring_mul f (ring_of_num f 2)
                          (ring_mul f a x1))
                         (ring_of_num f 1)))
                         (ring_mul f (ring_of_num f 2)
                         (ring_mul f b y1)) in
                     let x3 =
                         ring_sub f
                         (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                         (ring_mul f (ring_of_num f 2) x1) in
                     let y3 =
                         ring_sub f (ring_mul f l (ring_sub f x1 x3))
                         y1 in
                     SOME (x3,y3)
                else NONE
           else let l =
                    ring_div f (ring_sub f y1 y2) (ring_sub f x1 x2) in
                let x3 =
                    ring_sub f
                    (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                    (ring_add f x2 x1) in
                let y3 =
                    ring_sub f (ring_mul f l (ring_sub f x2 x3)) y2 in
                SOME (x3,y3)) [2]
  proof
    let y1 y2 x1 x2 be A;
    y2 = ring_0 f
    ==> y1 = y2 /\ ~(y1 = ring_0 f)
    ==> x1 = x2
    ==> field f /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    x2 IN ring_carrier f /\
    ring_0 f IN ring_carrier f /\
    ring_mul f b (ring_pow f (ring_0 f) 2) =
    ring_add f (ring_pow f x2 3)
    (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
    ==> (let l =
    ring_div f
    (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
    (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
    (ring_of_num f 1)))
    (ring_mul f (ring_of_num f 2) (ring_mul f b (ring_0 f))) in
    let x3 =
    ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
    (ring_mul f (ring_of_num f 2) x2) in
    let y3 = ring_sub f (ring_mul f l (ring_sub f x2 x3)) (ring_0 f) in
    SOME (x3,y3)) =
    NONE [3]
    proof
      assume y2 = ring_0 f [4];
      assume y1 = y2 /\ ~(y1 = ring_0 f) [5];
      assume x1 = x2 [6];
      ~(y1 = ring_0 f)
      ==> y1 = y2
      ==> field f /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          x2 IN ring_carrier f /\
          ring_0 f IN ring_carrier f /\
          ring_mul f b (ring_pow f (ring_0 f) 2) =
          ring_add f (ring_pow f x2 3)
          (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
      ==> (let l =
               ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
               (ring_add f
                (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
               (ring_of_num f 1)))
               (ring_mul f (ring_of_num f 2) (ring_mul f b (ring_0 f))) in
           let x3 =
               ring_sub f
               (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
               (ring_mul f (ring_of_num f 2) x2) in
           let y3 =
               ring_sub f (ring_mul f l (ring_sub f x2 x3)) (ring_0 f) in
           SOME (x3,y3)) =
          NONE [7]
      proof
        assume ~(y1 = ring_0 f) [8];
        assume y1 = y2 [9];
        ~(ring_0 f = ring_0 f)
        ==> field f /\
            a IN ring_carrier f /\
            b IN ring_carrier f /\
            x2 IN ring_carrier f /\
            ring_0 f IN ring_carrier f /\
            ring_mul f b (ring_pow f (ring_0 f) 2) =
            ring_add f (ring_pow f x2 3)
            (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
        ==> (let l =
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                 (ring_add f
                  (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                 (ring_of_num f 1)))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f b (ring_0 f))) in
             let x3 =
                 ring_sub f
                 (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                 (ring_mul f (ring_of_num f 2) x2) in
             let y3 =
                 ring_sub f (ring_mul f l (ring_sub f x2 x3))
                 (ring_0 f) in
             SOME (x3,y3)) =
            NONE [10]
        proof
          assume ~(ring_0 f = ring_0 f) [11];
          !l x3 y3.
              ring_sub f (ring_mul f l (ring_sub f x2 x3)) (ring_0 f) =
              y3
              ==> ring_sub f
                  (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                  (ring_mul f (ring_of_num f 2) x2) =
                  x3
              ==> ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                  (ring_add f
                   (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                  (ring_of_num f 1)))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f b (ring_0 f))) =
                  l
              ==> field f /\
                  a IN ring_carrier f /\
                  b IN ring_carrier f /\
                  x2 IN ring_carrier f /\
                  ring_0 f IN ring_carrier f /\
                  ring_mul f b (ring_pow f (ring_0 f) 2) =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
              ==> SOME (x3,y3) = NONE [12]
          proof
            let l x3 y3 be A;
            assume ring_sub f (ring_mul f l (ring_sub f x2 x3))
                   (ring_0 f) =
                   y3 [13];
            assume ring_sub f
                   (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                   (ring_mul f (ring_of_num f 2) x2) =
                   x3 [14];
            assume ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                   (ring_add f
                    (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                   (ring_of_num f 1)))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f b (ring_0 f))) =
                   l [15];
            ring_mul f b (ring_pow f (ring_0 f) 2) =
            ring_add f (ring_pow f x2 3)
            (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
            ==> ring_0 f IN ring_carrier f
            ==> x2 IN ring_carrier f
            ==> b IN ring_carrier f
            ==> a IN ring_carrier f
            ==> field f
            ==> F [16]
            proof
              assume ring_mul f b (ring_pow f (ring_0 f) 2) =
                     ring_add f (ring_pow f x2 3)
                     (ring_add f (ring_mul f a (ring_pow f x2 2)) x2) [17];
              assume ring_0 f IN ring_carrier f [18];
              assume x2 IN ring_carrier f [19];
              assume b IN ring_carrier f [20];
              assume a IN ring_carrier f [21];
              assume field f [22];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),11,15,14,13,22,21,20,19,18,17;
            ~(field f /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              x2 IN ring_carrier f /\
              ring_0 f IN ring_carrier f /\
              ring_mul f b (ring_pow f (ring_0 f) 2) =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),11,15,14,13,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),11,15,14,13,23;
        qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT LET_TAC),11,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),6,4,9,8,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,7;
    y2 = y1 /\ ~(y2 = ring_0 f)
    ==> ~(y1 = y2 /\ ~(y1 = ring_0 f))
    ==> x1 = x2
    ==> field f /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    x2 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    ring_mul f b (ring_pow f y1 2) =
    ring_add f (ring_pow f x2 3)
    (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
    ==> NONE =
    (let l =
    ring_div f
    (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
    (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
    (ring_of_num f 1)))
    (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) in
    let x3 =
    ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
    (ring_mul f (ring_of_num f 2) x2) in
    let y3 = ring_sub f (ring_mul f l (ring_sub f x2 x3)) y1 in SOME (x3,y3)) [24]
    proof
      assume y2 = y1 /\ ~(y2 = ring_0 f) [25];
      assume ~(y1 = y2 /\ ~(y1 = ring_0 f)) [26];
      assume x1 = x2 [27];
      y2 = y1 /\ ~(y2 = ring_0 f)
      ==> ~(y1 = y2) \/ y1 = ring_0 f
      ==> field f /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          x2 IN ring_carrier f /\
          y1 IN ring_carrier f /\
          ring_mul f b (ring_pow f y1 2) =
          ring_add f (ring_pow f x2 3)
          (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
      ==> NONE =
          (let l =
               ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
               (ring_add f
                (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
               (ring_of_num f 1)))
               (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) in
           let x3 =
               ring_sub f
               (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
               (ring_mul f (ring_of_num f 2) x2) in
           let y3 = ring_sub f (ring_mul f l (ring_sub f x2 x3)) y1 in
           SOME (x3,y3)) [28]
      proof
        assume y2 = y1 /\ ~(y2 = ring_0 f) [29];
        assume ~(y1 = y2) \/ y1 = ring_0 f [30];
        ~(y1 = y2)
        ==> field f /\
            a IN ring_carrier f /\
            b IN ring_carrier f /\
            x2 IN ring_carrier f /\
            y1 IN ring_carrier f /\
            ring_mul f b (ring_pow f y1 2) =
            ring_add f (ring_pow f x2 3)
            (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
        ==> NONE =
            (let l =
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                 (ring_add f
                  (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                 (ring_of_num f 1)))
                 (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) in
             let x3 =
                 ring_sub f
                 (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                 (ring_mul f (ring_of_num f 2) x2) in
             let y3 = ring_sub f (ring_mul f l (ring_sub f x2 x3)) y1 in
             SOME (x3,y3)) [31]
        proof
          assume ~(y1 = y2) [32];
          ~(y2 = ring_0 f)
          ==> y2 = y1
          ==> field f /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              x2 IN ring_carrier f /\
              y1 IN ring_carrier f /\
              ring_mul f b (ring_pow f y1 2) =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
          ==> NONE =
              (let l =
                   ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                   (ring_add f
                    (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                   (ring_of_num f 1)))
                   (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) in
               let x3 =
                   ring_sub f
                   (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                   (ring_mul f (ring_of_num f 2) x2) in
               let y3 = ring_sub f (ring_mul f l (ring_sub f x2 x3)) y1 in
               SOME (x3,y3)) [33]
          proof
            assume ~(y2 = ring_0 f) [34];
            assume y2 = y1 [35];
            ~(y1 = ring_0 f)
            ==> ~(y1 = y1)
            ==> field f /\
                a IN ring_carrier f /\
                b IN ring_carrier f /\
                x2 IN ring_carrier f /\
                y1 IN ring_carrier f /\
                ring_mul f b (ring_pow f y1 2) =
                ring_add f (ring_pow f x2 3)
                (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
            ==> NONE =
                (let l =
                     ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                     (ring_add f
                      (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                     (ring_of_num f 1)))
                     (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) in
                 let x3 =
                     ring_sub f
                     (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                     (ring_mul f (ring_of_num f 2) x2) in
                 let y3 =
                     ring_sub f (ring_mul f l (ring_sub f x2 x3)) y1 in
                 SOME (x3,y3)) [36]
            proof
              assume ~(y1 = ring_0 f) [37];
              assume ~(y1 = y1) [38];
              !l x3 y3.
                  ring_sub f (ring_mul f l (ring_sub f x2 x3)) y1 = y3
                  ==> ring_sub f
                      (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                      (ring_mul f (ring_of_num f 2) x2) =
                      x3
                  ==> ring_div f
                      (ring_add f
                       (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                      (ring_add f
                       (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                      (ring_of_num f 1)))
                      (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) =
                      l
                  ==> field f /\
                      a IN ring_carrier f /\
                      b IN ring_carrier f /\
                      x2 IN ring_carrier f /\
                      y1 IN ring_carrier f /\
                      ring_mul f b (ring_pow f y1 2) =
                      ring_add f (ring_pow f x2 3)
                      (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
                  ==> NONE = SOME (x3,y3) [39]
              proof
                let l x3 y3 be A;
                assume ring_sub f (ring_mul f l (ring_sub f x2 x3)) y1 =
                       y3 [40];
                assume ring_sub f
                       (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                       (ring_mul f (ring_of_num f 2) x2) =
                       x3 [41];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f x2 2))
                       (ring_add f
                        (ring_mul f (ring_of_num f 2)
                        (ring_mul f a x2))
                       (ring_of_num f 1)))
                       (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) =
                       l [42];
                ring_mul f b (ring_pow f y1 2) =
                ring_add f (ring_pow f x2 3)
                (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
                ==> y1 IN ring_carrier f
                ==> x2 IN ring_carrier f
                ==> b IN ring_carrier f
                ==> a IN ring_carrier f
                ==> field f
                ==> F [43]
                proof
                  assume ring_mul f b (ring_pow f y1 2) =
                         ring_add f (ring_pow f x2 3)
                         (ring_add f (ring_mul f a (ring_pow f x2 2))
                         x2) [44];
                  assume y1 IN ring_carrier f [45];
                  assume x2 IN ring_carrier f [46];
                  assume b IN ring_carrier f [47];
                  assume a IN ring_carrier f [48];
                  assume field f [49];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),38,37,42,41,40,49,48,47,46,45,44;
                ~(field f /\
                  a IN ring_carrier f /\
                  b IN ring_carrier f /\
                  x2 IN ring_carrier f /\
                  y1 IN ring_carrier f /\
                  ring_mul f b (ring_pow f y1 2) =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)) [50]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),38,37,42,41,40,43;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),38,37,42,41,40,50;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT LET_TAC),38,37,39;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),27,32,35,34,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),27,29,32,33;
        y1 = ring_0 f
        ==> field f /\
            a IN ring_carrier f /\
            b IN ring_carrier f /\
            x2 IN ring_carrier f /\
            y1 IN ring_carrier f /\
            ring_mul f b (ring_pow f y1 2) =
            ring_add f (ring_pow f x2 3)
            (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
        ==> NONE =
            (let l =
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                 (ring_add f
                  (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                 (ring_of_num f 1)))
                 (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) in
             let x3 =
                 ring_sub f
                 (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                 (ring_mul f (ring_of_num f 2) x2) in
             let y3 = ring_sub f (ring_mul f l (ring_sub f x2 x3)) y1 in
             SOME (x3,y3)) [51]
        proof
          assume y1 = ring_0 f [52];
          ~(y2 = ring_0 f)
          ==> y2 = y1
          ==> field f /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              x2 IN ring_carrier f /\
              y1 IN ring_carrier f /\
              ring_mul f b (ring_pow f y1 2) =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
          ==> NONE =
              (let l =
                   ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                   (ring_add f
                    (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                   (ring_of_num f 1)))
                   (ring_mul f (ring_of_num f 2) (ring_mul f b y1)) in
               let x3 =
                   ring_sub f
                   (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                   (ring_mul f (ring_of_num f 2) x2) in
               let y3 = ring_sub f (ring_mul f l (ring_sub f x2 x3)) y1 in
               SOME (x3,y3)) [53]
          proof
            assume ~(y2 = ring_0 f) [54];
            assume y2 = y1 [55];
            ~(ring_0 f = ring_0 f)
            ==> field f /\
                a IN ring_carrier f /\
                b IN ring_carrier f /\
                x2 IN ring_carrier f /\
                ring_0 f IN ring_carrier f /\
                ring_mul f b (ring_pow f (ring_0 f) 2) =
                ring_add f (ring_pow f x2 3)
                (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
            ==> NONE =
                (let l =
                     ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                     (ring_add f
                      (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                     (ring_of_num f 1)))
                     (ring_mul f (ring_of_num f 2)
                     (ring_mul f b (ring_0 f))) in
                 let x3 =
                     ring_sub f
                     (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                     (ring_mul f (ring_of_num f 2) x2) in
                 let y3 =
                     ring_sub f (ring_mul f l (ring_sub f x2 x3))
                     (ring_0 f) in
                 SOME (x3,y3)) [56]
            proof
              assume ~(ring_0 f = ring_0 f) [57];
              !l x3 y3.
                  ring_sub f (ring_mul f l (ring_sub f x2 x3))
                  (ring_0 f) =
                  y3
                  ==> ring_sub f
                      (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                      (ring_mul f (ring_of_num f 2) x2) =
                      x3
                  ==> ring_div f
                      (ring_add f
                       (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                      (ring_add f
                       (ring_mul f (ring_of_num f 2) (ring_mul f a x2))
                      (ring_of_num f 1)))
                      (ring_mul f (ring_of_num f 2)
                      (ring_mul f b (ring_0 f))) =
                      l
                  ==> field f /\
                      a IN ring_carrier f /\
                      b IN ring_carrier f /\
                      x2 IN ring_carrier f /\
                      ring_0 f IN ring_carrier f /\
                      ring_mul f b (ring_pow f (ring_0 f) 2) =
                      ring_add f (ring_pow f x2 3)
                      (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
                  ==> NONE = SOME (x3,y3) [58]
              proof
                let l x3 y3 be A;
                assume ring_sub f (ring_mul f l (ring_sub f x2 x3))
                       (ring_0 f) =
                       y3 [59];
                assume ring_sub f
                       (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                       (ring_mul f (ring_of_num f 2) x2) =
                       x3 [60];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f x2 2))
                       (ring_add f
                        (ring_mul f (ring_of_num f 2)
                        (ring_mul f a x2))
                       (ring_of_num f 1)))
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f b (ring_0 f))) =
                       l [61];
                ring_mul f b (ring_pow f (ring_0 f) 2) =
                ring_add f (ring_pow f x2 3)
                (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
                ==> ring_0 f IN ring_carrier f
                ==> x2 IN ring_carrier f
                ==> b IN ring_carrier f
                ==> a IN ring_carrier f
                ==> field f
                ==> F [62]
                proof
                  assume ring_mul f b (ring_pow f (ring_0 f) 2) =
                         ring_add f (ring_pow f x2 3)
                         (ring_add f (ring_mul f a (ring_pow f x2 2))
                         x2) [63];
                  assume ring_0 f IN ring_carrier f [64];
                  assume x2 IN ring_carrier f [65];
                  assume b IN ring_carrier f [66];
                  assume a IN ring_carrier f [67];
                  assume field f [68];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),57,61,60,59,68,67,66,65,64,63;
                ~(field f /\
                  a IN ring_carrier f /\
                  b IN ring_carrier f /\
                  x2 IN ring_carrier f /\
                  ring_0 f IN ring_carrier f /\
                  ring_mul f b (ring_pow f (ring_0 f) 2) =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)) [69]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),57,61,60,59,62;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),57,61,60,59,69;
            qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT LET_TAC),57,58;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),27,52,55,54,56;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),27,29,52,53;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT (FIRST_X_ASSUM (DISJ_CASES_THEN ASSUME_TAC))),27,30,29,31,51;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),27,26,25,28;
    ~(x1 = x2)
    ==> field f /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (x1 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    ring_mul f b (ring_pow f y1 2) =
    ring_add f (ring_pow f x1 3)
    (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
    x2 IN ring_carrier f /\
    y2 IN ring_carrier f /\
    ring_mul f b (ring_pow f y2 2) =
    ring_add f (ring_pow f x2 3)
    (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
    ==> (let l = ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
    let x3 =
    ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
    (ring_add f x1 x2) in
    let y3 = ring_sub f (ring_mul f l (ring_sub f x1 x3)) y1 in SOME (x3,y3)) =
    (let l = ring_div f (ring_sub f y1 y2) (ring_sub f x1 x2) in
    let x3 =
    ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
    (ring_add f x2 x1) in
    let y3 = ring_sub f (ring_mul f l (ring_sub f x2 x3)) y2 in SOME (x3,y3)) [70]
    proof
      assume ~(x1 = x2) [71];
      !l' l x3' y3' x3 y3.
          ring_sub f (ring_mul f l' (ring_sub f x1 x3')) y1 = y3'
          ==> ring_sub f
              (ring_sub f (ring_mul f b (ring_pow f l' 2)) a)
              (ring_add f x1 x2) =
              x3'
          ==> ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) = l'
          ==> ring_sub f (ring_mul f l (ring_sub f x2 x3)) y2 = y3
          ==> ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
              (ring_add f x2 x1) =
              x3
          ==> ring_div f (ring_sub f y1 y2) (ring_sub f x1 x2) = l
          ==> field f /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              (x1 IN ring_carrier f /\
               y1 IN ring_carrier f /\
               ring_mul f b (ring_pow f y1 2) =
               ring_add f (ring_pow f x1 3)
               (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
              x2 IN ring_carrier f /\
              y2 IN ring_carrier f /\
              ring_mul f b (ring_pow f y2 2) =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
          ==> SOME (x3',y3') = SOME (x3,y3) [72]
      proof
        let l' l x3' y3' x3 y3 be A;
        assume ring_sub f (ring_mul f l' (ring_sub f x1 x3')) y1 = y3' [73];
        assume ring_sub f
               (ring_sub f (ring_mul f b (ring_pow f l' 2)) a)
               (ring_add f x1 x2) =
               x3' [74];
        assume ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) = l' [75];
        assume ring_sub f (ring_mul f l (ring_sub f x2 x3)) y2 = y3 [76];
        assume ring_sub f
               (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
               (ring_add f x2 x1) =
               x3 [77];
        assume ring_div f (ring_sub f y1 y2) (ring_sub f x1 x2) = l [78];
        ring_mul f b (ring_pow f y2 2) =
        ring_add f (ring_pow f x2 3)
        (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
        ==> y2 IN ring_carrier f
        ==> x2 IN ring_carrier f
        ==> ring_mul f b (ring_pow f y1 2) =
            ring_add f (ring_pow f x1 3)
            (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)
        ==> y1 IN ring_carrier f
        ==> x1 IN ring_carrier f
        ==> b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> field f
        ==> x3' = x3 [79]
        proof
          assume ring_mul f b (ring_pow f y2 2) =
                 ring_add f (ring_pow f x2 3)
                 (ring_add f (ring_mul f a (ring_pow f x2 2)) x2) [80];
          assume y2 IN ring_carrier f [81];
          assume x2 IN ring_carrier f [82];
          assume ring_mul f b (ring_pow f y1 2) =
                 ring_add f (ring_pow f x1 3)
                 (ring_add f (ring_mul f a (ring_pow f x1 2)) x1) [83];
          assume y1 IN ring_carrier f [84];
          assume x1 IN ring_carrier f [85];
          assume b IN ring_carrier f [86];
          assume a IN ring_carrier f [87];
          assume field f [88];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),71,78,77,76,75,74,73,88,87,86,85,84,83,82,81,80;
        ring_mul f b (ring_pow f y2 2) =
        ring_add f (ring_pow f x2 3)
        (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
        ==> y2 IN ring_carrier f
        ==> x2 IN ring_carrier f
        ==> ring_mul f b (ring_pow f y1 2) =
            ring_add f (ring_pow f x1 3)
            (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)
        ==> y1 IN ring_carrier f
        ==> x1 IN ring_carrier f
        ==> b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> field f
        ==> y3' = y3 [89]
        proof
          assume ring_mul f b (ring_pow f y2 2) =
                 ring_add f (ring_pow f x2 3)
                 (ring_add f (ring_mul f a (ring_pow f x2 2)) x2) [90];
          assume y2 IN ring_carrier f [91];
          assume x2 IN ring_carrier f [92];
          assume ring_mul f b (ring_pow f y1 2) =
                 ring_add f (ring_pow f x1 3)
                 (ring_add f (ring_mul f a (ring_pow f x1 2)) x1) [93];
          assume y1 IN ring_carrier f [94];
          assume x1 IN ring_carrier f [95];
          assume b IN ring_carrier f [96];
          assume a IN ring_carrier f [97];
          assume field f [98];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),71,78,77,76,75,74,73,98,97,96,95,94,93,92,91,90;
        field f /\
        a IN ring_carrier f /\
        b IN ring_carrier f /\
        (x1 IN ring_carrier f /\
         y1 IN ring_carrier f /\
         ring_mul f b (ring_pow f y1 2) =
         ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
        x2 IN ring_carrier f /\
        y2 IN ring_carrier f /\
        ring_mul f b (ring_pow f y2 2) =
        ring_add f (ring_pow f x2 3)
        (ring_add f (ring_mul f a (ring_pow f x2 2)) x2)
        ==> x3' = x3 /\ y3' = y3 [99]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),71,78,77,76,75,74,73,79,89;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),71,78,77,76,75,74,73,99;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT LET_TAC),71,72;
  qed
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),3,24,70;
  !p1 p2 p1' p2'.
      field f /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      (p1 IN ring_carrier f /\
       p2 IN ring_carrier f /\
       ring_mul f b (ring_pow f p2 2) =
       ring_add f (ring_pow f p1 3)
       (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)) /\
      p1' IN ring_carrier f /\
      p2' IN ring_carrier f /\
      ring_mul f b (ring_pow f p2' 2) =
      ring_add f (ring_pow f p1' 3)
      (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
      ==> (if p1 = p1'
           then if p2 = p2' /\ ~(p2 = ring_0 f)
                then let l =
                         ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f p1' 2))
                         (ring_add f
                          (ring_mul f (ring_of_num f 2)
                          (ring_mul f a p1'))
                         (ring_of_num f 1)))
                         (ring_mul f (ring_of_num f 2)
                         (ring_mul f b p2')) in
                     let x3 =
                         ring_sub f
                         (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                         (ring_mul f (ring_of_num f 2) p1') in
                     let y3 =
                         ring_sub f (ring_mul f l (ring_sub f p1' x3))
                         p2' in
                     SOME (x3,y3)
                else NONE
           else let l =
                    ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
                let x3 =
                    ring_sub f
                    (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                    (ring_add f p1 p1') in
                let y3 =
                    ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 in
                SOME (x3,y3)) =
          (if p1' = p1
           then if p2' = p2 /\ ~(p2' = ring_0 f)
                then let l =
                         ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f p1 2))
                         (ring_add f
                          (ring_mul f (ring_of_num f 2)
                          (ring_mul f a p1))
                         (ring_of_num f 1)))
                         (ring_mul f (ring_of_num f 2)
                         (ring_mul f b p2)) in
                     let x3 =
                         ring_sub f
                         (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                         (ring_mul f (ring_of_num f 2) p1) in
                     let y3 =
                         ring_sub f (ring_mul f l (ring_sub f p1 x3))
                         p2 in
                     SOME (x3,y3)
                else NONE
           else let l =
                    ring_div f (ring_sub f p2 p2') (ring_sub f p1 p1') in
                let x3 =
                    ring_sub f
                    (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
                    (ring_add f p1' p1) in
                let y3 =
                    ring_sub f (ring_mul f l (ring_sub f p1' x3)) p2' in
                SOME (x3,y3)) [100] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x1:A";
  parse_term "y1:A";
  parse_term "x2:A";
  parse_term "y2:A"]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [FORALL_OPTION_THM;
  FORALL_PAIR_THM;
  RING_ADD;
  montgomery_curve;
  montgomery_add]),100;
|miz}));;

let MONTGOMERY_ADD_ASSOC = prove
 (`!f a (b:A) p q r.
        field f /\ ~(ring_char f = 2) /\
        montgomery_nonsingular(f,a,b) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_curve(f,a,b) p /\
        montgomery_curve(f,a,b) q /\
        montgomery_curve(f,a,b) r
        ==> montgomery_add (f,a,b) p (montgomery_add (f,a,b) q r) =
            montgomery_add (f,a,b) (montgomery_add (f,a,b) p q) r`,
  let assoclemma = Miz3_inline.prove
   (`!f (a:A) b x1 y1 x2 y2.
          field f /\
          montgomery_nonsingular(f,a,b) /\
          a IN ring_carrier f /\ b IN ring_carrier f /\
          montgomery_curve(f,a,b) (SOME(x1,y1)) /\
          montgomery_curve(f,a,b) (SOME(x2,y2))
          ==> (~(SOME(x2,y2) = SOME(x1,y1)) /\
               ~(SOME(x2,y2) = montgomery_neg (f,a,b) (SOME(x1,y1))) <=>
               ~(x1 = x2))`,
    ("@binding:EC/montgomery.ml:267:19:__miz3_local_12189:0", {miz|!(f:(A)ring) a b x1 y1 x2 y2. (field f /\
montgomery_nonsingular (f,a,b) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_curve (f,a,b) (SOME (x1,y1)) /\
montgomery_curve (f,a,b) (SOME (x2,y2))
==> (~(SOME (x2,y2) = SOME (x1,y1)) /\
     ~(SOME (x2,y2) = montgomery_neg (f,a,b) (SOME (x1,y1))) <=>
     ~(x1 = x2)))
proof
  (!(f :(A)ring).
   forall a b x1 y1 x2 y2.
       field f /\
       (~(b = ring_0 f) /\ ~(ring_pow f a 2 = ring_of_num f 4)) /\
       a IN ring_carrier f /\
       b IN ring_carrier f /\
       montgomery_curve (f,a,b) (SOME (x1,y1)) /\
       montgomery_curve (f,a,b) (SOME (x2,y2))
       ==> (~(SOME (x2,y2) = SOME (x1,y1)) /\
            ~(SOME (x2,y2) = montgomery_neg (f,a,b) (SOME (x1,y1))) <=>
            ~(x1 = x2))) [sufficient] by (REWRITE_TAC [montgomery_curve; montgomery_neg; option_INJ; PAIR_EQ] THEN FIELD_TAC);
qed by REWRITE_TAC [montgomery_nonsingular], sufficient;
|miz})) in
  (Miz3_inline.tactic ("@binding:EC/montgomery.ml:257:4:MONTGOMERY_ADD_ASSOC:0", {miz|!f a (b:A) p q r.
        field f /\ ~(ring_char f = 2) /\
        montgomery_nonsingular(f,a,b) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_curve(f,a,b) p /\
        montgomery_curve(f,a,b) q /\
        montgomery_curve(f,a,b) r
        ==> montgomery_add (f,a,b) p (montgomery_add (f,a,b) q r) =
            montgomery_add (f,a,b) (montgomery_add (f,a,b) p q) r by exec_tactic "let assoclemma = (Miz3_import_facts.get \"@binding:EC/montgomery.ml:267:19:__miz3_local_12189:0\") in\n  REWRITE_TAC[FIELD_CHAR_NOT2] THEN\n  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN\n  X_GEN_TAC `f:A ring` THEN REPEAT DISCH_TAC THEN\n  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN REPEAT DISCH_TAC THEN\n  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC; RIGHT_IMP_FORALL_THM] THEN\n  MATCH_MP_TAC ASSOCIATIVITY_LEMMA THEN\n  MAP_EVERY EXISTS_TAC [`montgomery_neg(f,a:A,b)`; `NONE:(A#A)option`] THEN\n  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN\n  REWRITE_TAC(CONJUNCT1 montgomery_curve :: CONJUNCT1 montgomery_neg ::\n              fst(chop_list 2 (CONJUNCTS montgomery_add))) THEN\n  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC] THENL\n   [REPEAT CONJ_TAC THEN\n    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`] THEN REPEAT CONJ_TAC THEN\n    TRY(MAP_EVERY X_GEN_TAC [`x2:A`; `y2:A`]) THEN REPEAT CONJ_TAC THEN\n    TRY(MAP_EVERY X_GEN_TAC [`x3:A`; `y3:A`]) THEN REPEAT CONJ_TAC;\n    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`] THEN\n    ASM_SIMP_TAC[assoclemma; DE_MORGAN_THM] THEN\n    REWRITE_TAC[option_DISTINCT] THEN\n    REPEAT GEN_TAC THEN REWRITE_TAC[montgomery_curve] THEN\n    STRIP_TAC THEN STRIP_TAC THEN\n    ASM_REWRITE_TAC[montgomery_add]] THEN\n  REWRITE_TAC[montgomery_curve; montgomery_add; montgomery_neg] THEN\n  REPEAT(GEN_TAC ORELSE CONJ_TAC) THEN\n  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN\n  REPEAT LET_TAC THEN\n  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN\n  REPEAT STRIP_TAC THEN\n  REWRITE_TAC[montgomery_curve; montgomery_add; montgomery_neg] THEN\n  REPEAT(GEN_TAC ORELSE CONJ_TAC) THEN\n  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN\n  REPEAT LET_TAC THEN\n  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN\n  REPEAT STRIP_TAC THEN\n  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN\n  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check\n    (fun th -> is_eq(concl th) && is_var(lhand(concl th)) &&\n               is_var(rand(concl th))))) THEN\n  TRY RING_CARRIER_TAC THEN\n  RULE_ASSUM_TAC(REWRITE_RULE[montgomery_nonsingular]) THEN FIELD_TAC THEN\n  NOT_RING_CHAR_DIVIDES_TAC";
|miz})));;

let MONTGOMERY_GROUP = Miz3_inline.prove
 (`!f a (b:A).
      field f /\ ~(ring_char f = 2) /\
      a IN ring_carrier f /\ b IN ring_carrier f /\
      montgomery_nonsingular(f,a,b)
      ==> group_carrier(montgomery_group(f,a,b)) = montgomery_curve(f,a,b) /\
          group_id(montgomery_group(f,a,b)) = NONE /\
          group_inv(montgomery_group(f,a,b)) = montgomery_neg(f,a,b) /\
          group_mul(montgomery_group(f,a,b)) = montgomery_add(f,a,b)`,
  ("@binding:EC/montgomery.ml:321:4:MONTGOMERY_GROUP:0", {miz|!(f:(A)ring) a b. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_nonsingular (f,a,b)
==> group_carrier (montgomery_group (f,a,b)) = montgomery_curve (f,a,b) /\
    group_id (montgomery_group (f,a,b)) = NONE /\
    group_inv (montgomery_group (f,a,b)) = montgomery_neg (f,a,b) /\
    group_mul (montgomery_group (f,a,b)) = montgomery_add (f,a,b))
proof
  let f be (A)ring;
  let a b be A;
  assume field f /\
  ~(ring_char f = 2) /\
  a IN ring_carrier f /\
  b IN ring_carrier f /\
  montgomery_nonsingular (f,a,b) [hyp];
  NONE IN montgomery_curve (f,a,b) [branch] by REWRITE_TAC [IN; montgomery_curve];
  forall x.
      x IN montgomery_curve (f,a,b)
      ==> montgomery_neg (f,a,b) x IN montgomery_curve (f,a,b) [branch2] by (REWRITE_TAC [IN] THEN ASM_SIMP_TAC [MONTGOMERY_CURVE_NEG; FIELD_IMP_INTEGRAL_DOMAIN]), hyp;
  forall x y.
      x IN montgomery_curve (f,a,b) /\ y IN montgomery_curve (f,a,b)
      ==> montgomery_add (f,a,b) x y IN montgomery_curve (f,a,b) [branch3] by (REWRITE_TAC [IN] THEN ASM_SIMP_TAC [MONTGOMERY_CURVE_ADD]), hyp;
  forall x y z.
      x IN montgomery_curve (f,a,b) /\
      y IN montgomery_curve (f,a,b) /\
      z IN montgomery_curve (f,a,b)
      ==> montgomery_add (f,a,b) x (montgomery_add (f,a,b) y z) =
          montgomery_add (f,a,b) (montgomery_add (f,a,b) x y) z [branch4] by (REWRITE_TAC [IN] THEN ASM_SIMP_TAC [MONTGOMERY_ADD_ASSOC]), hyp;
  forall x.
      x IN montgomery_curve (f,a,b)
      ==> montgomery_add (f,a,b) NONE x = x /\
          montgomery_add (f,a,b) x NONE = x [branch5] by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM; montgomery_add];
  forall x.
      x IN montgomery_curve (f,a,b)
      ==> montgomery_add (f,a,b) (montgomery_neg (f,a,b) x) x = NONE /\
          montgomery_add (f,a,b) x (montgomery_neg (f,a,b) x) = NONE [branch6]
  proof
    forall x.
        montgomery_curve (f,a,b) x
        ==> montgomery_add (f,a,b) (montgomery_neg (f,a,b) x) x = NONE /\
            montgomery_add (f,a,b) x (montgomery_neg (f,a,b) x) = NONE [sufficient3]
    proof
      let x be (A#A)option;
      assume montgomery_curve (f,a,b) x [hyp2];
      montgomery_add (f,a,b) (montgomery_neg (f,a,b) x) x = NONE /\
      montgomery_add (f,a,b) (montgomery_neg (f,a,b) x) x =
      montgomery_add (f,a,b) x (montgomery_neg (f,a,b) x) [sufficient4]
      proof
        thus montgomery_add (f,a,b) (montgomery_neg (f,a,b) x) x = NONE by ASM_SIMP_TAC [MONTGOMERY_ADD_LNEG], hyp, hyp2;
        thus montgomery_add (f,a,b) (montgomery_neg (f,a,b) x) x =
        montgomery_add (f,a,b) x (montgomery_neg (f,a,b) x)
        proof
          field f /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          montgomery_curve (f,a,b) (montgomery_neg (f,a,b) x) /\
          montgomery_curve (f,a,b) x [sufficient5] by ASM_SIMP_TAC [MONTGOMERY_CURVE_NEG; FIELD_IMP_INTEGRAL_DOMAIN], hyp, hyp2;
        qed by MATCH_MP_TAC MONTGOMERY_ADD_SYM, sufficient5;
      end;
    qed by MATCH_MP_TAC (MESON [] `x = a /\ x = y ==> x = a /\ y = a`), sufficient4;
  qed by REWRITE_TAC [IN], sufficient3;
  NONE IN montgomery_curve (f,a,b) /\
  (forall x.
       x IN montgomery_curve (f,a,b)
       ==> montgomery_neg (f,a,b) x IN montgomery_curve (f,a,b)) /\
  (forall x y.
       x IN montgomery_curve (f,a,b) /\ y IN montgomery_curve (f,a,b)
       ==> montgomery_add (f,a,b) x y IN montgomery_curve (f,a,b)) /\
  (forall x y z.
       x IN montgomery_curve (f,a,b) /\
       y IN montgomery_curve (f,a,b) /\
       z IN montgomery_curve (f,a,b)
       ==> montgomery_add (f,a,b) x (montgomery_add (f,a,b) y z) =
           montgomery_add (f,a,b) (montgomery_add (f,a,b) x y) z) /\
  (forall x.
       x IN montgomery_curve (f,a,b)
       ==> montgomery_add (f,a,b) NONE x = x /\
           montgomery_add (f,a,b) x NONE = x) /\
  (forall x.
       x IN montgomery_curve (f,a,b)
       ==> montgomery_add (f,a,b) (montgomery_neg (f,a,b) x) x = NONE /\
           montgomery_add (f,a,b) x (montgomery_neg (f,a,b) x) = NONE) [sufficient2] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3, branch4, branch5, branch6;
  group_operations (montgomery_group (f,a,b)) =
  montgomery_curve (f,a,b),
  NONE,
  montgomery_neg (f,a,b),
  montgomery_add (f,a,b) [sufficient] by REWRITE_TAC [montgomery_group; GSYM (CONJUNCT2 group_tybij)], sufficient2;
qed by REWRITE_TAC [group_carrier; group_id; group_inv; group_mul; GSYM PAIR_EQ], sufficient;
|miz}));;

let ABELIAN_MONTGOMERY_GROUP = Miz3_inline.prove
 (`!f a (b:A).
      field f /\ ~(ring_char f = 2) /\
      a IN ring_carrier f /\ b IN ring_carrier f /\
      montgomery_nonsingular(f,a,b)
      ==> abelian_group(montgomery_group(f,a,b))`,
  ("@binding:EC/montgomery.ml:347:4:ABELIAN_MONTGOMERY_GROUP:0", {miz|!(f:(A)ring) a b. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_nonsingular (f,a,b)
==> abelian_group (montgomery_group (f,a,b)))
proof
  let f be (A)ring;
  let a b be A;
  assume field f /\
  ~(ring_char f = 2) /\
  a IN ring_carrier f /\
  b IN ring_carrier f /\
  montgomery_nonsingular (f,a,b) [hyp];
  forall x y.
      x IN montgomery_curve (f,a,b) /\ y IN montgomery_curve (f,a,b)
      ==> montgomery_add (f,a,b) x y = montgomery_add (f,a,b) y x [sufficient] by (REWRITE_TAC [IN] THEN ASM_MESON_TAC [MONTGOMERY_ADD_SYM]), hyp;
qed by ASM_SIMP_TAC [abelian_group; MONTGOMERY_GROUP], hyp, sufficient;
|miz}));;

let GROUP_POW_MONTGOMERY_TORSION = Miz3_inline.prove
 (`!(f:A ring) a b P n.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_nonsingular (f,a,b)
        ==> group_pow (montgomery_group(f,a,b)) (SOME (ring_0 f,ring_0 f)) n =
            if EVEN n then NONE else SOME(ring_0 f,ring_0 f)`,
  ("@binding:EC/montgomery.ml:356:4:GROUP_POW_MONTGOMERY_TORSION:0", {miz|!(f:(A)ring) a b (P:?506452) n. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_nonsingular (f,a,b)
==> group_pow (montgomery_group (f,a,b)) (SOME (ring_0 f,ring_0 f)) n =
    (if EVEN n then NONE else SOME (ring_0 f,ring_0 f)))
proof
  forall (f :(A)ring) a b.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      montgomery_nonsingular ((f :(A)ring),a,b)
      ==> (forall n.
               group_pow (montgomery_group ((f :(A)ring),a,b))
               (SOME (ring_0 (f :(A)ring),ring_0 (f :(A)ring)))
               n =
               (if EVEN n
                then NONE
                else SOME (ring_0 (f :(A)ring),ring_0 (f :(A)ring)))) [sufficient]
  proof
    let f be (A)ring;
    let a b be A;
    assume field f /\
    ~(ring_char f = 2) /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    montgomery_nonsingular (f,a,b) [hyp];
    group_pow (montgomery_group (f,a,b)) (SOME (ring_0 f,ring_0 f)) 0 =
    (if EVEN 0 then NONE else SOME (ring_0 f,ring_0 f)) [base] by ASM_SIMP_TAC [group_pow; EVEN; MONTGOMERY_GROUP; COND_SWAP], hyp;
    now [step]
      let n be num;
      assume group_pow (montgomery_group (f,a,b)) (SOME (ring_0 f,ring_0 f)) n =
      (if EVEN n then NONE else SOME (ring_0 f,ring_0 f)) [hyp2];
      thus group_pow (montgomery_group (f,a,b)) (SOME (ring_0 f,ring_0 f)) (SUC n) =
      (if EVEN (SUC n) then NONE else SOME (ring_0 f,ring_0 f))
      proof
        montgomery_add (f,a,b) (SOME (ring_0 f,ring_0 f))
        (if EVEN n then NONE else SOME (ring_0 f,ring_0 f)) =
        (if EVEN n then SOME (ring_0 f,ring_0 f) else NONE) [sufficient2]
        proof
          cases;
          suppose EVEN n [case_hyp];
          qed by ASM_REWRITE_TAC [montgomery_add], hyp, hyp2, case_hyp;
          suppose ~EVEN n [case_hyp2];
          qed by ASM_REWRITE_TAC [montgomery_add], hyp, hyp2, case_hyp2;
        end;
      qed by ASM_SIMP_TAC [group_pow; EVEN; MONTGOMERY_GROUP; COND_SWAP], hyp, hyp2, sufficient2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

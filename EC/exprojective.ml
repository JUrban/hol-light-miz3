(* ========================================================================= *)
(* Extended projective coordinates for Edwards curves.                       *)
(* ========================================================================= *)

needs "EC/edwards.ml";;

(* ------------------------------------------------------------------------- *)
(* An affine (x,y) is represented by a triple (X,Y,Z,T) where                *)
(*                                                                           *)
(* x = X / Z, y = Y / Z and x * y = T / Z (so X * Y = T * Z)                 *)
(*                                                                           *)
(* We often use W in place of T to avoid inconvenience over "true" in HOL.   *)
(* There is also a pure projective analog without the T field.               *)
(* ------------------------------------------------------------------------- *)

let exprojective = define
 `exprojective (f:A ring) (x,y) (X,Y,Z,W) <=>
        x IN ring_carrier f /\ y IN ring_carrier f /\
        X IN ring_carrier f /\ Y IN ring_carrier f /\
        W IN ring_carrier f /\ Z IN ring_carrier f /\
        ~(Z = ring_0 f) /\
        ring_div f X Z = x /\
        ring_div f Y Z = y /\
        ring_div f W Z = ring_mul f x y`;;

let EXPROJECTIVE_ALT = Miz3_inline.prove
 (`!f x y X Y Z W:A.
        field f
        ==> (exprojective f (x,y) (X,Y,Z,W) <=>
             x IN ring_carrier f /\ y IN ring_carrier f /\
             X IN ring_carrier f /\ Y IN ring_carrier f /\
             W IN ring_carrier f /\ Z IN ring_carrier f /\
             ~(Z = ring_0 f) /\
             ring_mul f x Z = X /\
             ring_mul f y Z = Y /\
             ring_mul f W Z = ring_mul f X Y)`,
  ("@binding:EC/exprojective.ml:26:4:EXPROJECTIVE_ALT:0", {miz|!(f:(A)ring) x y X Y Z W. (field f
==> (exprojective f (x,y) (X,Y,Z,W) <=>
     x IN ring_carrier f /\
     y IN ring_carrier f /\
     X IN ring_carrier f /\
     Y IN ring_carrier f /\
     W IN ring_carrier f /\
     Z IN ring_carrier f /\
     ~(Z = ring_0 f) /\
     ring_mul f x Z = X /\
     ring_mul f y Z = Y /\
     ring_mul f W Z = ring_mul f X Y))
proof
  let f be (A)ring;
  let x y X Y Z W be A;
  assume field f [hyp];
  now [forward]
    assume x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    W IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_div f X Z = x /\
    ring_div f Y Z = y /\
    ring_div f W Z = ring_mul f x y [hyp2];
    thus x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    W IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_mul f x Z = X /\
    ring_mul f y Z = Y /\
    ring_mul f W Z = ring_mul f X Y by (ASM_REWRITE_TAC [] THEN FIELD_TAC), hyp, hyp2;
  end;
  now [backward]
    assume x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    W IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_mul f x Z = X /\
    ring_mul f y Z = Y /\
    ring_mul f W Z = ring_mul f X Y [hyp3];
    thus x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    W IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_div f X Z = x /\
    ring_div f Y Z = y /\
    ring_div f W Z = ring_mul f x y by (ASM_REWRITE_TAC [] THEN FIELD_TAC), hyp, hyp3;
  end;
  x IN ring_carrier f /\
  y IN ring_carrier f /\
  X IN ring_carrier f /\
  Y IN ring_carrier f /\
  W IN ring_carrier f /\
  Z IN ring_carrier f /\
  ~(Z = ring_0 f) /\
  ring_div f X Z = x /\
  ring_div f Y Z = y /\
  ring_div f W Z = ring_mul f x y <=>
  x IN ring_carrier f /\
  y IN ring_carrier f /\
  X IN ring_carrier f /\
  Y IN ring_carrier f /\
  W IN ring_carrier f /\
  Z IN ring_carrier f /\
  ~(Z = ring_0 f) /\
  ring_mul f x Z = X /\
  ring_mul f y Z = Y /\
  ring_mul f W Z = ring_mul f X Y [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [exprojective], sufficient;
|miz}));;

let projective = define
 `projective (f:A ring) (x,y) (X,Y,Z) <=>
        x IN ring_carrier f /\ y IN ring_carrier f /\
        X IN ring_carrier f /\ Y IN ring_carrier f /\ Z IN ring_carrier f /\
        ~(Z = ring_0 f) /\
        ring_div f X Z = x /\
        ring_div f Y Z = y`;;

let PROJECTIVE_ALT = Miz3_inline.prove
 (`!f x y X Y Z:A.
        field f
        ==> (projective f (x,y) (X,Y,Z) <=>
             x IN ring_carrier f /\ y IN ring_carrier f /\
             X IN ring_carrier f /\ Y IN ring_carrier f /\
             Z IN ring_carrier f /\
             ~(Z = ring_0 f) /\
             ring_mul f x Z = X /\
             ring_mul f y Z = Y)`,
  ("@binding:EC/exprojective.ml:48:4:PROJECTIVE_ALT:0", {miz|!(f:(A)ring) x y X Y Z. (field f
==> (projective f (x,y) (X,Y,Z) <=>
     x IN ring_carrier f /\
     y IN ring_carrier f /\
     X IN ring_carrier f /\
     Y IN ring_carrier f /\
     Z IN ring_carrier f /\
     ~(Z = ring_0 f) /\
     ring_mul f x Z = X /\
     ring_mul f y Z = Y))
proof
  let f be (A)ring;
  let x y X Y Z be A;
  assume field f [hyp];
  now [forward]
    assume x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_div f X Z = x /\
    ring_div f Y Z = y [hyp2];
    thus x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_mul f x Z = X /\
    ring_mul f y Z = Y by (ASM_REWRITE_TAC [] THEN FIELD_TAC), hyp, hyp2;
  end;
  now [backward]
    assume x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_mul f x Z = X /\
    ring_mul f y Z = Y [hyp3];
    thus x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_div f X Z = x /\
    ring_div f Y Z = y by (ASM_REWRITE_TAC [] THEN FIELD_TAC), hyp, hyp3;
  end;
  x IN ring_carrier f /\
  y IN ring_carrier f /\
  X IN ring_carrier f /\
  Y IN ring_carrier f /\
  Z IN ring_carrier f /\
  ~(Z = ring_0 f) /\
  ring_div f X Z = x /\
  ring_div f Y Z = y <=>
  x IN ring_carrier f /\
  y IN ring_carrier f /\
  X IN ring_carrier f /\
  Y IN ring_carrier f /\
  Z IN ring_carrier f /\
  ~(Z = ring_0 f) /\
  ring_mul f x Z = X /\
  ring_mul f y Z = Y [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [projective], sufficient;
|miz}));;

let PROJECTIVE_EXPROJECTIVE = Miz3_inline.prove
 (`!f x y X Y Z:A.
        field f
        ==> (projective f (x,y) (X,Y,Z) <=>
             exprojective f (x,y)
              (X,Y,Z,ring_div f (ring_mul f X Y) Z))`,
  ("@binding:EC/exprojective.ml:61:4:PROJECTIVE_EXPROJECTIVE:0", {miz|!(f:(A)ring) x y X Y Z. (field f
==> (projective f (x,y) (X,Y,Z) <=>
     exprojective f (x,y) (X,Y,Z,ring_div f (ring_mul f X Y) Z)))
proof
  let f be (A)ring;
  let x y X Y Z be A;
  assume field f [hyp];
  now [forward]
    assume x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_div f X Z = x /\
    ring_div f Y Z = y [hyp2];
    thus x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    ring_div f (ring_mul f X Y) Z IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_div f X Z = x /\
    ring_div f Y Z = y /\
    ring_div f (ring_div f (ring_mul f X Y) Z) Z = ring_mul f x y
    proof
      ring_div f (ring_mul f X Y) Z IN ring_carrier f /\
      ring_div f (ring_div f (ring_mul f X Y) Z) Z = ring_mul f x y [sufficient2]
      proof
        thus ring_div f (ring_mul f X Y) Z IN ring_carrier f by TRY RING_CARRIER_TAC, hyp, hyp2;
        thus ring_div f (ring_div f (ring_mul f X Y) Z) Z = ring_mul f x y by FIELD_TAC, hyp, hyp2;
      end;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient2;
  end;
  now [backward]
    assume x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    ring_div f (ring_mul f X Y) Z IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_div f X Z = x /\
    ring_div f Y Z = y /\
    ring_div f (ring_div f (ring_mul f X Y) Z) Z = ring_mul f x y [hyp3];
    thus x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_div f X Z = x /\
    ring_div f Y Z = y by ASM_REWRITE_TAC [], hyp, hyp3;
  end;
  x IN ring_carrier f /\
  y IN ring_carrier f /\
  X IN ring_carrier f /\
  Y IN ring_carrier f /\
  Z IN ring_carrier f /\
  ~(Z = ring_0 f) /\
  ring_div f X Z = x /\
  ring_div f Y Z = y <=>
  x IN ring_carrier f /\
  y IN ring_carrier f /\
  X IN ring_carrier f /\
  Y IN ring_carrier f /\
  ring_div f (ring_mul f X Y) Z IN ring_carrier f /\
  Z IN ring_carrier f /\
  ~(Z = ring_0 f) /\
  ring_div f X Z = x /\
  ring_div f Y Z = y /\
  ring_div f (ring_div f (ring_mul f X Y) Z) Z = ring_mul f x y [sufficient] by EQ_TAC, forward, backward;
qed by SIMP_TAC [projective; exprojective], hyp, sufficient;
|miz}));;

let EXPROJECTIVE_PROJECTIVE = Miz3_inline.prove
 (`!f x y X Y Z W:A.
        field f
        ==> (exprojective f (x,y) (X,Y,Z,W) <=>
             projective f (x,y) (X,Y,Z) /\
             ring_div f (ring_mul f X Y) Z = W)`,
  ("@binding:EC/exprojective.ml:71:4:EXPROJECTIVE_PROJECTIVE:0", {miz|!(f:(A)ring) x y X Y Z W. (field f
==> (exprojective f (x,y) (X,Y,Z,W) <=>
     projective f (x,y) (X,Y,Z) /\ ring_div f (ring_mul f X Y) Z = W))
proof
  let f be (A)ring;
  let x y X Y Z W be A;
  assume field f [hyp];
  now [forward]
    assume x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    W IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_div f X Z = x /\
    ring_div f Y Z = y /\
    ring_div f W Z = ring_mul f x y [hyp2];
    x IN ring_carrier f [part] by MESON_TAC, hyp2;
    y IN ring_carrier f [part2] by MESON_TAC, hyp2;
    X IN ring_carrier f [part3] by MESON_TAC, hyp2;
    Y IN ring_carrier f [part4] by MESON_TAC, hyp2;
    W IN ring_carrier f [part5] by MESON_TAC, hyp2;
    Z IN ring_carrier f [part6] by MESON_TAC, hyp2;
    ~(Z = ring_0 f) [part7] by MESON_TAC, hyp2;
    ring_div f X Z = x [part8] by MESON_TAC, hyp2;
    ring_div f Y Z = y [part9] by MESON_TAC, hyp2;
    ring_div f W Z = ring_mul f x y [part10] by MESON_TAC, hyp2;
    thus (x IN ring_carrier f /\
     y IN ring_carrier f /\
     X IN ring_carrier f /\
     Y IN ring_carrier f /\
     Z IN ring_carrier f /\
     ~(Z = ring_0 f) /\
     ring_div f X Z = x /\
     ring_div f Y Z = y) /\
    ring_div f (ring_mul f X Y) Z = W
    proof
      ring_div f (ring_mul f X Y) Z = W [sufficient2] by FIELD_TAC, hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10;
    qed by ASM_REWRITE_TAC [], hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient2;
  end;
  now [backward]
    assume (x IN ring_carrier f /\
     y IN ring_carrier f /\
     X IN ring_carrier f /\
     Y IN ring_carrier f /\
     Z IN ring_carrier f /\
     ~(Z = ring_0 f) /\
     ring_div f X Z = x /\
     ring_div f Y Z = y) /\
    ring_div f (ring_mul f X Y) Z = W [hyp3];
    x IN ring_carrier f [part11] by MESON_TAC, hyp3;
    y IN ring_carrier f [part12] by MESON_TAC, hyp3;
    X IN ring_carrier f [part13] by MESON_TAC, hyp3;
    Y IN ring_carrier f [part14] by MESON_TAC, hyp3;
    Z IN ring_carrier f [part15] by MESON_TAC, hyp3;
    ~(Z = ring_0 f) [part16] by MESON_TAC, hyp3;
    ring_div f X Z = x [part17] by MESON_TAC, hyp3;
    ring_div f Y Z = y [part18] by MESON_TAC, hyp3;
    ring_div f (ring_mul f X Y) Z = W [part19] by MESON_TAC, hyp3;
    thus x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    W IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_div f X Z = x /\
    ring_div f Y Z = y /\
    ring_div f W Z = ring_mul f x y
    proof
      W IN ring_carrier f /\ ring_div f W Z = ring_mul f x y [sufficient3]
      proof
        thus W IN ring_carrier f by TRY RING_CARRIER_TAC, hyp, part11, part12, part13, part14, part15, part16, part17, part18, part19;
        thus ring_div f W Z = ring_mul f x y by FIELD_TAC, hyp, part11, part12, part13, part14, part15, part16, part17, part18, part19;
      end;
    qed by ASM_REWRITE_TAC [], hyp, part11, part12, part13, part14, part15, part16, part17, part18, part19, sufficient3;
  end;
  x IN ring_carrier f /\
  y IN ring_carrier f /\
  X IN ring_carrier f /\
  Y IN ring_carrier f /\
  W IN ring_carrier f /\
  Z IN ring_carrier f /\
  ~(Z = ring_0 f) /\
  ring_div f X Z = x /\
  ring_div f Y Z = y /\
  ring_div f W Z = ring_mul f x y <=>
  (x IN ring_carrier f /\
   y IN ring_carrier f /\
   X IN ring_carrier f /\
   Y IN ring_carrier f /\
   Z IN ring_carrier f /\
   ~(Z = ring_0 f) /\
   ring_div f X Z = x /\
   ring_div f Y Z = y) /\
  ring_div f (ring_mul f X Y) Z = W [sufficient] by EQ_TAC, forward, backward;
qed by SIMP_TAC [projective; exprojective], hyp, sufficient;
|miz}));;

let EXPROJECTIVE_PROJECTIVE_ALT = Miz3_inline.prove
 (`!f x y X Y Z W:A.
        field f
        ==> (exprojective f (x,y) (X,Y,Z,W) <=>
             projective f (x,y) (X,Y,Z) /\
             W IN ring_carrier f /\
             ring_mul f X Y = ring_mul f W Z)`,
  ("@binding:EC/exprojective.ml:81:4:EXPROJECTIVE_PROJECTIVE_ALT:0", {miz|!(f:(A)ring) x y X Y Z W. (field f
==> (exprojective f (x,y) (X,Y,Z,W) <=>
     projective f (x,y) (X,Y,Z) /\
     W IN ring_carrier f /\
     ring_mul f X Y = ring_mul f W Z))
proof
  let f be (A)ring;
  let x y X Y Z W be A;
  assume field f [hyp];
  now [forward]
    assume x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    W IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_div f X Z = x /\
    ring_div f Y Z = y /\
    ring_div f W Z = ring_mul f x y [hyp2];
    thus (x IN ring_carrier f /\
     y IN ring_carrier f /\
     X IN ring_carrier f /\
     Y IN ring_carrier f /\
     Z IN ring_carrier f /\
     ~(Z = ring_0 f) /\
     ring_div f X Z = x /\
     ring_div f Y Z = y) /\
    W IN ring_carrier f /\
    ring_mul f X Y = ring_mul f W Z
    proof
      ring_mul f X Y = ring_mul f W Z [sufficient2] by FIELD_TAC, hyp, hyp2;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient2;
  end;
  now [backward]
    assume (x IN ring_carrier f /\
     y IN ring_carrier f /\
     X IN ring_carrier f /\
     Y IN ring_carrier f /\
     Z IN ring_carrier f /\
     ~(Z = ring_0 f) /\
     ring_div f X Z = x /\
     ring_div f Y Z = y) /\
    W IN ring_carrier f /\
    ring_mul f X Y = ring_mul f W Z [hyp3];
    thus x IN ring_carrier f /\
    y IN ring_carrier f /\
    X IN ring_carrier f /\
    Y IN ring_carrier f /\
    W IN ring_carrier f /\
    Z IN ring_carrier f /\
    ~(Z = ring_0 f) /\
    ring_div f X Z = x /\
    ring_div f Y Z = y /\
    ring_div f W Z = ring_mul f x y
    proof
      ring_div f W Z = ring_mul f x y [sufficient3] by FIELD_TAC, hyp, hyp3;
    qed by ASM_REWRITE_TAC [], hyp, hyp3, sufficient3;
  end;
  x IN ring_carrier f /\
  y IN ring_carrier f /\
  X IN ring_carrier f /\
  Y IN ring_carrier f /\
  W IN ring_carrier f /\
  Z IN ring_carrier f /\
  ~(Z = ring_0 f) /\
  ring_div f X Z = x /\
  ring_div f Y Z = y /\
  ring_div f W Z = ring_mul f x y <=>
  (x IN ring_carrier f /\
   y IN ring_carrier f /\
   X IN ring_carrier f /\
   Y IN ring_carrier f /\
   Z IN ring_carrier f /\
   ~(Z = ring_0 f) /\
   ring_div f X Z = x /\
   ring_div f Y Z = y) /\
  W IN ring_carrier f /\
  ring_mul f X Y = ring_mul f W Z [sufficient] by EQ_TAC, forward, backward;
qed by SIMP_TAC [projective; exprojective], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Characterizing when an (extended) projective point is on a curve          *)
(* ------------------------------------------------------------------------- *)

let edwards_excurve = define
 `edwards_excurve (f,a,d) (X,Y,Z,W) <=>
     X IN ring_carrier f /\
     Y IN ring_carrier f /\
     Z IN ring_carrier f /\
     W IN ring_carrier f /\
     ~(Z = ring_0 f) /\
     ring_add f (ring_mul f a (ring_pow f X 2)) (ring_pow f Y 2) =
     ring_add f (ring_pow f Z 2) (ring_mul f d (ring_pow f W 2))`;;

let EDWARDS_EXCURVE = Miz3_inline.prove
 (`!f (a:A) d p Q.
        field f /\ a IN ring_carrier f /\ d IN ring_carrier f /\
        exprojective f p Q
        ==> (edwards_curve (f,a,d) p <=> edwards_excurve (f,a,d) Q)`,
  ("@binding:EC/exprojective.ml:106:4:EDWARDS_EXCURVE:0", {miz|!(f:(A)ring) a d p Q. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
exprojective f p Q
==> (edwards_curve (f,a,d) p <=> edwards_excurve (f,a,d) Q))
proof
  forall (f :(A)ring) a d p1 p2 p1' p1'' p1''' p2'.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      p1' IN ring_carrier (f :(A)ring) /\
      p1'' IN ring_carrier (f :(A)ring) /\
      p2' IN ring_carrier (f :(A)ring) /\
      p1''' IN ring_carrier (f :(A)ring) /\
      ~(p1''' = ring_0 (f :(A)ring)) /\
      ring_div (f :(A)ring) p1' p1''' = p1 /\
      ring_div (f :(A)ring) p1'' p1''' = p2 /\
      ring_div (f :(A)ring) p2' p1''' = ring_mul (f :(A)ring) p1 p2
      ==> (p1 IN ring_carrier (f :(A)ring) /\
           p2 IN ring_carrier (f :(A)ring) /\
           ring_add (f :(A)ring)
           (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
           (ring_pow (f :(A)ring) p2 2) =
           ring_add (f :(A)ring) (ring_1 (f :(A)ring))
           (ring_mul (f :(A)ring) d
           (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1 2)
           (ring_pow (f :(A)ring) p2 2))) <=>
           p1' IN ring_carrier (f :(A)ring) /\
           p1'' IN ring_carrier (f :(A)ring) /\
           p1''' IN ring_carrier (f :(A)ring) /\
           p2' IN ring_carrier (f :(A)ring) /\
           ~(p1''' = ring_0 (f :(A)ring)) /\
           ring_add (f :(A)ring)
           (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1' 2))
           (ring_pow (f :(A)ring) p1'' 2) =
           ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1''' 2)
           (ring_mul (f :(A)ring) d (ring_pow (f :(A)ring) p2' 2))) [sufficient]
  proof
    let f be (A)ring;
    let a d p1 p2 p1' p1'' p1''' p2' be A;
    assume field f /\
    a IN ring_carrier f /\
    d IN ring_carrier f /\
    p1 IN ring_carrier f /\
    p2 IN ring_carrier f /\
    p1' IN ring_carrier f /\
    p1'' IN ring_carrier f /\
    p2' IN ring_carrier f /\
    p1''' IN ring_carrier f /\
    ~(p1''' = ring_0 f) /\
    ring_div f p1' p1''' = p1 /\
    ring_div f p1'' p1''' = p2 /\
    ring_div f p2' p1''' = ring_mul f p1 p2 [hyp];
    field f [part] by MESON_TAC, hyp;
    a IN ring_carrier f [part2] by MESON_TAC, hyp;
    d IN ring_carrier f [part3] by MESON_TAC, hyp;
    p1 IN ring_carrier f [part4] by MESON_TAC, hyp;
    p2 IN ring_carrier f [part5] by MESON_TAC, hyp;
    p1' IN ring_carrier f [part6] by MESON_TAC, hyp;
    p1'' IN ring_carrier f [part7] by MESON_TAC, hyp;
    p2' IN ring_carrier f [part8] by MESON_TAC, hyp;
    p1''' IN ring_carrier f [part9] by MESON_TAC, hyp;
    ~(p1''' = ring_0 f) [part10] by MESON_TAC, hyp;
    ring_div f p1' p1''' = p1 [part11] by MESON_TAC, hyp;
    ring_div f p1'' p1''' = p2 [part12] by MESON_TAC, hyp;
    ring_div f p2' p1''' = ring_mul f p1 p2 [part13] by MESON_TAC, hyp;
  qed by (ASM_REWRITE_TAC [] THEN FIELD_TAC), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13;
qed by REWRITE_TAC [FORALL_PAIR_THM; exprojective; edwards_curve; edwards_excurve], sufficient;
|miz}));;

let edwards_pcurve = define
 `edwards_pcurve (f,a,d) (X,Y,Z) <=>
     X IN ring_carrier f /\
     Y IN ring_carrier f /\
     Z IN ring_carrier f /\
     ~(Z = ring_0 f) /\
     ring_mul f (ring_pow f Z 2)
                (ring_add f (ring_mul f a (ring_pow f X 2)) (ring_pow f Y 2)) =
     ring_add f (ring_pow f Z 4)
     (ring_mul f d (ring_mul f (ring_pow f X 2) (ring_pow f Y 2)))`;;

let EDWARDS_PCURVE = Miz3_inline.prove
 (`!f (a:A) d p Q.
        field f /\ a IN ring_carrier f /\ d IN ring_carrier f /\
        projective f p Q
        ==> (edwards_curve (f,a,d) p <=> edwards_pcurve (f,a,d) Q)`,
  ("@binding:EC/exprojective.ml:126:4:EDWARDS_PCURVE:0", {miz|!(f:(A)ring) a d p Q. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
projective f p Q
==> (edwards_curve (f,a,d) p <=> edwards_pcurve (f,a,d) Q))
proof
  forall (f :(A)ring) a d p1 p2 p1' p1'' p2'.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      d IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      p1' IN ring_carrier (f :(A)ring) /\
      p1'' IN ring_carrier (f :(A)ring) /\
      p2' IN ring_carrier (f :(A)ring) /\
      ~(p2' = ring_0 (f :(A)ring)) /\
      ring_div (f :(A)ring) p1' p2' = p1 /\
      ring_div (f :(A)ring) p1'' p2' = p2
      ==> (p1 IN ring_carrier (f :(A)ring) /\
           p2 IN ring_carrier (f :(A)ring) /\
           ring_add (f :(A)ring)
           (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
           (ring_pow (f :(A)ring) p2 2) =
           ring_add (f :(A)ring) (ring_1 (f :(A)ring))
           (ring_mul (f :(A)ring) d
           (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1 2)
           (ring_pow (f :(A)ring) p2 2))) <=>
           p1' IN ring_carrier (f :(A)ring) /\
           p1'' IN ring_carrier (f :(A)ring) /\
           p2' IN ring_carrier (f :(A)ring) /\
           ~(p2' = ring_0 (f :(A)ring)) /\
           ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p2' 2)
           (ring_add (f :(A)ring)
            (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1' 2))
           (ring_pow (f :(A)ring) p1'' 2)) =
           ring_add (f :(A)ring) (ring_pow (f :(A)ring) p2' 4)
           (ring_mul (f :(A)ring) d
           (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1' 2)
           (ring_pow (f :(A)ring) p1'' 2)))) [sufficient]
  proof
    let f be (A)ring;
    let a d p1 p2 p1' p1'' p2' be A;
    assume field f /\
    a IN ring_carrier f /\
    d IN ring_carrier f /\
    p1 IN ring_carrier f /\
    p2 IN ring_carrier f /\
    p1' IN ring_carrier f /\
    p1'' IN ring_carrier f /\
    p2' IN ring_carrier f /\
    ~(p2' = ring_0 f) /\
    ring_div f p1' p2' = p1 /\
    ring_div f p1'' p2' = p2 [hyp];
    field f [part] by MESON_TAC, hyp;
    a IN ring_carrier f [part2] by MESON_TAC, hyp;
    d IN ring_carrier f [part3] by MESON_TAC, hyp;
    p1 IN ring_carrier f [part4] by MESON_TAC, hyp;
    p2 IN ring_carrier f [part5] by MESON_TAC, hyp;
    p1' IN ring_carrier f [part6] by MESON_TAC, hyp;
    p1'' IN ring_carrier f [part7] by MESON_TAC, hyp;
    p2' IN ring_carrier f [part8] by MESON_TAC, hyp;
    ~(p2' = ring_0 f) [part9] by MESON_TAC, hyp;
    ring_div f p1' p2' = p1 [part10] by MESON_TAC, hyp;
    ring_div f p1'' p2' = p2 [part11] by MESON_TAC, hyp;
  qed by (ASM_REWRITE_TAC [] THEN FIELD_TAC), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11;
qed by REWRITE_TAC [FORALL_PAIR_THM; projective; edwards_curve; edwards_pcurve], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Unified addition formula from Hisal-Wong-Carter-Dawson.                   *)
(*                                                                           *)
(* (X1,Y1,Z1,T1) + (X2,Y2,Z2,T2) =                                           *)
(*   ((X1 * Y2 + Y1 * X2) * (Z1 * Z2 - d * T1 * T2),                         *)
(*    (Y1 * Y2 - a * X1 * X2) * (Z1 * Z2 + d * T1 * T2),                     *)
(*    (Z1 * Z2 - d * T1 * T2) * (Z1 * Z2 + d * T1 * T2),                     *)
(*    (Y1 * Y2 - a * X1 * X2) * (X1 * Y2 + Y1 * X2))                         *)
(* ------------------------------------------------------------------------- *)

let edwards_exprojadd = define
 `edwards_exprojadd (f,a,d) (X1:A,Y1,Z1,T1) (X2,Y2,Z2,T2) =
  ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
   (ring_sub f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))),
   ring_mul f
   (ring_sub f (ring_mul f Y1 Y2) (ring_mul f a (ring_mul f X1 X2)))
   (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))),
   ring_mul f
   (ring_sub f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))
   (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))),
   ring_mul f
   (ring_sub f (ring_mul f Y1 Y2) (ring_mul f a (ring_mul f X1 X2)))
   (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))`;;

let EDWARDS_EXPROJADD = Miz3_inline.prove
 (`!(f:A ring) a d x1 y1 X1 Y1 Z1 T1 x2 y2 X2 Y2 Z2 T2.
        field f /\ a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular(f,a,d) /\
        edwards_curve(f,a,d) (x1,y1) /\ edwards_curve(f,a,d) (x2,y2) /\
        exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
        exprojective f (x2,y2) (X2,Y2,Z2,T2)
        ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x2,y2))
                           (edwards_exprojadd (f,a,d)
                             (X1,Y1,Z1,T1) (X2,Y2,Z2,T2))`,
  ("@binding:EC/exprojective.ml:159:4:EDWARDS_EXPROJADD:0", {miz|!f (a :A) d x1 y1 X1 Y1 Z1 T1 x2 y2 X2 Y2 Z2 T2.
    field f /\
    (a :A) IN ring_carrier f /\
    d IN ring_carrier f /\
    edwards_nonsingular (f,(a :A),d) /\
    edwards_curve (f,(a :A),d) (x1,y1) /\
    edwards_curve (f,(a :A),d) (x2,y2) /\
    exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
    exprojective f (x2,y2) (X2,Y2,Z2,T2)
    ==> exprojective f (edwards_add (f,(a :A),d) (x1,y1) (x2,y2))
        (edwards_exprojadd (f,(a :A),d) (X1,Y1,Z1,T1) (X2,Y2,Z2,T2)) [1]
proof
  !x1 y1 x2 y2 (a :A) d X1 Y1 Z1 T1 X2 Y2 Z2 T2 f.
      field f /\
      (a :A) IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_nonsingular (f,(a :A),d) /\
      edwards_curve (f,(a :A),d) (x1,y1) /\
      edwards_curve (f,(a :A),d) (x2,y2) /\
      exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
      exprojective f (x2,y2) (X2,Y2,Z2,T2)
      ==> exprojective f (edwards_add (f,(a :A),d) (x1,y1) (x2,y2))
          (edwards_exprojadd (f,(a :A),d) (X1,Y1,Z1,T1) (X2,Y2,Z2,T2)) [2]
  proof
    let x1 y1 x2 y2 a d X1 Y1 Z1 T1 X2 Y2 Z2 T2 be A;
    let f be (A)ring;
    field f /\
    a IN ring_carrier f /\
    d IN ring_carrier f /\
    edwards_nonsingular (f,a,d) /\
    edwards_curve (f,a,d) (x1,y1) /\
    edwards_curve (f,a,d) (x2,y2) /\
    exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
    exprojective f (x2,y2) (X2,Y2,Z2,T2)
    ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x2,y2))
    (edwards_exprojadd (f,a,d) (X1,Y1,Z1,T1) (X2,Y2,Z2,T2)) [3]
    proof
      assume field f /\
             a IN ring_carrier f /\
             d IN ring_carrier f /\
             edwards_nonsingular (f,a,d) /\
             edwards_curve (f,a,d) (x1,y1) /\
             edwards_curve (f,a,d) (x2,y2) /\
             exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
             exprojective f (x2,y2) (X2,Y2,Z2,T2) [4];
      ring_div f T2 Z2 = ring_mul f x2 y2
      ==> ring_div f Y2 Z2 = y2
      ==> ring_div f X2 Z2 = x2
      ==> ~(Z2 = ring_0 f)
      ==> Z2 IN ring_carrier f
      ==> T2 IN ring_carrier f
      ==> Y2 IN ring_carrier f
      ==> X2 IN ring_carrier f
      ==> ring_div f T1 Z1 = ring_mul f x1 y1
      ==> ring_div f Y1 Z1 = y1
      ==> ring_div f X1 Z1 = x1
      ==> ~(Z1 = ring_0 f)
      ==> Z1 IN ring_carrier f
      ==> T1 IN ring_carrier f
      ==> Y1 IN ring_carrier f
      ==> X1 IN ring_carrier f
      ==> ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
          ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2)))
      ==> y2 IN ring_carrier f
      ==> x2 IN ring_carrier f
      ==> ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
          ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2)))
      ==> y1 IN ring_carrier f
      ==> x1 IN ring_carrier f
      ==> edwards_nonsingular (f,a,d)
      ==> d IN ring_carrier f
      ==> a IN ring_carrier f
      ==> field f
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2)
          (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) IN
          ring_carrier f /\
          ring_mul f
          (ring_sub f (ring_mul f Y1 Y2)
          (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) IN
          ring_carrier f /\
          ring_mul f
          (ring_sub f (ring_mul f Y1 Y2)
          (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)) IN
          ring_carrier f /\
          ring_mul f
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) IN
          ring_carrier f /\
          ~(ring_mul f
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) =
            ring_0 f) /\
          ring_mul f
          (ring_div f
           (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) /\
          ring_mul f
          (ring_div f
           (ring_sub f (ring_mul f y1 y2)
           (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f
          (ring_sub f (ring_mul f Y1 Y2)
          (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) /\
          ring_mul f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) [5]
      proof
        assume ring_div f T2 Z2 = ring_mul f x2 y2 [6];
        assume ring_div f Y2 Z2 = y2 [7];
        assume ring_div f X2 Z2 = x2 [8];
        assume ~(Z2 = ring_0 f) [9];
        assume Z2 IN ring_carrier f [10];
        assume T2 IN ring_carrier f [11];
        assume Y2 IN ring_carrier f [12];
        assume X2 IN ring_carrier f [13];
        assume ring_div f T1 Z1 = ring_mul f x1 y1 [14];
        assume ring_div f Y1 Z1 = y1 [15];
        assume ring_div f X1 Z1 = x1 [16];
        assume ~(Z1 = ring_0 f) [17];
        assume Z1 IN ring_carrier f [18];
        assume T1 IN ring_carrier f [19];
        assume Y1 IN ring_carrier f [20];
        assume X1 IN ring_carrier f [21];
        assume ring_add f (ring_mul f a (ring_pow f x2 2))
               (ring_pow f y2 2) =
               ring_add f (ring_1 f)
               (ring_mul f d
               (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) [22];
        assume y2 IN ring_carrier f [23];
        assume x2 IN ring_carrier f [24];
        assume ring_add f (ring_mul f a (ring_pow f x1 2))
               (ring_pow f y1 2) =
               ring_add f (ring_1 f)
               (ring_mul f d
               (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2))) [25];
        assume y1 IN ring_carrier f [26];
        assume x1 IN ring_carrier f [27];
        assume edwards_nonsingular (f,a,d) [28];
        assume d IN ring_carrier f [29];
        assume a IN ring_carrier f [30];
        assume field f [31];
        ~(ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f)
        ==> ~(ring_add f (ring_1 f)
              (ring_mul f d
              (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
              ring_0 f)
        ==> ring_div f
            (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_div f
            (ring_sub f (ring_mul f y1 y2)
            (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_mul f
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) IN
            ring_carrier f /\
            ring_mul f
            (ring_sub f (ring_mul f Y1 Y2)
            (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) IN
            ring_carrier f /\
            ring_mul f
            (ring_sub f (ring_mul f Y1 Y2)
            (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)) IN
            ring_carrier f /\
            ring_mul f
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) IN
            ring_carrier f /\
            ~(ring_mul f
              (ring_sub f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))) =
              ring_0 f) /\
            ring_mul f
            (ring_div f
             (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_mul f
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) /\
            ring_mul f
            (ring_div f
             (ring_sub f (ring_mul f y1 y2)
             (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_mul f
            (ring_sub f (ring_mul f Y1 Y2)
            (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) /\
            ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)))
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_mul f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) [32]
        proof
          assume ~(ring_sub f (ring_1 f)
                   (ring_mul f d
                   (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
                   ring_0 f) [33];
          assume ~(ring_add f (ring_1 f)
                   (ring_mul f d
                   (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
                   ring_0 f) [34];
          ~(ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f (ring_div f X1 Z1)
            (ring_mul f (ring_div f Y1 Z1)
            (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2))))) =
            ring_0 f)
          ==> ~(ring_add f (ring_1 f)
                (ring_mul f d
                (ring_mul f (ring_div f X1 Z1)
                (ring_mul f (ring_div f Y1 Z1)
                (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2))))) =
                ring_0 f)
          ==> ring_div f T2 Z2 =
              ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2)
          ==> ~(Z2 = ring_0 f)
          ==> Z2 IN ring_carrier f
          ==> T2 IN ring_carrier f
          ==> Y2 IN ring_carrier f
          ==> X2 IN ring_carrier f
          ==> ring_div f T1 Z1 =
              ring_mul f (ring_div f X1 Z1) (ring_div f Y1 Z1)
          ==> ~(Z1 = ring_0 f)
          ==> Z1 IN ring_carrier f
          ==> T1 IN ring_carrier f
          ==> Y1 IN ring_carrier f
          ==> X1 IN ring_carrier f
          ==> ring_add f
              (ring_mul f a (ring_pow f (ring_div f X2 Z2) 2))
              (ring_pow f (ring_div f Y2 Z2) 2) =
              ring_add f (ring_1 f)
              (ring_mul f d
              (ring_mul f (ring_pow f (ring_div f X2 Z2) 2)
              (ring_pow f (ring_div f Y2 Z2) 2)))
          ==> ring_div f Y2 Z2 IN ring_carrier f
          ==> ring_div f X2 Z2 IN ring_carrier f
          ==> ring_add f
              (ring_mul f a (ring_pow f (ring_div f X1 Z1) 2))
              (ring_pow f (ring_div f Y1 Z1) 2) =
              ring_add f (ring_1 f)
              (ring_mul f d
              (ring_mul f (ring_pow f (ring_div f X1 Z1) 2)
              (ring_pow f (ring_div f Y1 Z1) 2)))
          ==> ring_div f Y1 Z1 IN ring_carrier f
          ==> ring_div f X1 Z1 IN ring_carrier f
          ==> ~(ring_mul f
                (ring_sub f (ring_mul f Z1 Z2)
                (ring_mul f d (ring_mul f T1 T2)))
                (ring_add f (ring_mul f Z1 Z2)
                (ring_mul f d (ring_mul f T1 T2))) =
                ring_0 f) /\
              ring_mul f
              (ring_add f
               (ring_mul f (ring_div f X1 Z1) (ring_div f Y2 Z2))
              (ring_mul f (ring_div f Y1 Z1) (ring_div f X2 Z2)))
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))) =
              ring_mul f
              (ring_mul f
               (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
              (ring_sub f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))
              (ring_add f (ring_1 f)
              (ring_mul f d
              (ring_mul f (ring_div f X1 Z1)
              (ring_mul f (ring_div f Y1 Z1)
              (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2)))))) /\
              ring_mul f
              (ring_sub f
               (ring_mul f (ring_div f Y1 Z1) (ring_div f Y2 Z2))
              (ring_mul f a
              (ring_mul f (ring_div f X1 Z1) (ring_div f X2 Z2))))
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))) =
              ring_mul f
              (ring_mul f
               (ring_sub f (ring_mul f Y1 Y2)
               (ring_mul f a (ring_mul f X1 X2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))
              (ring_sub f (ring_1 f)
              (ring_mul f d
              (ring_mul f (ring_div f X1 Z1)
              (ring_mul f (ring_div f Y1 Z1)
              (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2)))))) /\
              ring_mul f
              (ring_mul f
               (ring_sub f (ring_mul f Y1 Y2)
               (ring_mul f a (ring_mul f X1 X2)))
              (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)))
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))) =
              ring_mul f
              (ring_mul f
               (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
              (ring_sub f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))
              (ring_mul f
               (ring_sub f (ring_mul f Y1 Y2)
               (ring_mul f a (ring_mul f X1 X2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))) [35]
          proof
            assume ~(ring_sub f (ring_1 f)
                     (ring_mul f d
                     (ring_mul f (ring_div f X1 Z1)
                     (ring_mul f (ring_div f Y1 Z1)
                     (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2))))) =
                     ring_0 f) [36];
            assume ~(ring_add f (ring_1 f)
                     (ring_mul f d
                     (ring_mul f (ring_div f X1 Z1)
                     (ring_mul f (ring_div f Y1 Z1)
                     (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2))))) =
                     ring_0 f) [37];
            assume ring_div f T2 Z2 =
                   ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2) [38];
            assume ~(Z2 = ring_0 f) [39];
            assume Z2 IN ring_carrier f [40];
            assume T2 IN ring_carrier f [41];
            assume Y2 IN ring_carrier f [42];
            assume X2 IN ring_carrier f [43];
            assume ring_div f T1 Z1 =
                   ring_mul f (ring_div f X1 Z1) (ring_div f Y1 Z1) [44];
            assume ~(Z1 = ring_0 f) [45];
            assume Z1 IN ring_carrier f [46];
            assume T1 IN ring_carrier f [47];
            assume Y1 IN ring_carrier f [48];
            assume X1 IN ring_carrier f [49];
            assume ring_add f
                   (ring_mul f a (ring_pow f (ring_div f X2 Z2) 2))
                   (ring_pow f (ring_div f Y2 Z2) 2) =
                   ring_add f (ring_1 f)
                   (ring_mul f d
                   (ring_mul f (ring_pow f (ring_div f X2 Z2) 2)
                   (ring_pow f (ring_div f Y2 Z2) 2))) [50];
            assume ring_div f Y2 Z2 IN ring_carrier f [51];
            assume ring_div f X2 Z2 IN ring_carrier f [52];
            assume ring_add f
                   (ring_mul f a (ring_pow f (ring_div f X1 Z1) 2))
                   (ring_pow f (ring_div f Y1 Z1) 2) =
                   ring_add f (ring_1 f)
                   (ring_mul f d
                   (ring_mul f (ring_pow f (ring_div f X1 Z1) 2)
                   (ring_pow f (ring_div f Y1 Z1) 2))) [53];
            assume ring_div f Y1 Z1 IN ring_carrier f [54];
            assume ring_div f X1 Z1 IN ring_carrier f [55];
            ~(ring_mul f
              (ring_sub f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))) =
              ring_0 f) /\
            ring_mul f
            (ring_mul f
             (ring_mul f
              (ring_mul f
               (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))))
             Z1)
            Z2)
            Z2 =
            ring_mul f
            (ring_mul f
             (ring_mul f
              (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2))))
            (ring_add f
             (ring_mul f
              (ring_mul f (ring_mul f (ring_mul f (ring_1 f) Z1) Z1)
              Z2)
             Z2)
            (ring_mul f d
            (ring_mul f X1 (ring_mul f Y1 (ring_mul f X2 Y2))))))
            Z2 /\
            ring_mul f
            (ring_mul f
             (ring_mul f
              (ring_mul f
               (ring_sub f (ring_mul f Y1 Y2)
               (ring_mul f a (ring_mul f X1 X2)))
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))))
             Z1)
            Z2)
            Z2 =
            ring_mul f
            (ring_mul f
             (ring_mul f
              (ring_sub f (ring_mul f Y1 Y2)
              (ring_mul f a (ring_mul f X1 X2)))
             (ring_add f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2))))
            (ring_sub f
             (ring_mul f
              (ring_mul f (ring_mul f (ring_mul f (ring_1 f) Z1) Z1)
              Z2)
             Z2)
            (ring_mul f d
            (ring_mul f X1 (ring_mul f Y1 (ring_mul f X2 Y2))))))
            Z2 /\
            ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)))
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_mul f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) [56]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),31,30,29,28,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RING_PULL_DIV_TAC),31,30,29,28,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,36,56;
          ~(ring_mul f
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) =
            ring_0 f) /\
          ring_mul f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) /\
          ring_mul f
          (ring_sub f (ring_mul f y1 y2)
          (ring_mul f a (ring_mul f x1 x2)))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) /\
          ring_mul f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM) (check ((o) ((o) is_var rand) concl))))),31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,34,33,35;
          ~(ring_mul f
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) =
            ring_0 f) /\
          ring_mul f
          (ring_div f
           (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) /\
          ring_mul f
          (ring_div f
           (ring_sub f (ring_mul f y1 y2)
           (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f
          (ring_sub f (ring_mul f Y1 Y2)
          (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) /\
          ring_mul f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RING_PULL_DIV_TAC),31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,34,33,57;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [RING_CARRIER_TAC; ALL_TAC])),31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,34,33,58;
        ~(ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f) /\
        ~(ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f)
        ==> ring_div f
            (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_div f
            (ring_sub f (ring_mul f y1 y2)
            (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_mul f
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) IN
            ring_carrier f /\
            ring_mul f
            (ring_sub f (ring_mul f Y1 Y2)
            (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) IN
            ring_carrier f /\
            ring_mul f
            (ring_sub f (ring_mul f Y1 Y2)
            (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)) IN
            ring_carrier f /\
            ring_mul f
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) IN
            ring_carrier f /\
            ~(ring_mul f
              (ring_sub f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))) =
              ring_0 f) /\
            ring_mul f
            (ring_div f
             (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_mul f
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) /\
            ring_mul f
            (ring_div f
             (ring_sub f (ring_mul f y1 y2)
             (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_mul f
            (ring_sub f (ring_mul f Y1 Y2)
            (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) /\
            ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)))
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_mul f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) [59]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,32;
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
        ==> ring_div f
            (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_div f
            (ring_sub f (ring_mul f y1 y2)
            (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_mul f
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) IN
            ring_carrier f /\
            ring_mul f
            (ring_sub f (ring_mul f Y1 Y2)
            (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) IN
            ring_carrier f /\
            ring_mul f
            (ring_sub f (ring_mul f Y1 Y2)
            (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)) IN
            ring_carrier f /\
            ring_mul f
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) IN
            ring_carrier f /\
            ~(ring_mul f
              (ring_sub f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))) =
              ring_0 f) /\
            ring_mul f
            (ring_div f
             (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_mul f
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) /\
            ring_mul f
            (ring_div f
             (ring_sub f (ring_mul f y1 y2)
             (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_mul f
            (ring_sub f (ring_mul f Y1 Y2)
            (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) /\
            ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)))
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_mul f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) [60]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [edwards_curve]),31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,59;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A ring";
     parse_term "a:A";
     parse_term "d:A";
     parse_term "x1:A";
     parse_term "y1:A";
     parse_term "x2:A";
     parse_term "y2:A"] EDWARDS_NONSINGULAR_DENOMINATORS)),31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,60;
      field f /\
      a IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_nonsingular (f,a,d) /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
       ring_add f (ring_1 f)
       (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2)))) /\
      (x2 IN ring_carrier f /\
       y2 IN ring_carrier f /\
       ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
       ring_add f (ring_1 f)
       (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2)))) /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       X1 IN ring_carrier f /\
       Y1 IN ring_carrier f /\
       T1 IN ring_carrier f /\
       Z1 IN ring_carrier f /\
       ~(Z1 = ring_0 f) /\
       ring_div f X1 Z1 = x1 /\
       ring_div f Y1 Z1 = y1 /\
       ring_div f T1 Z1 = ring_mul f x1 y1) /\
      x2 IN ring_carrier f /\
      y2 IN ring_carrier f /\
      X2 IN ring_carrier f /\
      Y2 IN ring_carrier f /\
      T2 IN ring_carrier f /\
      Z2 IN ring_carrier f /\
      ~(Z2 = ring_0 f) /\
      ring_div f X2 Z2 = x2 /\
      ring_div f Y2 Z2 = y2 /\
      ring_div f T2 Z2 = ring_mul f x2 y2
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2)
          (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) IN
          ring_carrier f /\
          ring_mul f
          (ring_sub f (ring_mul f Y1 Y2)
          (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) IN
          ring_carrier f /\
          ring_mul f
          (ring_sub f (ring_mul f Y1 Y2)
          (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)) IN
          ring_carrier f /\
          ring_mul f
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) IN
          ring_carrier f /\
          ~(ring_mul f
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) =
            ring_0 f) /\
          ring_mul f
          (ring_div f
           (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) /\
          ring_mul f
          (ring_div f
           (ring_sub f (ring_mul f y1 y2)
           (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f
          (ring_sub f (ring_mul f Y1 Y2)
          (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) /\
          ring_mul f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) [61]
        by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
      field f /\
      a IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_nonsingular (f,a,d) /\
      edwards_curve (f,a,d) (x1,y1) /\
      edwards_curve (f,a,d) (x2,y2) /\
      exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
      exprojective f (x2,y2) (X2,Y2,Z2,T2)
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2)
          (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) IN
          ring_carrier f /\
          ring_mul f
          (ring_sub f (ring_mul f Y1 Y2)
          (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) IN
          ring_carrier f /\
          ring_mul f
          (ring_sub f (ring_mul f Y1 Y2)
          (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)) IN
          ring_carrier f /\
          ring_mul f
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) IN
          ring_carrier f /\
          ~(ring_mul f
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))) =
            ring_0 f) /\
          ring_mul f
          (ring_div f
           (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) /\
          ring_mul f
          (ring_div f
           (ring_sub f (ring_mul f y1 y2)
           (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f
          (ring_sub f (ring_mul f Y1 Y2)
          (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))) /\
          ring_mul f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)))
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) =
          ring_mul f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) [62]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [exprojective; edwards_curve]),61;
      ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
      (ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
      ring_carrier f /\
      ring_div f
      (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
      (ring_sub f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
      ring_carrier f /\
      ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
      (ring_sub f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))) IN
      ring_carrier f /\
      ring_mul f
      (ring_sub f (ring_mul f Y1 Y2) (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))) IN
      ring_carrier f /\
      ring_mul f
      (ring_sub f (ring_mul f Y1 Y2) (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)) IN
      ring_carrier f /\
      ring_mul f
      (ring_sub f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))) IN
      ring_carrier f /\
      ~(ring_mul f
        (ring_sub f (ring_mul f Z1 Z2)
        (ring_mul f d (ring_mul f T1 T2)))
        (ring_add f (ring_mul f Z1 Z2)
        (ring_mul f d (ring_mul f T1 T2))) =
        ring_0 f) /\
      ring_mul f
      (ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
      (ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
      (ring_mul f
       (ring_sub f (ring_mul f Z1 Z2)
       (ring_mul f d (ring_mul f T1 T2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) =
      ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
      (ring_sub f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))) /\
      ring_mul f
      (ring_div f
       (ring_sub f (ring_mul f y1 y2)
       (ring_mul f a (ring_mul f x1 x2)))
      (ring_sub f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
      (ring_mul f
       (ring_sub f (ring_mul f Z1 Z2)
       (ring_mul f d (ring_mul f T1 T2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) =
      ring_mul f
      (ring_sub f (ring_mul f Y1 Y2) (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))) /\
      ring_mul f
      (ring_mul f
       (ring_sub f (ring_mul f Y1 Y2)
       (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2)))
      (ring_mul f
       (ring_sub f (ring_mul f Z1 Z2)
       (ring_mul f d (ring_mul f T1 T2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) =
      ring_mul f
      (ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
      (ring_sub f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))))
      (ring_mul f
       (ring_sub f (ring_mul f Y1 Y2)
       (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) [63]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,62;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [EXPROJECTIVE_ALT; edwards_add; edwards_exprojadd]),4,63;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A variant with everything scaled by 4, which can be faster to compute.    *)
(* ------------------------------------------------------------------------- *)

let edwards_exprojadd4 = define
 `edwards_exprojadd4 (f,a,d) (X1:A,Y1,Z1,T1) (X2,Y2,Z2,T2) =
    let X3,Y3,Z3,T3 = edwards_exprojadd (f,a,d) (X1,Y1,Z1,T1) (X2,Y2,Z2,T2) in
    (ring_mul f (ring_of_num f 4) X3,
     ring_mul f (ring_of_num f 4) Y3,
     ring_mul f (ring_of_num f 4) Z3,
     ring_mul f (ring_of_num f 4) T3)`;;

let EDWARDS_EXPROJADD4 = Miz3_inline.prove
 (`!(f:A ring) a d x1 y1 X1 Y1 Z1 T1 x2 y2 X2 Y2 Z2 T2.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular(f,a,d) /\
        edwards_curve(f,a,d) (x1,y1) /\ edwards_curve(f,a,d) (x2,y2) /\
        exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
        exprojective f (x2,y2) (X2,Y2,Z2,T2)
        ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x2,y2))
                           (edwards_exprojadd4 (f,a,d)
                             (X1,Y1,Z1,T1) (X2,Y2,Z2,T2))`,
  ("@binding:EC/exprojective.ml:193:4:EDWARDS_EXPROJADD4:0", {miz|!f (a :A) d x1 y1 X1 Y1 Z1 T1 x2 y2 X2 Y2 Z2 T2.
    field f /\
    ~(ring_char f = 2) /\
    (a :A) IN ring_carrier f /\
    d IN ring_carrier f /\
    edwards_nonsingular (f,(a :A),d) /\
    edwards_curve (f,(a :A),d) (x1,y1) /\
    edwards_curve (f,(a :A),d) (x2,y2) /\
    exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
    exprojective f (x2,y2) (X2,Y2,Z2,T2)
    ==> exprojective f (edwards_add (f,(a :A),d) (x1,y1) (x2,y2))
        (edwards_exprojadd4 (f,(a :A),d) (X1,Y1,Z1,T1) (X2,Y2,Z2,T2)) [1]
proof
  !x1 y1 x2 y2 (a :A) d X1 Y1 Z1 T1 X2 Y2 Z2 T2 f.
      field f /\
      ~(ring_char f = 2) /\
      (a :A) IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_nonsingular (f,(a :A),d) /\
      edwards_curve (f,(a :A),d) (x1,y1) /\
      edwards_curve (f,(a :A),d) (x2,y2) /\
      exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
      exprojective f (x2,y2) (X2,Y2,Z2,T2)
      ==> exprojective f (edwards_add (f,(a :A),d) (x1,y1) (x2,y2))
          (edwards_exprojadd4 (f,(a :A),d) (X1,Y1,Z1,T1) (X2,Y2,Z2,T2)) [2]
  proof
    let x1 y1 x2 y2 a d X1 Y1 Z1 T1 X2 Y2 Z2 T2 be A;
    let f be (A)ring;
    field f /\
    ~num_divides (ring_char f) 2 /\
    a IN ring_carrier f /\
    d IN ring_carrier f /\
    edwards_nonsingular (f,a,d) /\
    edwards_curve (f,a,d) (x1,y1) /\
    edwards_curve (f,a,d) (x2,y2) /\
    exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
    exprojective f (x2,y2) (X2,Y2,Z2,T2)
    ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x2,y2))
    (edwards_exprojadd4 (f,a,d) (X1,Y1,Z1,T1) (X2,Y2,Z2,T2)) [3]
    proof
      assume field f /\
             ~num_divides (ring_char f) 2 /\
             a IN ring_carrier f /\
             d IN ring_carrier f /\
             edwards_nonsingular (f,a,d) /\
             edwards_curve (f,a,d) (x1,y1) /\
             edwards_curve (f,a,d) (x2,y2) /\
             exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
             exprojective f (x2,y2) (X2,Y2,Z2,T2) [4];
      ring_div f T2 Z2 = ring_mul f x2 y2
      ==> ring_div f Y2 Z2 = y2
      ==> ring_div f X2 Z2 = x2
      ==> ~(Z2 = ring_0 f)
      ==> Z2 IN ring_carrier f
      ==> T2 IN ring_carrier f
      ==> Y2 IN ring_carrier f
      ==> X2 IN ring_carrier f
      ==> ring_div f T1 Z1 = ring_mul f x1 y1
      ==> ring_div f Y1 Z1 = y1
      ==> ring_div f X1 Z1 = x1
      ==> ~(Z1 = ring_0 f)
      ==> Z1 IN ring_carrier f
      ==> T1 IN ring_carrier f
      ==> Y1 IN ring_carrier f
      ==> X1 IN ring_carrier f
      ==> ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
          ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2)))
      ==> y2 IN ring_carrier f
      ==> x2 IN ring_carrier f
      ==> ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
          ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2)))
      ==> y1 IN ring_carrier f
      ==> x1 IN ring_carrier f
      ==> edwards_nonsingular (f,a,d)
      ==> d IN ring_carrier f
      ==> a IN ring_carrier f
      ==> ~num_divides (ring_char f) 2
      ==> field f
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2)
          (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
          ring_carrier f /\
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ~(ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_0 f) /\
          ring_mul f
          (ring_div f
           (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_div f
           (ring_sub f (ring_mul f y1 y2)
           (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) [5]
      proof
        assume ring_div f T2 Z2 = ring_mul f x2 y2 [6];
        assume ring_div f Y2 Z2 = y2 [7];
        assume ring_div f X2 Z2 = x2 [8];
        assume ~(Z2 = ring_0 f) [9];
        assume Z2 IN ring_carrier f [10];
        assume T2 IN ring_carrier f [11];
        assume Y2 IN ring_carrier f [12];
        assume X2 IN ring_carrier f [13];
        assume ring_div f T1 Z1 = ring_mul f x1 y1 [14];
        assume ring_div f Y1 Z1 = y1 [15];
        assume ring_div f X1 Z1 = x1 [16];
        assume ~(Z1 = ring_0 f) [17];
        assume Z1 IN ring_carrier f [18];
        assume T1 IN ring_carrier f [19];
        assume Y1 IN ring_carrier f [20];
        assume X1 IN ring_carrier f [21];
        assume ring_add f (ring_mul f a (ring_pow f x2 2))
               (ring_pow f y2 2) =
               ring_add f (ring_1 f)
               (ring_mul f d
               (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) [22];
        assume y2 IN ring_carrier f [23];
        assume x2 IN ring_carrier f [24];
        assume ring_add f (ring_mul f a (ring_pow f x1 2))
               (ring_pow f y1 2) =
               ring_add f (ring_1 f)
               (ring_mul f d
               (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2))) [25];
        assume y1 IN ring_carrier f [26];
        assume x1 IN ring_carrier f [27];
        assume edwards_nonsingular (f,a,d) [28];
        assume d IN ring_carrier f [29];
        assume a IN ring_carrier f [30];
        assume ~num_divides (ring_char f) 2 [31];
        assume field f [32];
        ~(ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f)
        ==> ~(ring_add f (ring_1 f)
              (ring_mul f d
              (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
              ring_0 f)
        ==> ring_div f
            (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_div f
            (ring_sub f (ring_mul f y1 y2)
            (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
            ring_carrier f /\
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ~(ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))) =
              ring_0 f) /\
            ring_mul f
            (ring_div f
             (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) /\
            ring_mul f
            (ring_div f
             (ring_sub f (ring_mul f y1 y2)
             (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) /\
            ring_mul f
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) [33]
        proof
          assume ~(ring_sub f (ring_1 f)
                   (ring_mul f d
                   (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
                   ring_0 f) [34];
          assume ~(ring_add f (ring_1 f)
                   (ring_mul f d
                   (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
                   ring_0 f) [35];
          ~(ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f (ring_div f X1 Z1)
            (ring_mul f (ring_div f Y1 Z1)
            (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2))))) =
            ring_0 f)
          ==> ~(ring_add f (ring_1 f)
                (ring_mul f d
                (ring_mul f (ring_div f X1 Z1)
                (ring_mul f (ring_div f Y1 Z1)
                (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2))))) =
                ring_0 f)
          ==> ring_div f T2 Z2 =
              ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2)
          ==> ~(Z2 = ring_0 f)
          ==> Z2 IN ring_carrier f
          ==> T2 IN ring_carrier f
          ==> Y2 IN ring_carrier f
          ==> X2 IN ring_carrier f
          ==> ring_div f T1 Z1 =
              ring_mul f (ring_div f X1 Z1) (ring_div f Y1 Z1)
          ==> ~(Z1 = ring_0 f)
          ==> Z1 IN ring_carrier f
          ==> T1 IN ring_carrier f
          ==> Y1 IN ring_carrier f
          ==> X1 IN ring_carrier f
          ==> ring_add f
              (ring_mul f a (ring_pow f (ring_div f X2 Z2) 2))
              (ring_pow f (ring_div f Y2 Z2) 2) =
              ring_add f (ring_1 f)
              (ring_mul f d
              (ring_mul f (ring_pow f (ring_div f X2 Z2) 2)
              (ring_pow f (ring_div f Y2 Z2) 2)))
          ==> ring_div f Y2 Z2 IN ring_carrier f
          ==> ring_div f X2 Z2 IN ring_carrier f
          ==> ring_add f
              (ring_mul f a (ring_pow f (ring_div f X1 Z1) 2))
              (ring_pow f (ring_div f Y1 Z1) 2) =
              ring_add f (ring_1 f)
              (ring_mul f d
              (ring_mul f (ring_pow f (ring_div f X1 Z1) 2)
              (ring_pow f (ring_div f Y1 Z1) 2)))
          ==> ring_div f Y1 Z1 IN ring_carrier f
          ==> ring_div f X1 Z1 IN ring_carrier f
          ==> ~(ring_mul f (ring_of_num f 4)
                (ring_mul f
                 (ring_sub f (ring_mul f Z1 Z2)
                 (ring_mul f d (ring_mul f T1 T2)))
                (ring_add f (ring_mul f Z1 Z2)
                (ring_mul f d (ring_mul f T1 T2)))) =
                ring_0 f) /\
              ring_mul f
              (ring_add f
               (ring_mul f (ring_div f X1 Z1) (ring_div f Y2 Z2))
              (ring_mul f (ring_div f Y1 Z1) (ring_div f X2 Z2)))
              (ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))) =
              ring_mul f
              (ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
              (ring_sub f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))))
              (ring_add f (ring_1 f)
              (ring_mul f d
              (ring_mul f (ring_div f X1 Z1)
              (ring_mul f (ring_div f Y1 Z1)
              (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2)))))) /\
              ring_mul f
              (ring_sub f
               (ring_mul f (ring_div f Y1 Z1) (ring_div f Y2 Z2))
              (ring_mul f a
              (ring_mul f (ring_div f X1 Z1) (ring_div f X2 Z2))))
              (ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))) =
              ring_mul f
              (ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_sub f (ring_mul f Y1 Y2)
               (ring_mul f a (ring_mul f X1 X2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))))
              (ring_sub f (ring_1 f)
              (ring_mul f d
              (ring_mul f (ring_div f X1 Z1)
              (ring_mul f (ring_div f Y1 Z1)
              (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2)))))) /\
              ring_mul f
              (ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_sub f (ring_mul f Y1 Y2)
               (ring_mul f a (ring_mul f X1 X2)))
              (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
              (ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))) =
              ring_mul f
              (ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
              (ring_sub f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))))
              (ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_sub f (ring_mul f Y1 Y2)
               (ring_mul f a (ring_mul f X1 X2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))) [36]
          proof
            assume ~(ring_sub f (ring_1 f)
                     (ring_mul f d
                     (ring_mul f (ring_div f X1 Z1)
                     (ring_mul f (ring_div f Y1 Z1)
                     (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2))))) =
                     ring_0 f) [37];
            assume ~(ring_add f (ring_1 f)
                     (ring_mul f d
                     (ring_mul f (ring_div f X1 Z1)
                     (ring_mul f (ring_div f Y1 Z1)
                     (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2))))) =
                     ring_0 f) [38];
            assume ring_div f T2 Z2 =
                   ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2) [39];
            assume ~(Z2 = ring_0 f) [40];
            assume Z2 IN ring_carrier f [41];
            assume T2 IN ring_carrier f [42];
            assume Y2 IN ring_carrier f [43];
            assume X2 IN ring_carrier f [44];
            assume ring_div f T1 Z1 =
                   ring_mul f (ring_div f X1 Z1) (ring_div f Y1 Z1) [45];
            assume ~(Z1 = ring_0 f) [46];
            assume Z1 IN ring_carrier f [47];
            assume T1 IN ring_carrier f [48];
            assume Y1 IN ring_carrier f [49];
            assume X1 IN ring_carrier f [50];
            assume ring_add f
                   (ring_mul f a (ring_pow f (ring_div f X2 Z2) 2))
                   (ring_pow f (ring_div f Y2 Z2) 2) =
                   ring_add f (ring_1 f)
                   (ring_mul f d
                   (ring_mul f (ring_pow f (ring_div f X2 Z2) 2)
                   (ring_pow f (ring_div f Y2 Z2) 2))) [51];
            assume ring_div f Y2 Z2 IN ring_carrier f [52];
            assume ring_div f X2 Z2 IN ring_carrier f [53];
            assume ring_add f
                   (ring_mul f a (ring_pow f (ring_div f X1 Z1) 2))
                   (ring_pow f (ring_div f Y1 Z1) 2) =
                   ring_add f (ring_1 f)
                   (ring_mul f d
                   (ring_mul f (ring_pow f (ring_div f X1 Z1) 2)
                   (ring_pow f (ring_div f Y1 Z1) 2))) [54];
            assume ring_div f Y1 Z1 IN ring_carrier f [55];
            assume ring_div f X1 Z1 IN ring_carrier f [56];
            !z''''' z'''' z''' z'' z' z.
                z''''' IN ring_carrier f
                ==> z'''' IN ring_carrier f
                ==> z''' IN ring_carrier f
                ==> z'' IN ring_carrier f
                ==> z' IN ring_carrier f
                ==> z IN ring_carrier f
                ==> ~num_divides (ring_char f) 4 [57]
            proof
              let z''''' z'''' z''' z'' z' z be A;
              assume z''''' IN ring_carrier f [58];
              assume z'''' IN ring_carrier f [59];
              assume z''' IN ring_carrier f [60];
              assume z'' IN ring_carrier f [61];
              assume z' IN ring_carrier f [62];
              assume z IN ring_carrier f [63];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),32,31,30,29,28,56,55,53,52,50,49,48,47,44,43,42,41,63,62,61,60,59,58;
            !z'''''' z''''' z'''' z''' z'' z' z.
                z'''''' IN ring_carrier f
                ==> z''''' IN ring_carrier f
                ==> z'''' IN ring_carrier f
                ==> z''' IN ring_carrier f
                ==> z'' IN ring_carrier f
                ==> z' IN ring_carrier f
                ==> z IN ring_carrier f
                ==> ~num_divides (ring_char f) 4 [64]
            proof
              let z'''''' z''''' z'''' z''' z'' z' z be A;
              assume z'''''' IN ring_carrier f [65];
              assume z''''' IN ring_carrier f [66];
              assume z'''' IN ring_carrier f [67];
              assume z''' IN ring_carrier f [68];
              assume z'' IN ring_carrier f [69];
              assume z' IN ring_carrier f [70];
              assume z IN ring_carrier f [71];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),32,31,30,29,28,56,55,53,52,50,49,48,47,44,43,42,41,71,70,69,68,67,66,65;
            ~(ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))) =
              ring_0 f) /\
            ring_mul f
            (ring_mul f
             (ring_mul f
              (ring_mul f
               (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
              (ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))))
             Z1)
            Z2)
            Z2 =
            ring_mul f
            (ring_mul f
             (ring_mul f (ring_of_num f 4)
             (ring_mul f
              (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))))
            (ring_add f
             (ring_mul f
              (ring_mul f (ring_mul f (ring_mul f (ring_1 f) Z1) Z1)
              Z2)
             Z2)
            (ring_mul f d
            (ring_mul f X1 (ring_mul f Y1 (ring_mul f X2 Y2))))))
            Z2 /\
            ring_mul f
            (ring_mul f
             (ring_mul f
              (ring_mul f
               (ring_sub f (ring_mul f Y1 Y2)
               (ring_mul f a (ring_mul f X1 X2)))
              (ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))))
             Z1)
            Z2)
            Z2 =
            ring_mul f
            (ring_mul f
             (ring_mul f (ring_of_num f 4)
             (ring_mul f
              (ring_sub f (ring_mul f Y1 Y2)
              (ring_mul f a (ring_mul f X1 X2)))
             (ring_add f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))))
            (ring_sub f
             (ring_mul f
              (ring_mul f (ring_mul f (ring_mul f (ring_1 f) Z1) Z1)
              Z2)
             Z2)
            (ring_mul f d
            (ring_mul f X1 (ring_mul f Y1 (ring_mul f X2 Y2))))))
            Z2 /\
            ring_mul f
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) [72]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (FIELD_TAC),32,31,30,29,28,56,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,57,64,64;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RING_PULL_DIV_TAC),32,31,30,29,28,56,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,72;
          ~(ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_0 f) /\
          ring_mul f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) /\
          ring_mul f
          (ring_sub f (ring_mul f y1 y2)
          (ring_mul f a (ring_mul f x1 x2)))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) /\
          ring_mul f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) [73]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM) (check ((o) ((o) is_var rand) concl))))),32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,35,34,36;
          ~(ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_0 f) /\
          ring_mul f
          (ring_div f
           (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_div f
           (ring_sub f (ring_mul f y1 y2)
           (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) [74]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RING_PULL_DIV_TAC),32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,35,34,73;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [RING_CARRIER_TAC; ALL_TAC])),32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,35,34,74;
        ~(ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f) /\
        ~(ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f)
        ==> ring_div f
            (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_div f
            (ring_sub f (ring_mul f y1 y2)
            (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
            ring_carrier f /\
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ~(ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))) =
              ring_0 f) /\
            ring_mul f
            (ring_div f
             (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) /\
            ring_mul f
            (ring_div f
             (ring_sub f (ring_mul f y1 y2)
             (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) /\
            ring_mul f
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) [75]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,33;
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
        ==> ring_div f
            (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_div f
            (ring_sub f (ring_mul f y1 y2)
            (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
            ring_carrier f /\
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ~(ring_mul f (ring_of_num f 4)
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))) =
              ring_0 f) /\
            ring_mul f
            (ring_div f
             (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) /\
            ring_mul f
            (ring_div f
             (ring_sub f (ring_mul f y1 y2)
             (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) /\
            ring_mul f
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))))
            (ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) [76]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [edwards_curve]),32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,75;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A ring";
     parse_term "a:A";
     parse_term "d:A";
     parse_term "x1:A";
     parse_term "y1:A";
     parse_term "x2:A";
     parse_term "y2:A"] EDWARDS_NONSINGULAR_DENOMINATORS)),32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,76;
      field f /\
      ~num_divides (ring_char f) 2 /\
      a IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_nonsingular (f,a,d) /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
       ring_add f (ring_1 f)
       (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2)))) /\
      (x2 IN ring_carrier f /\
       y2 IN ring_carrier f /\
       ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
       ring_add f (ring_1 f)
       (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2)))) /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       X1 IN ring_carrier f /\
       Y1 IN ring_carrier f /\
       T1 IN ring_carrier f /\
       Z1 IN ring_carrier f /\
       ~(Z1 = ring_0 f) /\
       ring_div f X1 Z1 = x1 /\
       ring_div f Y1 Z1 = y1 /\
       ring_div f T1 Z1 = ring_mul f x1 y1) /\
      x2 IN ring_carrier f /\
      y2 IN ring_carrier f /\
      X2 IN ring_carrier f /\
      Y2 IN ring_carrier f /\
      T2 IN ring_carrier f /\
      Z2 IN ring_carrier f /\
      ~(Z2 = ring_0 f) /\
      ring_div f X2 Z2 = x2 /\
      ring_div f Y2 Z2 = y2 /\
      ring_div f T2 Z2 = ring_mul f x2 y2
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2)
          (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
          ring_carrier f /\
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ~(ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_0 f) /\
          ring_mul f
          (ring_div f
           (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_div f
           (ring_sub f (ring_mul f y1 y2)
           (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) [77]
        by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
      field f /\
      ~num_divides (ring_char f) 2 /\
      a IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_nonsingular (f,a,d) /\
      edwards_curve (f,a,d) (x1,y1) /\
      edwards_curve (f,a,d) (x2,y2) /\
      exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
      exprojective f (x2,y2) (X2,Y2,Z2,T2)
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2)
          (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
          ring_carrier f /\
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ~(ring_mul f (ring_of_num f 4)
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_0 f) /\
          ring_mul f
          (ring_div f
           (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_div f
           (ring_sub f (ring_mul f y1 y2)
           (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) [78]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [exprojective; edwards_curve]),77;
      ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
      (ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
      ring_carrier f /\
      ring_div f
      (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
      (ring_sub f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
      ring_carrier f /\
      ring_mul f (ring_of_num f 4)
      (ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
      (ring_sub f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) IN
      ring_carrier f /\
      ring_mul f (ring_of_num f 4)
      (ring_mul f
       (ring_sub f (ring_mul f Y1 Y2)
       (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) IN
      ring_carrier f /\
      ring_mul f (ring_of_num f 4)
      (ring_mul f
       (ring_sub f (ring_mul f Y1 Y2)
       (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
      ring_carrier f /\
      ring_mul f (ring_of_num f 4)
      (ring_mul f
       (ring_sub f (ring_mul f Z1 Z2)
       (ring_mul f d (ring_mul f T1 T2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) IN
      ring_carrier f /\
      ~(ring_mul f (ring_of_num f 4)
        (ring_mul f
         (ring_sub f (ring_mul f Z1 Z2)
         (ring_mul f d (ring_mul f T1 T2)))
        (ring_add f (ring_mul f Z1 Z2)
        (ring_mul f d (ring_mul f T1 T2)))) =
        ring_0 f) /\
      ring_mul f
      (ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
      (ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
      (ring_mul f (ring_of_num f 4)
      (ring_mul f
       (ring_sub f (ring_mul f Z1 Z2)
       (ring_mul f d (ring_mul f T1 T2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))))) =
      ring_mul f (ring_of_num f 4)
      (ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
      (ring_sub f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) /\
      ring_mul f
      (ring_div f
       (ring_sub f (ring_mul f y1 y2)
       (ring_mul f a (ring_mul f x1 x2)))
      (ring_sub f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
      (ring_mul f (ring_of_num f 4)
      (ring_mul f
       (ring_sub f (ring_mul f Z1 Z2)
       (ring_mul f d (ring_mul f T1 T2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))))) =
      ring_mul f (ring_of_num f 4)
      (ring_mul f
       (ring_sub f (ring_mul f Y1 Y2)
       (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) /\
      ring_mul f
      (ring_mul f (ring_of_num f 4)
      (ring_mul f
       (ring_sub f (ring_mul f Y1 Y2)
       (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
      (ring_mul f (ring_of_num f 4)
      (ring_mul f
       (ring_sub f (ring_mul f Z1 Z2)
       (ring_mul f d (ring_mul f T1 T2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))))) =
      ring_mul f
      (ring_mul f (ring_of_num f 4)
      (ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
      (ring_sub f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))))
      (ring_mul f (ring_of_num f 4)
      (ring_mul f
       (ring_sub f (ring_mul f Y1 Y2)
       (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))))) [79]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,78;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [EXPROJECTIVE_ALT;
  edwards_add;
  edwards_exprojadd4;
  edwards_exprojadd;
  LET_DEF;
  LET_END_DEF]),4,79;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FIELD_CHAR_NOT2]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Similarly, a variant with everything negated.                             *)
(* ------------------------------------------------------------------------- *)

let edwards_exprojaddn = define
 `edwards_exprojaddn (f,a,d) (X1:A,Y1,Z1,T1) (X2,Y2,Z2,T2) =
    let X3,Y3,Z3,T3 = edwards_exprojadd (f,a,d) (X1,Y1,Z1,T1) (X2,Y2,Z2,T2) in
    (ring_neg f X3,
     ring_neg f Y3,
     ring_neg f Z3,
     ring_neg f T3)`;;

let EDWARDS_EXPROJADDN = Miz3_inline.prove
 (`!(f:A ring) a d x1 y1 X1 Y1 Z1 T1 x2 y2 X2 Y2 Z2 T2.
        field f /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular(f,a,d) /\
        edwards_curve(f,a,d) (x1,y1) /\ edwards_curve(f,a,d) (x2,y2) /\
        exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
        exprojective f (x2,y2) (X2,Y2,Z2,T2)
        ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x2,y2))
                           (edwards_exprojaddn (f,a,d)
                             (X1,Y1,Z1,T1) (X2,Y2,Z2,T2))`,
  ("@binding:EC/exprojective.ml:229:4:EDWARDS_EXPROJADDN:0", {miz|!f (a :A) d x1 y1 X1 Y1 Z1 T1 x2 y2 X2 Y2 Z2 T2.
    field f /\
    (a :A) IN ring_carrier f /\
    d IN ring_carrier f /\
    edwards_nonsingular (f,(a :A),d) /\
    edwards_curve (f,(a :A),d) (x1,y1) /\
    edwards_curve (f,(a :A),d) (x2,y2) /\
    exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
    exprojective f (x2,y2) (X2,Y2,Z2,T2)
    ==> exprojective f (edwards_add (f,(a :A),d) (x1,y1) (x2,y2))
        (edwards_exprojaddn (f,(a :A),d) (X1,Y1,Z1,T1) (X2,Y2,Z2,T2)) [1]
proof
  !x1 y1 x2 y2 (a :A) d X1 Y1 Z1 T1 X2 Y2 Z2 T2 f.
      field f /\
      (a :A) IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_nonsingular (f,(a :A),d) /\
      edwards_curve (f,(a :A),d) (x1,y1) /\
      edwards_curve (f,(a :A),d) (x2,y2) /\
      exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
      exprojective f (x2,y2) (X2,Y2,Z2,T2)
      ==> exprojective f (edwards_add (f,(a :A),d) (x1,y1) (x2,y2))
          (edwards_exprojaddn (f,(a :A),d) (X1,Y1,Z1,T1) (X2,Y2,Z2,T2)) [2]
  proof
    let x1 y1 x2 y2 a d X1 Y1 Z1 T1 X2 Y2 Z2 T2 be A;
    let f be (A)ring;
    field f /\
    a IN ring_carrier f /\
    d IN ring_carrier f /\
    edwards_nonsingular (f,a,d) /\
    edwards_curve (f,a,d) (x1,y1) /\
    edwards_curve (f,a,d) (x2,y2) /\
    exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
    exprojective f (x2,y2) (X2,Y2,Z2,T2)
    ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x2,y2))
    (edwards_exprojaddn (f,a,d) (X1,Y1,Z1,T1) (X2,Y2,Z2,T2)) [3]
    proof
      assume field f /\
             a IN ring_carrier f /\
             d IN ring_carrier f /\
             edwards_nonsingular (f,a,d) /\
             edwards_curve (f,a,d) (x1,y1) /\
             edwards_curve (f,a,d) (x2,y2) /\
             exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
             exprojective f (x2,y2) (X2,Y2,Z2,T2) [4];
      ring_div f T2 Z2 = ring_mul f x2 y2
      ==> ring_div f Y2 Z2 = y2
      ==> ring_div f X2 Z2 = x2
      ==> ~(Z2 = ring_0 f)
      ==> Z2 IN ring_carrier f
      ==> T2 IN ring_carrier f
      ==> Y2 IN ring_carrier f
      ==> X2 IN ring_carrier f
      ==> ring_div f T1 Z1 = ring_mul f x1 y1
      ==> ring_div f Y1 Z1 = y1
      ==> ring_div f X1 Z1 = x1
      ==> ~(Z1 = ring_0 f)
      ==> Z1 IN ring_carrier f
      ==> T1 IN ring_carrier f
      ==> Y1 IN ring_carrier f
      ==> X1 IN ring_carrier f
      ==> ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
          ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2)))
      ==> y2 IN ring_carrier f
      ==> x2 IN ring_carrier f
      ==> ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
          ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2)))
      ==> y1 IN ring_carrier f
      ==> x1 IN ring_carrier f
      ==> edwards_nonsingular (f,a,d)
      ==> d IN ring_carrier f
      ==> a IN ring_carrier f
      ==> field f
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2)
          (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_neg f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
          ring_carrier f /\
          ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ~(ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_0 f) /\
          ring_mul f
          (ring_div f
           (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_neg f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_div f
           (ring_sub f (ring_mul f y1 y2)
           (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_neg f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) [5]
      proof
        assume ring_div f T2 Z2 = ring_mul f x2 y2 [6];
        assume ring_div f Y2 Z2 = y2 [7];
        assume ring_div f X2 Z2 = x2 [8];
        assume ~(Z2 = ring_0 f) [9];
        assume Z2 IN ring_carrier f [10];
        assume T2 IN ring_carrier f [11];
        assume Y2 IN ring_carrier f [12];
        assume X2 IN ring_carrier f [13];
        assume ring_div f T1 Z1 = ring_mul f x1 y1 [14];
        assume ring_div f Y1 Z1 = y1 [15];
        assume ring_div f X1 Z1 = x1 [16];
        assume ~(Z1 = ring_0 f) [17];
        assume Z1 IN ring_carrier f [18];
        assume T1 IN ring_carrier f [19];
        assume Y1 IN ring_carrier f [20];
        assume X1 IN ring_carrier f [21];
        assume ring_add f (ring_mul f a (ring_pow f x2 2))
               (ring_pow f y2 2) =
               ring_add f (ring_1 f)
               (ring_mul f d
               (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) [22];
        assume y2 IN ring_carrier f [23];
        assume x2 IN ring_carrier f [24];
        assume ring_add f (ring_mul f a (ring_pow f x1 2))
               (ring_pow f y1 2) =
               ring_add f (ring_1 f)
               (ring_mul f d
               (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2))) [25];
        assume y1 IN ring_carrier f [26];
        assume x1 IN ring_carrier f [27];
        assume edwards_nonsingular (f,a,d) [28];
        assume d IN ring_carrier f [29];
        assume a IN ring_carrier f [30];
        assume field f [31];
        ~(ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f)
        ==> ~(ring_add f (ring_1 f)
              (ring_mul f d
              (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
              ring_0 f)
        ==> ring_div f
            (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_div f
            (ring_sub f (ring_mul f y1 y2)
            (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_neg f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
            ring_carrier f /\
            ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ~(ring_neg f
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))) =
              ring_0 f) /\
            ring_mul f
            (ring_div f
             (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_neg f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) /\
            ring_mul f
            (ring_div f
             (ring_sub f (ring_mul f y1 y2)
             (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) /\
            ring_mul f
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f
            (ring_neg f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) [32]
        proof
          assume ~(ring_sub f (ring_1 f)
                   (ring_mul f d
                   (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
                   ring_0 f) [33];
          assume ~(ring_add f (ring_1 f)
                   (ring_mul f d
                   (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
                   ring_0 f) [34];
          ~(ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f (ring_div f X1 Z1)
            (ring_mul f (ring_div f Y1 Z1)
            (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2))))) =
            ring_0 f)
          ==> ~(ring_add f (ring_1 f)
                (ring_mul f d
                (ring_mul f (ring_div f X1 Z1)
                (ring_mul f (ring_div f Y1 Z1)
                (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2))))) =
                ring_0 f)
          ==> ring_div f T2 Z2 =
              ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2)
          ==> ~(Z2 = ring_0 f)
          ==> Z2 IN ring_carrier f
          ==> T2 IN ring_carrier f
          ==> Y2 IN ring_carrier f
          ==> X2 IN ring_carrier f
          ==> ring_div f T1 Z1 =
              ring_mul f (ring_div f X1 Z1) (ring_div f Y1 Z1)
          ==> ~(Z1 = ring_0 f)
          ==> Z1 IN ring_carrier f
          ==> T1 IN ring_carrier f
          ==> Y1 IN ring_carrier f
          ==> X1 IN ring_carrier f
          ==> ring_add f
              (ring_mul f a (ring_pow f (ring_div f X2 Z2) 2))
              (ring_pow f (ring_div f Y2 Z2) 2) =
              ring_add f (ring_1 f)
              (ring_mul f d
              (ring_mul f (ring_pow f (ring_div f X2 Z2) 2)
              (ring_pow f (ring_div f Y2 Z2) 2)))
          ==> ring_div f Y2 Z2 IN ring_carrier f
          ==> ring_div f X2 Z2 IN ring_carrier f
          ==> ring_add f
              (ring_mul f a (ring_pow f (ring_div f X1 Z1) 2))
              (ring_pow f (ring_div f Y1 Z1) 2) =
              ring_add f (ring_1 f)
              (ring_mul f d
              (ring_mul f (ring_pow f (ring_div f X1 Z1) 2)
              (ring_pow f (ring_div f Y1 Z1) 2)))
          ==> ring_div f Y1 Z1 IN ring_carrier f
          ==> ring_div f X1 Z1 IN ring_carrier f
          ==> ~(ring_neg f
                (ring_mul f
                 (ring_sub f (ring_mul f Z1 Z2)
                 (ring_mul f d (ring_mul f T1 T2)))
                (ring_add f (ring_mul f Z1 Z2)
                (ring_mul f d (ring_mul f T1 T2)))) =
                ring_0 f) /\
              ring_mul f
              (ring_add f
               (ring_mul f (ring_div f X1 Z1) (ring_div f Y2 Z2))
              (ring_mul f (ring_div f Y1 Z1) (ring_div f X2 Z2)))
              (ring_neg f
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))) =
              ring_mul f
              (ring_neg f
              (ring_mul f
               (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
              (ring_sub f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))))
              (ring_add f (ring_1 f)
              (ring_mul f d
              (ring_mul f (ring_div f X1 Z1)
              (ring_mul f (ring_div f Y1 Z1)
              (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2)))))) /\
              ring_mul f
              (ring_sub f
               (ring_mul f (ring_div f Y1 Z1) (ring_div f Y2 Z2))
              (ring_mul f a
              (ring_mul f (ring_div f X1 Z1) (ring_div f X2 Z2))))
              (ring_neg f
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))) =
              ring_mul f
              (ring_neg f
              (ring_mul f
               (ring_sub f (ring_mul f Y1 Y2)
               (ring_mul f a (ring_mul f X1 X2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))))
              (ring_sub f (ring_1 f)
              (ring_mul f d
              (ring_mul f (ring_div f X1 Z1)
              (ring_mul f (ring_div f Y1 Z1)
              (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2)))))) /\
              ring_mul f
              (ring_neg f
              (ring_mul f
               (ring_sub f (ring_mul f Y1 Y2)
               (ring_mul f a (ring_mul f X1 X2)))
              (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
              (ring_neg f
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))) =
              ring_mul f
              (ring_neg f
              (ring_mul f
               (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
              (ring_sub f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))))
              (ring_neg f
              (ring_mul f
               (ring_sub f (ring_mul f Y1 Y2)
               (ring_mul f a (ring_mul f X1 X2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))) [35]
          proof
            assume ~(ring_sub f (ring_1 f)
                     (ring_mul f d
                     (ring_mul f (ring_div f X1 Z1)
                     (ring_mul f (ring_div f Y1 Z1)
                     (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2))))) =
                     ring_0 f) [36];
            assume ~(ring_add f (ring_1 f)
                     (ring_mul f d
                     (ring_mul f (ring_div f X1 Z1)
                     (ring_mul f (ring_div f Y1 Z1)
                     (ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2))))) =
                     ring_0 f) [37];
            assume ring_div f T2 Z2 =
                   ring_mul f (ring_div f X2 Z2) (ring_div f Y2 Z2) [38];
            assume ~(Z2 = ring_0 f) [39];
            assume Z2 IN ring_carrier f [40];
            assume T2 IN ring_carrier f [41];
            assume Y2 IN ring_carrier f [42];
            assume X2 IN ring_carrier f [43];
            assume ring_div f T1 Z1 =
                   ring_mul f (ring_div f X1 Z1) (ring_div f Y1 Z1) [44];
            assume ~(Z1 = ring_0 f) [45];
            assume Z1 IN ring_carrier f [46];
            assume T1 IN ring_carrier f [47];
            assume Y1 IN ring_carrier f [48];
            assume X1 IN ring_carrier f [49];
            assume ring_add f
                   (ring_mul f a (ring_pow f (ring_div f X2 Z2) 2))
                   (ring_pow f (ring_div f Y2 Z2) 2) =
                   ring_add f (ring_1 f)
                   (ring_mul f d
                   (ring_mul f (ring_pow f (ring_div f X2 Z2) 2)
                   (ring_pow f (ring_div f Y2 Z2) 2))) [50];
            assume ring_div f Y2 Z2 IN ring_carrier f [51];
            assume ring_div f X2 Z2 IN ring_carrier f [52];
            assume ring_add f
                   (ring_mul f a (ring_pow f (ring_div f X1 Z1) 2))
                   (ring_pow f (ring_div f Y1 Z1) 2) =
                   ring_add f (ring_1 f)
                   (ring_mul f d
                   (ring_mul f (ring_pow f (ring_div f X1 Z1) 2)
                   (ring_pow f (ring_div f Y1 Z1) 2))) [53];
            assume ring_div f Y1 Z1 IN ring_carrier f [54];
            assume ring_div f X1 Z1 IN ring_carrier f [55];
            ~(ring_neg f
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))) =
              ring_0 f) /\
            ring_mul f
            (ring_mul f
             (ring_mul f
              (ring_mul f
               (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
              (ring_neg f
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))))
             Z1)
            Z2)
            Z2 =
            ring_mul f
            (ring_mul f
             (ring_neg f
             (ring_mul f
              (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))))
            (ring_add f
             (ring_mul f
              (ring_mul f (ring_mul f (ring_mul f (ring_1 f) Z1) Z1)
              Z2)
             Z2)
            (ring_mul f d
            (ring_mul f X1 (ring_mul f Y1 (ring_mul f X2 Y2))))))
            Z2 /\
            ring_mul f
            (ring_mul f
             (ring_mul f
              (ring_mul f
               (ring_sub f (ring_mul f Y1 Y2)
               (ring_mul f a (ring_mul f X1 X2)))
              (ring_neg f
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2))))))
             Z1)
            Z2)
            Z2 =
            ring_mul f
            (ring_mul f
             (ring_neg f
             (ring_mul f
              (ring_sub f (ring_mul f Y1 Y2)
              (ring_mul f a (ring_mul f X1 X2)))
             (ring_add f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))))
            (ring_sub f
             (ring_mul f
              (ring_mul f (ring_mul f (ring_mul f (ring_1 f) Z1) Z1)
              Z2)
             Z2)
            (ring_mul f d
            (ring_mul f X1 (ring_mul f Y1 (ring_mul f X2 Y2))))))
            Z2 /\
            ring_mul f
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f
            (ring_neg f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) [56]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),31,30,29,28,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RING_PULL_DIV_TAC),31,30,29,28,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,36,56;
          ~(ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_0 f) /\
          ring_mul f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_neg f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) /\
          ring_mul f
          (ring_sub f (ring_mul f y1 y2)
          (ring_mul f a (ring_mul f x1 x2)))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) /\
          ring_mul f
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_neg f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM) (check ((o) ((o) is_var rand) concl))))),31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,34,33,35;
          ~(ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_0 f) /\
          ring_mul f
          (ring_div f
           (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_neg f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_div f
           (ring_sub f (ring_mul f y1 y2)
           (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_neg f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RING_PULL_DIV_TAC),31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,34,33,57;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [RING_CARRIER_TAC; ALL_TAC])),31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,34,33,58;
        ~(ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f) /\
        ~(ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
          ring_0 f)
        ==> ring_div f
            (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_div f
            (ring_sub f (ring_mul f y1 y2)
            (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_neg f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
            ring_carrier f /\
            ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ~(ring_neg f
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))) =
              ring_0 f) /\
            ring_mul f
            (ring_div f
             (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_neg f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) /\
            ring_mul f
            (ring_div f
             (ring_sub f (ring_mul f y1 y2)
             (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) /\
            ring_mul f
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f
            (ring_neg f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) [59]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,32;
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
        ==> ring_div f
            (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_div f
            (ring_sub f (ring_mul f y1 y2)
            (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
            ring_carrier f /\
            ring_neg f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
            ring_carrier f /\
            ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) IN
            ring_carrier f /\
            ~(ring_neg f
              (ring_mul f
               (ring_sub f (ring_mul f Z1 Z2)
               (ring_mul f d (ring_mul f T1 T2)))
              (ring_add f (ring_mul f Z1 Z2)
              (ring_mul f d (ring_mul f T1 T2)))) =
              ring_0 f) /\
            ring_mul f
            (ring_div f
             (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
            (ring_add f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_neg f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) /\
            ring_mul f
            (ring_div f
             (ring_sub f (ring_mul f y1 y2)
             (ring_mul f a (ring_mul f x1 x2)))
            (ring_sub f (ring_1 f)
            (ring_mul f d
            (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) /\
            ring_mul f
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) =
            ring_mul f
            (ring_neg f
            (ring_mul f
             (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
            (ring_sub f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))))
            (ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Y1 Y2)
             (ring_mul f a (ring_mul f X1 X2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2))))) [60]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [edwards_curve]),31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,59;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A ring";
     parse_term "a:A";
     parse_term "d:A";
     parse_term "x1:A";
     parse_term "y1:A";
     parse_term "x2:A";
     parse_term "y2:A"] EDWARDS_NONSINGULAR_DENOMINATORS)),31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,60;
      field f /\
      a IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_nonsingular (f,a,d) /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_add f (ring_mul f a (ring_pow f x1 2)) (ring_pow f y1 2) =
       ring_add f (ring_1 f)
       (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2)))) /\
      (x2 IN ring_carrier f /\
       y2 IN ring_carrier f /\
       ring_add f (ring_mul f a (ring_pow f x2 2)) (ring_pow f y2 2) =
       ring_add f (ring_1 f)
       (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2)))) /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       X1 IN ring_carrier f /\
       Y1 IN ring_carrier f /\
       T1 IN ring_carrier f /\
       Z1 IN ring_carrier f /\
       ~(Z1 = ring_0 f) /\
       ring_div f X1 Z1 = x1 /\
       ring_div f Y1 Z1 = y1 /\
       ring_div f T1 Z1 = ring_mul f x1 y1) /\
      x2 IN ring_carrier f /\
      y2 IN ring_carrier f /\
      X2 IN ring_carrier f /\
      Y2 IN ring_carrier f /\
      T2 IN ring_carrier f /\
      Z2 IN ring_carrier f /\
      ~(Z2 = ring_0 f) /\
      ring_div f X2 Z2 = x2 /\
      ring_div f Y2 Z2 = y2 /\
      ring_div f T2 Z2 = ring_mul f x2 y2
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2)
          (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_neg f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
          ring_carrier f /\
          ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ~(ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_0 f) /\
          ring_mul f
          (ring_div f
           (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_neg f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_div f
           (ring_sub f (ring_mul f y1 y2)
           (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_neg f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) [61]
        by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
      field f /\
      a IN ring_carrier f /\
      d IN ring_carrier f /\
      edwards_nonsingular (f,a,d) /\
      edwards_curve (f,a,d) (x1,y1) /\
      edwards_curve (f,a,d) (x2,y2) /\
      exprojective f (x1,y1) (X1,Y1,Z1,T1) /\
      exprojective f (x2,y2) (X2,Y2,Z2,T2)
      ==> ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_div f
          (ring_sub f (ring_mul f y1 y2)
          (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
          ring_carrier f /\
          ring_neg f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
          ring_carrier f /\
          ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) IN
          ring_carrier f /\
          ~(ring_neg f
            (ring_mul f
             (ring_sub f (ring_mul f Z1 Z2)
             (ring_mul f d (ring_mul f T1 T2)))
            (ring_add f (ring_mul f Z1 Z2)
            (ring_mul f d (ring_mul f T1 T2)))) =
            ring_0 f) /\
          ring_mul f
          (ring_div f
           (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
          (ring_add f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_neg f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_div f
           (ring_sub f (ring_mul f y1 y2)
           (ring_mul f a (ring_mul f x1 x2)))
          (ring_sub f (ring_1 f)
          (ring_mul f d
          (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))) /\
          ring_mul f
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Z1 Z2)
           (ring_mul f d (ring_mul f T1 T2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) =
          ring_mul f
          (ring_neg f
          (ring_mul f
           (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
          (ring_sub f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2)))))
          (ring_neg f
          (ring_mul f
           (ring_sub f (ring_mul f Y1 Y2)
           (ring_mul f a (ring_mul f X1 X2)))
          (ring_add f (ring_mul f Z1 Z2)
          (ring_mul f d (ring_mul f T1 T2))))) [62]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [exprojective; edwards_curve]),61;
      ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
      (ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
      ring_carrier f /\
      ring_div f
      (ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2)))
      (ring_sub f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) IN
      ring_carrier f /\
      ring_neg f
      (ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
      (ring_sub f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) IN
      ring_carrier f /\
      ring_neg f
      (ring_mul f
       (ring_sub f (ring_mul f Y1 Y2)
       (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) IN
      ring_carrier f /\
      ring_neg f
      (ring_mul f
       (ring_sub f (ring_mul f Y1 Y2)
       (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))) IN
      ring_carrier f /\
      ring_neg f
      (ring_mul f
       (ring_sub f (ring_mul f Z1 Z2)
       (ring_mul f d (ring_mul f T1 T2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) IN
      ring_carrier f /\
      ~(ring_neg f
        (ring_mul f
         (ring_sub f (ring_mul f Z1 Z2)
         (ring_mul f d (ring_mul f T1 T2)))
        (ring_add f (ring_mul f Z1 Z2)
        (ring_mul f d (ring_mul f T1 T2)))) =
        ring_0 f) /\
      ring_mul f
      (ring_div f (ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2))
      (ring_add f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
      (ring_neg f
      (ring_mul f
       (ring_sub f (ring_mul f Z1 Z2)
       (ring_mul f d (ring_mul f T1 T2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))))) =
      ring_neg f
      (ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
      (ring_sub f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) /\
      ring_mul f
      (ring_div f
       (ring_sub f (ring_mul f y1 y2)
       (ring_mul f a (ring_mul f x1 x2)))
      (ring_sub f (ring_1 f)
      (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))))
      (ring_neg f
      (ring_mul f
       (ring_sub f (ring_mul f Z1 Z2)
       (ring_mul f d (ring_mul f T1 T2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))))) =
      ring_neg f
      (ring_mul f
       (ring_sub f (ring_mul f Y1 Y2)
       (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))) /\
      ring_mul f
      (ring_neg f
      (ring_mul f
       (ring_sub f (ring_mul f Y1 Y2)
       (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))))
      (ring_neg f
      (ring_mul f
       (ring_sub f (ring_mul f Z1 Z2)
       (ring_mul f d (ring_mul f T1 T2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))))) =
      ring_mul f
      (ring_neg f
      (ring_mul f (ring_add f (ring_mul f X1 Y2) (ring_mul f Y1 X2))
      (ring_sub f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2)))))
      (ring_neg f
      (ring_mul f
       (ring_sub f (ring_mul f Y1 Y2)
       (ring_mul f a (ring_mul f X1 X2)))
      (ring_add f (ring_mul f Z1 Z2) (ring_mul f d (ring_mul f T1 T2))))) [63]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,62;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [EXPROJECTIVE_ALT;
  edwards_add;
  edwards_exprojaddn;
  edwards_exprojadd;
  LET_DEF;
  LET_END_DEF]),4,63;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* d-free doubling formula from Hisal-Wong-Carter-Dawson.                    *)
(*                                                                           *)
(* 2 * (X1,Y1,Z1,T1) =                                                       *)
(*     (2 * X1 * Y1 * (2 * Z1^2 - Y1^2 - a * X1^2),                          *)
(*      (Y1^2 + a * X1^2) * (Y1^2 - a * X1^2),                               *)
(*      (Y1^2 + a * X1^2) * (2 * Z1^2 - Y1^2 - a * X1^2),                    *)
(*      2 * X1 * Y1 * (Y1^2 - a * X1^2))                                     *)
(*                                                                           *)
(* Since this doesn't use the T1 field, we have some mixed variants as well. *)
(* ------------------------------------------------------------------------- *)

let edwards_prexprojdouble = define
 `edwards_prexprojdouble (f,a:A,d:A) (X1,Y1,Z1) =
     (ring_mul f (ring_of_num f 2)
         (ring_mul f X1
         (ring_mul f Y1
         (ring_sub f
          (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f Z1 2))
          (ring_pow f Y1 2))
         (ring_mul f a (ring_pow f X1 2))))),
      ring_mul f
         (ring_add f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2)))
         (ring_sub f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2))),
      ring_mul f
         (ring_add f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2)))
         (ring_sub f
          (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f Z1 2))
          (ring_pow f Y1 2))
         (ring_mul f a (ring_pow f X1 2))),
      ring_mul f (ring_of_num f 2)
         (ring_mul f X1
         (ring_mul f Y1
         (ring_sub f (ring_pow f Y1 2)
                     (ring_mul f a (ring_pow f X1 2))))))`;;

let EDWARDS_PREXPROJDOUBLE_EXPROJADD = Miz3_inline.prove
 (`!f a d X1 Y1 Z1 T1.
     field f /\
     a IN ring_carrier f /\ d IN ring_carrier f /\
     edwards_excurve (f,a,d) (X1,Y1,Z1,T1)
     ==> edwards_prexprojdouble (f,a,d) (X1,Y1,Z1) =
         edwards_exprojadd (f,a,d) (X1,Y1,Z1,T1) (X1,Y1,Z1,T1)`,
   ("@binding:EC/exprojective.ml:289:4:EDWARDS_PREXPROJDOUBLE_EXPROJADD:0", {miz|!(f:(?527899)ring) a d X1 Y1 Z1 T1. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_excurve (f,a,d) (X1,Y1,Z1,T1)
==> edwards_prexprojdouble (f,a,d) (X1,Y1,Z1) =
    edwards_exprojadd (f,a,d) (X1,Y1,Z1,T1) (X1,Y1,Z1,T1))
proof
  now [branch]
    let a Y1 X1 Z1 d T1 be ?527899;
    let f be (?527899)ring;
    assume field f [hyp];
    assume a IN ring_carrier f [hyp2];
    assume d IN ring_carrier f [hyp3];
    assume X1 IN ring_carrier f [hyp4];
    assume Y1 IN ring_carrier f [hyp5];
    assume Z1 IN ring_carrier f [hyp6];
    assume T1 IN ring_carrier f [hyp7];
    assume ~(Z1 = ring_0 f) [hyp8];
    assume ring_add f (ring_mul f a (ring_pow f X1 2)) (ring_pow f Y1 2) =
    ring_add f (ring_pow f Z1 2) (ring_mul f d (ring_pow f T1 2)) [hyp9];
    thus ring_mul f (ring_of_num f 2)
    (ring_mul f X1
    (ring_mul f Y1
    (ring_sub f
     (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f Z1 2))
     (ring_pow f Y1 2))
    (ring_mul f a (ring_pow f X1 2))))) =
    ring_mul f (ring_add f (ring_mul f X1 Y1) (ring_mul f Y1 X1))
    (ring_sub f (ring_mul f Z1 Z1) (ring_mul f d (ring_mul f T1 T1))) by FIELD_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
  end;
  now [branch2]
    let Y1 a X1 Z1 d T1 be ?527899;
    let f be (?527899)ring;
    assume field f [hyp10];
    assume a IN ring_carrier f [hyp11];
    assume d IN ring_carrier f [hyp12];
    assume X1 IN ring_carrier f [hyp13];
    assume Y1 IN ring_carrier f [hyp14];
    assume Z1 IN ring_carrier f [hyp15];
    assume T1 IN ring_carrier f [hyp16];
    assume ~(Z1 = ring_0 f) [hyp17];
    assume ring_add f (ring_mul f a (ring_pow f X1 2)) (ring_pow f Y1 2) =
    ring_add f (ring_pow f Z1 2) (ring_mul f d (ring_pow f T1 2)) [hyp18];
    thus ring_mul f
    (ring_add f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2)))
    (ring_sub f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2))) =
    ring_mul f
    (ring_sub f (ring_mul f Y1 Y1) (ring_mul f a (ring_mul f X1 X1)))
    (ring_add f (ring_mul f Z1 Z1) (ring_mul f d (ring_mul f T1 T1))) by FIELD_TAC, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18;
  end;
  now [branch3]
    let Y1 a X1 Z1 d T1 be ?527899;
    let f be (?527899)ring;
    assume field f [hyp19];
    assume a IN ring_carrier f [hyp20];
    assume d IN ring_carrier f [hyp21];
    assume X1 IN ring_carrier f [hyp22];
    assume Y1 IN ring_carrier f [hyp23];
    assume Z1 IN ring_carrier f [hyp24];
    assume T1 IN ring_carrier f [hyp25];
    assume ~(Z1 = ring_0 f) [hyp26];
    assume ring_add f (ring_mul f a (ring_pow f X1 2)) (ring_pow f Y1 2) =
    ring_add f (ring_pow f Z1 2) (ring_mul f d (ring_pow f T1 2)) [hyp27];
    thus ring_mul f
    (ring_add f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2)))
    (ring_sub f
     (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f Z1 2))
     (ring_pow f Y1 2))
    (ring_mul f a (ring_pow f X1 2))) =
    ring_mul f
    (ring_sub f (ring_mul f Z1 Z1) (ring_mul f d (ring_mul f T1 T1)))
    (ring_add f (ring_mul f Z1 Z1) (ring_mul f d (ring_mul f T1 T1))) by FIELD_TAC, hyp19, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, hyp26, hyp27;
  end;
  now [branch4]
    let T1 Z1 d a Y1 X1 be ?527899;
    let f be (?527899)ring;
    assume field f [hyp28];
    assume a IN ring_carrier f [hyp29];
    assume d IN ring_carrier f [hyp30];
    assume X1 IN ring_carrier f [hyp31];
    assume Y1 IN ring_carrier f [hyp32];
    assume Z1 IN ring_carrier f [hyp33];
    assume T1 IN ring_carrier f [hyp34];
    assume ~(Z1 = ring_0 f) [hyp35];
    assume ring_add f (ring_mul f a (ring_pow f X1 2)) (ring_pow f Y1 2) =
    ring_add f (ring_pow f Z1 2) (ring_mul f d (ring_pow f T1 2)) [hyp36];
    thus ring_mul f (ring_of_num f 2)
    (ring_mul f X1
    (ring_mul f Y1
    (ring_sub f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2))))) =
    ring_mul f
    (ring_sub f (ring_mul f Y1 Y1) (ring_mul f a (ring_mul f X1 X1)))
    (ring_add f (ring_mul f X1 Y1) (ring_mul f Y1 X1)) by FIELD_TAC, hyp28, hyp29, hyp30, hyp31, hyp32, hyp33, hyp34, hyp35, hyp36;
  end;
  forall (f :(?527899)ring) a d X1 Y1 Z1 T1.
      field (f :(?527899)ring) /\
      a IN ring_carrier (f :(?527899)ring) /\
      d IN ring_carrier (f :(?527899)ring) /\
      X1 IN ring_carrier (f :(?527899)ring) /\
      Y1 IN ring_carrier (f :(?527899)ring) /\
      Z1 IN ring_carrier (f :(?527899)ring) /\
      T1 IN ring_carrier (f :(?527899)ring) /\
      ~(Z1 = ring_0 (f :(?527899)ring)) /\
      ring_add (f :(?527899)ring)
      (ring_mul (f :(?527899)ring) a (ring_pow (f :(?527899)ring) X1 2))
      (ring_pow (f :(?527899)ring) Y1 2) =
      ring_add (f :(?527899)ring) (ring_pow (f :(?527899)ring) Z1 2)
      (ring_mul (f :(?527899)ring) d (ring_pow (f :(?527899)ring) T1 2))
      ==> ring_mul (f :(?527899)ring) (ring_of_num (f :(?527899)ring) 2)
          (ring_mul (f :(?527899)ring) X1
          (ring_mul (f :(?527899)ring) Y1
          (ring_sub (f :(?527899)ring)
           (ring_sub (f :(?527899)ring)
            (ring_mul (f :(?527899)ring)
             (ring_of_num (f :(?527899)ring) 2)
            (ring_pow (f :(?527899)ring) Z1 2))
           (ring_pow (f :(?527899)ring) Y1 2))
          (ring_mul (f :(?527899)ring) a
          (ring_pow (f :(?527899)ring) X1 2))))) =
          ring_mul (f :(?527899)ring)
          (ring_add (f :(?527899)ring)
           (ring_mul (f :(?527899)ring) X1 Y1)
          (ring_mul (f :(?527899)ring) Y1 X1))
          (ring_sub (f :(?527899)ring)
           (ring_mul (f :(?527899)ring) Z1 Z1)
          (ring_mul (f :(?527899)ring) d
          (ring_mul (f :(?527899)ring) T1 T1))) /\
          ring_mul (f :(?527899)ring)
          (ring_add (f :(?527899)ring) (ring_pow (f :(?527899)ring) Y1 2)
          (ring_mul (f :(?527899)ring) a
          (ring_pow (f :(?527899)ring) X1 2)))
          (ring_sub (f :(?527899)ring) (ring_pow (f :(?527899)ring) Y1 2)
          (ring_mul (f :(?527899)ring) a
          (ring_pow (f :(?527899)ring) X1 2))) =
          ring_mul (f :(?527899)ring)
          (ring_sub (f :(?527899)ring)
           (ring_mul (f :(?527899)ring) Y1 Y1)
          (ring_mul (f :(?527899)ring) a
          (ring_mul (f :(?527899)ring) X1 X1)))
          (ring_add (f :(?527899)ring)
           (ring_mul (f :(?527899)ring) Z1 Z1)
          (ring_mul (f :(?527899)ring) d
          (ring_mul (f :(?527899)ring) T1 T1))) /\
          ring_mul (f :(?527899)ring)
          (ring_add (f :(?527899)ring) (ring_pow (f :(?527899)ring) Y1 2)
          (ring_mul (f :(?527899)ring) a
          (ring_pow (f :(?527899)ring) X1 2)))
          (ring_sub (f :(?527899)ring)
           (ring_sub (f :(?527899)ring)
            (ring_mul (f :(?527899)ring)
             (ring_of_num (f :(?527899)ring) 2)
            (ring_pow (f :(?527899)ring) Z1 2))
           (ring_pow (f :(?527899)ring) Y1 2))
          (ring_mul (f :(?527899)ring) a
          (ring_pow (f :(?527899)ring) X1 2))) =
          ring_mul (f :(?527899)ring)
          (ring_sub (f :(?527899)ring)
           (ring_mul (f :(?527899)ring) Z1 Z1)
          (ring_mul (f :(?527899)ring) d
          (ring_mul (f :(?527899)ring) T1 T1)))
          (ring_add (f :(?527899)ring)
           (ring_mul (f :(?527899)ring) Z1 Z1)
          (ring_mul (f :(?527899)ring) d
          (ring_mul (f :(?527899)ring) T1 T1))) /\
          ring_mul (f :(?527899)ring) (ring_of_num (f :(?527899)ring) 2)
          (ring_mul (f :(?527899)ring) X1
          (ring_mul (f :(?527899)ring) Y1
          (ring_sub (f :(?527899)ring) (ring_pow (f :(?527899)ring) Y1 2)
          (ring_mul (f :(?527899)ring) a
          (ring_pow (f :(?527899)ring) X1 2))))) =
          ring_mul (f :(?527899)ring)
          (ring_sub (f :(?527899)ring)
           (ring_mul (f :(?527899)ring) Y1 Y1)
          (ring_mul (f :(?527899)ring) a
          (ring_mul (f :(?527899)ring) X1 X1)))
          (ring_add (f :(?527899)ring)
           (ring_mul (f :(?527899)ring) X1 Y1)
          (ring_mul (f :(?527899)ring) Y1 X1)) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
qed by REWRITE_TAC
  [FORALL_PAIR_THM;
  exprojective;
  LET_DEF;
  LET_END_DEF;
  edwards_excurve;
  edwards_exprojadd;
  edwards_prexprojdouble;
  PAIR_EQ], sufficient;
|miz}));;

let EDWARDS_PREXPROJDOUBLE = Miz3_inline.prove
 (`!(f:A ring) a d x1 y1 X1 Y1 Z1.
        field f /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular(f,a,d) /\
        edwards_curve(f,a,d) (x1,y1) /\
        projective f (x1,y1) (X1,Y1,Z1)
        ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
                           (edwards_prexprojdouble (f,a,d) (X1,Y1,Z1))`,
  ("@binding:EC/exprojective.ml:300:4:EDWARDS_PREXPROJDOUBLE:0", {miz|!(f:(A)ring) a d x1 y1 X1 Y1 Z1. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d) /\
edwards_curve (f,a,d) (x1,y1) /\
projective f (x1,y1) (X1,Y1,Z1)
==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
    (edwards_prexprojdouble (f,a,d) (X1,Y1,Z1)))
proof
  let f be (A)ring;
  let a d x1 y1 X1 Y1 Z1 be A;
  now [sufficient]
    assume field f [hyp];
    assume a IN ring_carrier f [hyp2];
    assume d IN ring_carrier f [hyp3];
    assume edwards_nonsingular (f,a,d) [hyp4];
    assume edwards_curve (f,a,d) (x1,y1) [hyp5];
    thus projective f (x1,y1) (X1,Y1,Z1)
    ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
        (edwards_prexprojdouble (f,a,d) (X1,Y1,Z1))
    proof
      exprojective f (x1,y1) (X1,Y1,Z1,ring_div f (ring_mul f X1 Y1) Z1)
      ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
          (edwards_prexprojdouble (f,a,d) (X1,Y1,Z1)) [sufficient2]
      proof
        set T1 = ring_div f (ring_mul f X1 Y1) Z1 [definition];
        ring_div f (ring_mul f X1 Y1) Z1 = T1 [fold] by SYM, definition;
        (field f /\
         a IN ring_carrier f /\
         d IN ring_carrier f /\
         exprojective f (x1,y1) (X1,Y1,Z1,T1)
         ==> (edwards_curve (f,a,d) (x1,y1) <=>
              edwards_excurve (f,a,d) (X1,Y1,Z1,T1)))
        ==> (field f /\
             a IN ring_carrier f /\
             d IN ring_carrier f /\
             edwards_excurve (f,a,d) (X1,Y1,Z1,T1)
             ==> edwards_prexprojdouble (f,a,d) (X1,Y1,Z1) =
                 edwards_exprojadd (f,a,d) (X1,Y1,Z1,T1) (X1,Y1,Z1,T1))
        ==> exprojective f (x1,y1) (X1,Y1,Z1,T1)
        ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
            (edwards_prexprojdouble (f,a,d) (X1,Y1,Z1)) [sufficient4] by ASM_SIMP_TAC [EDWARDS_EXPROJADD], hyp, hyp2, hyp3, hyp4, hyp5, fold;
        (field f /\
         a IN ring_carrier f /\
         d IN ring_carrier f /\
         edwards_excurve (f,a,d) (X1,Y1,Z1,T1)
         ==> edwards_prexprojdouble (f,a,d) (X1,Y1,Z1) =
             edwards_exprojadd (f,a,d) (X1,Y1,Z1,T1) (X1,Y1,Z1,T1))
        ==> exprojective f (x1,y1) (X1,Y1,Z1,T1)
        ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
            (edwards_prexprojdouble (f,a,d) (X1,Y1,Z1)) [sufficient3] by MP_TAC
          (ISPECL
             [`f:A ring`;
             `a:A`;
             `d:A`;
             `(x1:A,y1:A)`;
             `(X1:A,Y1:A,Z1:A,T1:A)`] EDWARDS_EXCURVE), hyp, hyp2, hyp3, hyp4, hyp5, fold, sufficient4;
        exprojective f (x1,y1) (X1,Y1,Z1,T1)
        ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
            (edwards_prexprojdouble (f,a,d) (X1,Y1,Z1)) [result] by MP_TAC
          (ISPECL
             [`f:A ring`;
             `a:A`;
             `d:A`;
             `X1:A`;
             `Y1:A`;
             `Z1:A`;
             `T1:A`] EDWARDS_PREXPROJDOUBLE_EXPROJADD), hyp, hyp2, hyp3, hyp4, hyp5, fold, sufficient3;
      qed by SUBS, definition, result;
    qed by ASM_SIMP_TAC [PROJECTIVE_EXPROJECTIVE], hyp, hyp2, hyp3, hyp4, hyp5, sufficient2;
  end;
qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), sufficient;
|miz}));;

let edwards_exprojdouble = define
 `edwards_exprojdouble (f,a:A,d) (X1,Y1,Z1,T1:A) =
    edwards_prexprojdouble (f,a,d) (X1,Y1,Z1)`;;

let EDWARDS_EXPROJDOUBLE_EXPROJADD = Miz3_inline.prove
 (`!f a d X1 Y1 Z1 T1.
     field f /\
     a IN ring_carrier f /\ d IN ring_carrier f /\
     edwards_excurve (f,a,d) (X1,Y1,Z1,T1)
     ==> edwards_exprojdouble (f,a,d) (X1,Y1,Z1,T1) =
         edwards_exprojadd (f,a,d) (X1,Y1,Z1,T1) (X1,Y1,Z1,T1)`,
   ("@binding:EC/exprojective.ml:325:4:EDWARDS_EXPROJDOUBLE_EXPROJADD:0", {miz|!(f:(?528259)ring) a d X1 Y1 Z1 T1. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_excurve (f,a,d) (X1,Y1,Z1,T1)
==> edwards_exprojdouble (f,a,d) (X1,Y1,Z1,T1) =
    edwards_exprojadd (f,a,d) (X1,Y1,Z1,T1) (X1,Y1,Z1,T1))
proof
  now [branch]
    let a Y1 X1 Z1 d T1 be ?528259;
    let f be (?528259)ring;
    assume field f [hyp];
    assume a IN ring_carrier f [hyp2];
    assume d IN ring_carrier f [hyp3];
    assume X1 IN ring_carrier f [hyp4];
    assume Y1 IN ring_carrier f [hyp5];
    assume Z1 IN ring_carrier f [hyp6];
    assume T1 IN ring_carrier f [hyp7];
    assume ~(Z1 = ring_0 f) [hyp8];
    assume ring_add f (ring_mul f a (ring_pow f X1 2)) (ring_pow f Y1 2) =
    ring_add f (ring_pow f Z1 2) (ring_mul f d (ring_pow f T1 2)) [hyp9];
    thus ring_mul f (ring_of_num f 2)
    (ring_mul f X1
    (ring_mul f Y1
    (ring_sub f
     (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f Z1 2))
     (ring_pow f Y1 2))
    (ring_mul f a (ring_pow f X1 2))))) =
    ring_mul f (ring_add f (ring_mul f X1 Y1) (ring_mul f Y1 X1))
    (ring_sub f (ring_mul f Z1 Z1) (ring_mul f d (ring_mul f T1 T1))) by FIELD_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
  end;
  now [branch2]
    let Y1 a X1 Z1 d T1 be ?528259;
    let f be (?528259)ring;
    assume field f [hyp10];
    assume a IN ring_carrier f [hyp11];
    assume d IN ring_carrier f [hyp12];
    assume X1 IN ring_carrier f [hyp13];
    assume Y1 IN ring_carrier f [hyp14];
    assume Z1 IN ring_carrier f [hyp15];
    assume T1 IN ring_carrier f [hyp16];
    assume ~(Z1 = ring_0 f) [hyp17];
    assume ring_add f (ring_mul f a (ring_pow f X1 2)) (ring_pow f Y1 2) =
    ring_add f (ring_pow f Z1 2) (ring_mul f d (ring_pow f T1 2)) [hyp18];
    thus ring_mul f
    (ring_add f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2)))
    (ring_sub f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2))) =
    ring_mul f
    (ring_sub f (ring_mul f Y1 Y1) (ring_mul f a (ring_mul f X1 X1)))
    (ring_add f (ring_mul f Z1 Z1) (ring_mul f d (ring_mul f T1 T1))) by FIELD_TAC, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18;
  end;
  now [branch3]
    let Y1 a X1 Z1 d T1 be ?528259;
    let f be (?528259)ring;
    assume field f [hyp19];
    assume a IN ring_carrier f [hyp20];
    assume d IN ring_carrier f [hyp21];
    assume X1 IN ring_carrier f [hyp22];
    assume Y1 IN ring_carrier f [hyp23];
    assume Z1 IN ring_carrier f [hyp24];
    assume T1 IN ring_carrier f [hyp25];
    assume ~(Z1 = ring_0 f) [hyp26];
    assume ring_add f (ring_mul f a (ring_pow f X1 2)) (ring_pow f Y1 2) =
    ring_add f (ring_pow f Z1 2) (ring_mul f d (ring_pow f T1 2)) [hyp27];
    thus ring_mul f
    (ring_add f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2)))
    (ring_sub f
     (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f Z1 2))
     (ring_pow f Y1 2))
    (ring_mul f a (ring_pow f X1 2))) =
    ring_mul f
    (ring_sub f (ring_mul f Z1 Z1) (ring_mul f d (ring_mul f T1 T1)))
    (ring_add f (ring_mul f Z1 Z1) (ring_mul f d (ring_mul f T1 T1))) by FIELD_TAC, hyp19, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, hyp26, hyp27;
  end;
  now [branch4]
    let T1 Z1 d a Y1 X1 be ?528259;
    let f be (?528259)ring;
    assume field f [hyp28];
    assume a IN ring_carrier f [hyp29];
    assume d IN ring_carrier f [hyp30];
    assume X1 IN ring_carrier f [hyp31];
    assume Y1 IN ring_carrier f [hyp32];
    assume Z1 IN ring_carrier f [hyp33];
    assume T1 IN ring_carrier f [hyp34];
    assume ~(Z1 = ring_0 f) [hyp35];
    assume ring_add f (ring_mul f a (ring_pow f X1 2)) (ring_pow f Y1 2) =
    ring_add f (ring_pow f Z1 2) (ring_mul f d (ring_pow f T1 2)) [hyp36];
    thus ring_mul f (ring_of_num f 2)
    (ring_mul f X1
    (ring_mul f Y1
    (ring_sub f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2))))) =
    ring_mul f
    (ring_sub f (ring_mul f Y1 Y1) (ring_mul f a (ring_mul f X1 X1)))
    (ring_add f (ring_mul f X1 Y1) (ring_mul f Y1 X1)) by FIELD_TAC, hyp28, hyp29, hyp30, hyp31, hyp32, hyp33, hyp34, hyp35, hyp36;
  end;
  forall (f :(?528259)ring) a d X1 Y1 Z1 T1.
      field (f :(?528259)ring) /\
      a IN ring_carrier (f :(?528259)ring) /\
      d IN ring_carrier (f :(?528259)ring) /\
      X1 IN ring_carrier (f :(?528259)ring) /\
      Y1 IN ring_carrier (f :(?528259)ring) /\
      Z1 IN ring_carrier (f :(?528259)ring) /\
      T1 IN ring_carrier (f :(?528259)ring) /\
      ~(Z1 = ring_0 (f :(?528259)ring)) /\
      ring_add (f :(?528259)ring)
      (ring_mul (f :(?528259)ring) a (ring_pow (f :(?528259)ring) X1 2))
      (ring_pow (f :(?528259)ring) Y1 2) =
      ring_add (f :(?528259)ring) (ring_pow (f :(?528259)ring) Z1 2)
      (ring_mul (f :(?528259)ring) d (ring_pow (f :(?528259)ring) T1 2))
      ==> ring_mul (f :(?528259)ring) (ring_of_num (f :(?528259)ring) 2)
          (ring_mul (f :(?528259)ring) X1
          (ring_mul (f :(?528259)ring) Y1
          (ring_sub (f :(?528259)ring)
           (ring_sub (f :(?528259)ring)
            (ring_mul (f :(?528259)ring)
             (ring_of_num (f :(?528259)ring) 2)
            (ring_pow (f :(?528259)ring) Z1 2))
           (ring_pow (f :(?528259)ring) Y1 2))
          (ring_mul (f :(?528259)ring) a
          (ring_pow (f :(?528259)ring) X1 2))))) =
          ring_mul (f :(?528259)ring)
          (ring_add (f :(?528259)ring)
           (ring_mul (f :(?528259)ring) X1 Y1)
          (ring_mul (f :(?528259)ring) Y1 X1))
          (ring_sub (f :(?528259)ring)
           (ring_mul (f :(?528259)ring) Z1 Z1)
          (ring_mul (f :(?528259)ring) d
          (ring_mul (f :(?528259)ring) T1 T1))) /\
          ring_mul (f :(?528259)ring)
          (ring_add (f :(?528259)ring) (ring_pow (f :(?528259)ring) Y1 2)
          (ring_mul (f :(?528259)ring) a
          (ring_pow (f :(?528259)ring) X1 2)))
          (ring_sub (f :(?528259)ring) (ring_pow (f :(?528259)ring) Y1 2)
          (ring_mul (f :(?528259)ring) a
          (ring_pow (f :(?528259)ring) X1 2))) =
          ring_mul (f :(?528259)ring)
          (ring_sub (f :(?528259)ring)
           (ring_mul (f :(?528259)ring) Y1 Y1)
          (ring_mul (f :(?528259)ring) a
          (ring_mul (f :(?528259)ring) X1 X1)))
          (ring_add (f :(?528259)ring)
           (ring_mul (f :(?528259)ring) Z1 Z1)
          (ring_mul (f :(?528259)ring) d
          (ring_mul (f :(?528259)ring) T1 T1))) /\
          ring_mul (f :(?528259)ring)
          (ring_add (f :(?528259)ring) (ring_pow (f :(?528259)ring) Y1 2)
          (ring_mul (f :(?528259)ring) a
          (ring_pow (f :(?528259)ring) X1 2)))
          (ring_sub (f :(?528259)ring)
           (ring_sub (f :(?528259)ring)
            (ring_mul (f :(?528259)ring)
             (ring_of_num (f :(?528259)ring) 2)
            (ring_pow (f :(?528259)ring) Z1 2))
           (ring_pow (f :(?528259)ring) Y1 2))
          (ring_mul (f :(?528259)ring) a
          (ring_pow (f :(?528259)ring) X1 2))) =
          ring_mul (f :(?528259)ring)
          (ring_sub (f :(?528259)ring)
           (ring_mul (f :(?528259)ring) Z1 Z1)
          (ring_mul (f :(?528259)ring) d
          (ring_mul (f :(?528259)ring) T1 T1)))
          (ring_add (f :(?528259)ring)
           (ring_mul (f :(?528259)ring) Z1 Z1)
          (ring_mul (f :(?528259)ring) d
          (ring_mul (f :(?528259)ring) T1 T1))) /\
          ring_mul (f :(?528259)ring) (ring_of_num (f :(?528259)ring) 2)
          (ring_mul (f :(?528259)ring) X1
          (ring_mul (f :(?528259)ring) Y1
          (ring_sub (f :(?528259)ring) (ring_pow (f :(?528259)ring) Y1 2)
          (ring_mul (f :(?528259)ring) a
          (ring_pow (f :(?528259)ring) X1 2))))) =
          ring_mul (f :(?528259)ring)
          (ring_sub (f :(?528259)ring)
           (ring_mul (f :(?528259)ring) Y1 Y1)
          (ring_mul (f :(?528259)ring) a
          (ring_mul (f :(?528259)ring) X1 X1)))
          (ring_add (f :(?528259)ring)
           (ring_mul (f :(?528259)ring) X1 Y1)
          (ring_mul (f :(?528259)ring) Y1 X1)) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
qed by REWRITE_TAC
  [FORALL_PAIR_THM;
  exprojective;
  LET_DEF;
  LET_END_DEF;
  edwards_excurve;
  edwards_exprojadd;
  edwards_exprojdouble;
  edwards_prexprojdouble;
  PAIR_EQ], sufficient;
|miz}));;

let EDWARDS_EXPROJDOUBLE = Miz3_inline.prove
 (`!(f:A ring) a d x1 y1 X1 Y1 Z1 T1.
        field f /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular(f,a,d) /\
        edwards_curve(f,a,d) (x1,y1) /\
        exprojective f (x1,y1) (X1,Y1,Z1,T1)
        ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
                           (edwards_exprojdouble (f,a,d) (X1,Y1,Z1,T1))`,
  ("@binding:EC/exprojective.ml:337:4:EDWARDS_EXPROJDOUBLE:0", {miz|!(f:(A)ring) a d x1 y1 X1 Y1 Z1 T1. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d) /\
edwards_curve (f,a,d) (x1,y1) /\
exprojective f (x1,y1) (X1,Y1,Z1,T1)
==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
    (edwards_exprojdouble (f,a,d) (X1,Y1,Z1,T1))) by SIMP_TAC
  [IMP_CONJ;
  EXPROJECTIVE_PROJECTIVE;
  edwards_exprojdouble;
  EDWARDS_PREXPROJDOUBLE];
|miz}));;

let edwards_projdouble = define
 `edwards_projdouble (f,a:A,d) (X1,Y1,Z1) =
    let X2,Y2,Z2,T2 = edwards_prexprojdouble (f,a,d) (X1,Y1,Z1) in
    (X2,Y2,Z2)`;;

let EDWARDS_PROJDOUBLE = Miz3_inline.prove
 (`!(f:A ring) a d x1 y1 X1 Y1 Z1.
        field f /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular(f,a,d) /\
        edwards_curve(f,a,d) (x1,y1) /\
        projective f (x1,y1) (X1,Y1,Z1)
        ==> projective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
                         (edwards_projdouble (f,a,d) (X1,Y1,Z1))`,
  ("@binding:EC/exprojective.ml:354:4:EDWARDS_PROJDOUBLE:0", {miz|!(f:(A)ring) a d x1 y1 X1 Y1 Z1. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d) /\
edwards_curve (f,a,d) (x1,y1) /\
projective f (x1,y1) (X1,Y1,Z1)
==> projective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
    (edwards_projdouble (f,a,d) (X1,Y1,Z1)))
proof
  let f be (A)ring;
  let a d x1 y1 X1 Y1 Z1 be A;
  assume field f /\
  a IN ring_carrier f /\
  d IN ring_carrier f /\
  edwards_nonsingular (f,a,d) /\
  edwards_curve (f,a,d) (x1,y1) /\
  projective f (x1,y1) (X1,Y1,Z1) [hyp];
  exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
  (edwards_prexprojdouble (f,a,d) (X1,Y1,Z1)) [fact] by MATCH_MP EDWARDS_PREXPROJDOUBLE, hyp;
  exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
  (ring_mul f (ring_of_num f 2)
   (ring_mul f X1
   (ring_mul f Y1
   (ring_sub f
    (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f Z1 2))
    (ring_pow f Y1 2))
   (ring_mul f a (ring_pow f X1 2))))),
   ring_mul f
   (ring_add f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2)))
   (ring_sub f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2))),
   ring_mul f
   (ring_add f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2)))
   (ring_sub f
    (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f Z1 2))
    (ring_pow f Y1 2))
   (ring_mul f a (ring_pow f X1 2))),
   ring_mul f (ring_of_num f 2)
   (ring_mul f X1
   (ring_mul f Y1
   (ring_sub f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2))))))
  ==> projective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
      (ring_mul f (ring_of_num f 2)
       (ring_mul f X1
       (ring_mul f Y1
       (ring_sub f
        (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f Z1 2))
        (ring_pow f Y1 2))
       (ring_mul f a (ring_pow f X1 2))))),
       ring_mul f
       (ring_add f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2)))
       (ring_sub f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2))),
       ring_mul f
       (ring_add f (ring_pow f Y1 2) (ring_mul f a (ring_pow f X1 2)))
       (ring_sub f
        (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f Z1 2))
        (ring_pow f Y1 2))
       (ring_mul f a (ring_pow f X1 2)))) [sufficient2] by ASM_SIMP_TAC [EXPROJECTIVE_PROJECTIVE; edwards_add], hyp;
  exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
  (edwards_prexprojdouble (f,a,d) (X1,Y1,Z1))
  ==> projective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
      (edwards_projdouble (f,a,d) (X1,Y1,Z1)) [sufficient] by REWRITE_TAC
    [edwards_projdouble; edwards_prexprojdouble; LET_DEF; LET_END_DEF], sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A negated doubling variant.                                               *)
(* ------------------------------------------------------------------------- *)

let edwards_prexprojdoublen = define
 `edwards_prexprojdoublen (f,a:A,d:A) (X1,Y1,Z1) =
    let X3,Y3,Z3,T3 = edwards_prexprojdouble (f,a,d) (X1,Y1,Z1) in
    (ring_neg f X3,
     ring_neg f Y3,
     ring_neg f Z3,
     ring_neg f T3)`;;

let EDWARDS_PREXPROJDOUBLEN_EXPROJADDN = Miz3_inline.prove
 (`!f a d X1 Y1 Z1 T1.
     field f /\
     a IN ring_carrier f /\ d IN ring_carrier f /\
     edwards_excurve (f,a,d) (X1,Y1,Z1,T1)
     ==> edwards_prexprojdoublen (f,a,d) (X1,Y1,Z1) =
         edwards_exprojaddn (f,a,d) (X1,Y1,Z1,T1) (X1,Y1,Z1,T1)`,
  ("@binding:EC/exprojective.ml:381:4:EDWARDS_PREXPROJDOUBLEN_EXPROJADDN:0", {miz|!(f:(?528837)ring) a d X1 Y1 Z1 T1. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_excurve (f,a,d) (X1,Y1,Z1,T1)
==> edwards_prexprojdoublen (f,a,d) (X1,Y1,Z1) =
    edwards_exprojaddn (f,a,d) (X1,Y1,Z1,T1) (X1,Y1,Z1,T1)) by (REWRITE_TAC [edwards_prexprojdoublen; edwards_exprojaddn] THEN ASM_SIMP_TAC [GSYM EDWARDS_PREXPROJDOUBLE_EXPROJADD]);
|miz}));;

let EDWARDS_PREXPROJDOUBLEN = Miz3_inline.prove
 (`!(f:A ring) a d x1 y1 X1 Y1 Z1.
        field f /\
        a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular(f,a,d) /\
        edwards_curve(f,a,d) (x1,y1) /\
        projective f (x1,y1) (X1,Y1,Z1)
        ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
                           (edwards_prexprojdoublen (f,a,d) (X1,Y1,Z1))`,
  ("@binding:EC/exprojective.ml:391:4:EDWARDS_PREXPROJDOUBLEN:0", {miz|!(f:(A)ring) a d x1 y1 X1 Y1 Z1. (field f /\
a IN ring_carrier f /\
d IN ring_carrier f /\
edwards_nonsingular (f,a,d) /\
edwards_curve (f,a,d) (x1,y1) /\
projective f (x1,y1) (X1,Y1,Z1)
==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
    (edwards_prexprojdoublen (f,a,d) (X1,Y1,Z1)))
proof
  let f be (A)ring;
  let a d x1 y1 X1 Y1 Z1 be A;
  now [sufficient]
    assume field f [hyp];
    assume a IN ring_carrier f [hyp2];
    assume d IN ring_carrier f [hyp3];
    assume edwards_nonsingular (f,a,d) [hyp4];
    assume edwards_curve (f,a,d) (x1,y1) [hyp5];
    thus projective f (x1,y1) (X1,Y1,Z1)
    ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
        (edwards_prexprojdoublen (f,a,d) (X1,Y1,Z1))
    proof
      exprojective f (x1,y1) (X1,Y1,Z1,ring_div f (ring_mul f X1 Y1) Z1)
      ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
          (edwards_prexprojdoublen (f,a,d) (X1,Y1,Z1)) [sufficient2]
      proof
        set T1 = ring_div f (ring_mul f X1 Y1) Z1 [definition];
        ring_div f (ring_mul f X1 Y1) Z1 = T1 [fold] by SYM, definition;
        (field f /\
         a IN ring_carrier f /\
         d IN ring_carrier f /\
         exprojective f (x1,y1) (X1,Y1,Z1,T1)
         ==> (edwards_curve (f,a,d) (x1,y1) <=>
              edwards_excurve (f,a,d) (X1,Y1,Z1,T1)))
        ==> (field f /\
             a IN ring_carrier f /\
             d IN ring_carrier f /\
             edwards_excurve (f,a,d) (X1,Y1,Z1,T1)
             ==> edwards_prexprojdoublen (f,a,d) (X1,Y1,Z1) =
                 edwards_exprojaddn (f,a,d) (X1,Y1,Z1,T1) (X1,Y1,Z1,T1))
        ==> exprojective f (x1,y1) (X1,Y1,Z1,T1)
        ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
            (edwards_prexprojdoublen (f,a,d) (X1,Y1,Z1)) [sufficient4] by ASM_SIMP_TAC [EDWARDS_EXPROJADDN], hyp, hyp2, hyp3, hyp4, hyp5, fold;
        (field f /\
         a IN ring_carrier f /\
         d IN ring_carrier f /\
         edwards_excurve (f,a,d) (X1,Y1,Z1,T1)
         ==> edwards_prexprojdoublen (f,a,d) (X1,Y1,Z1) =
             edwards_exprojaddn (f,a,d) (X1,Y1,Z1,T1) (X1,Y1,Z1,T1))
        ==> exprojective f (x1,y1) (X1,Y1,Z1,T1)
        ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
            (edwards_prexprojdoublen (f,a,d) (X1,Y1,Z1)) [sufficient3] by MP_TAC
          (ISPECL
             [`f:A ring`;
             `a:A`;
             `d:A`;
             `(x1:A,y1:A)`;
             `(X1:A,Y1:A,Z1:A,T1:A)`] EDWARDS_EXCURVE), hyp, hyp2, hyp3, hyp4, hyp5, fold, sufficient4;
        exprojective f (x1,y1) (X1,Y1,Z1,T1)
        ==> exprojective f (edwards_add (f,a,d) (x1,y1) (x1,y1))
            (edwards_prexprojdoublen (f,a,d) (X1,Y1,Z1)) [result] by MP_TAC
          (ISPECL
             [`f:A ring`;
             `a:A`;
             `d:A`;
             `X1:A`;
             `Y1:A`;
             `Z1:A`;
             `T1:A`] EDWARDS_PREXPROJDOUBLEN_EXPROJADDN), hyp, hyp2, hyp3, hyp4, hyp5, fold, sufficient3;
      qed by SUBS, definition, result;
    qed by ASM_SIMP_TAC [PROJECTIVE_EXPROJECTIVE], hyp, hyp2, hyp3, hyp4, hyp5, sufficient2;
  end;
qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), sufficient;
|miz}));;

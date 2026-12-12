(* ------------------------------------------------------------------------- *)
(* Jacobian coordinates, (x,y,z) |-> (x/z^2,y/z^3) and (1,1,0) |-> infinity  *)
(* ------------------------------------------------------------------------- *)

needs "EC/weierstrass.ml";;

let jacobian_point = define
 `jacobian_point f (x,y,z) <=>
        x IN ring_carrier f /\ y IN ring_carrier f /\ z IN ring_carrier f`;;

let jacobian_curve = define
 `jacobian_curve (f,a:A,b) (x,y,z) <=>
        x IN ring_carrier f /\
        y IN ring_carrier f /\
        z IN ring_carrier f /\
        ring_pow f y 2 =
        ring_add f (ring_pow f x 3)
                   (ring_add f (ring_mul f a (ring_mul f x (ring_pow f z 4)))
                               (ring_mul f b (ring_pow f z 6)))`;;

let weierstrass_of_jacobian = define
 `weierstrass_of_jacobian (f:A ring) (x,y,z) =
        if z = ring_0 f then NONE
        else SOME(ring_div f x (ring_pow f z 2),
                  ring_div f y (ring_pow f z 3))`;;

let jacobian_of_weierstrass = define
 `jacobian_of_weierstrass (f:A ring) NONE = (ring_1 f,ring_1 f,ring_0 f) /\
  jacobian_of_weierstrass f (SOME(x,y)) = (x,y,ring_1 f)`;;

let jacobian_eq = define
 `jacobian_eq (f:A ring) (x,y,z) (x',y',z') <=>
        (z = ring_0 f <=> z' = ring_0 f) /\
        ring_mul f x (ring_pow f z' 2) = ring_mul f x' (ring_pow f z 2) /\
        ring_mul f y (ring_pow f z' 3) = ring_mul f y' (ring_pow f z 3)`;;

let jacobian_0 = new_definition
 `jacobian_0 (f:A ring,a:A,b:A) = (ring_1 f,ring_1 f,ring_0 f)`;;

let jacobian_neg = new_definition
 `jacobian_neg (f,a:A,b:A) (x,y,z) = (x:A,ring_neg f y:A,z:A)`;;

let jacobian_add = new_definition
 `jacobian_add (f:A ring,a,b) (x1,y1,z1) (x2,y2,z2) =
   if z1 = ring_0 f then (x2,y2,z2)
   else if z2 = ring_0 f then (x1,y1,z1)
   else if jacobian_eq f (x1,y1,z1) (x2,y2,z2) then
     let v = ring_mul f (ring_of_num f 4) (ring_mul f x1 (ring_pow f y1 2))
     and w =
       ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
       (ring_mul f a (ring_pow f z1 4)) in
     let x3 =
       ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
       (ring_pow f w 2) in
     x3,
     ring_add f (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
     (ring_mul f (ring_sub f v x3) w),
     ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)
    else if jacobian_eq f (jacobian_neg (f,a,b) (x1,y1,z1)) (x2,y2,z2) then
      jacobian_0 (f,a,b)
    else
     let r = ring_mul f x1 (ring_pow f z2 2)
     and s = ring_mul f x2 (ring_pow f z1 2)
     and t = ring_mul f y1 (ring_pow f z2 3)
     and u = ring_mul f y2 (ring_pow f z1 3) in
     let v = ring_sub f s r
     and w = ring_sub f u t in
     let x3 =
         ring_add f
         (ring_sub f (ring_neg f (ring_pow f v 3))
         (ring_mul f (ring_of_num f 2) (ring_mul f r (ring_pow f v 2))))
         (ring_pow f w 2) in
     x3,
     ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
     (ring_mul f (ring_sub f (ring_mul f r (ring_pow f v 2)) x3) w),
     ring_mul f v (ring_mul f z1 z2)`;;

let JACOBIAN_CURVE_IMP_POINT = Miz3_inline.prove
 (`!f a b p. jacobian_curve(f,a,b) p ==> jacobian_point f p`,
  ("@binding:EC/jacobian.ml:78:4:JACOBIAN_CURVE_IMP_POINT:0", {miz|!(f:(?515027)ring) a b p. (jacobian_curve (f,a,b) p ==> jacobian_point f p) by (REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM] THEN SIMP_TAC [jacobian_curve; jacobian_point]);
|miz}));;

let JACOBIAN_OF_WEIERSTRASS_POINT_EQ = Miz3_inline.prove
 (`!(f:A ring) p.
        jacobian_point f (jacobian_of_weierstrass f p) <=>
        weierstrass_point f p`,
  ("@binding:EC/jacobian.ml:83:4:JACOBIAN_OF_WEIERSTRASS_POINT_EQ:0", {miz|!(f:(A)ring) p. (jacobian_point f (jacobian_of_weierstrass f p) <=>
weierstrass_point f p)
proof
  forall (f :(A)ring).
      (jacobian_point (f :(A)ring)
       (jacobian_of_weierstrass (f :(A)ring) NONE) <=>
       weierstrass_point (f :(A)ring) NONE) /\
      (forall p1 p2.
           jacobian_point (f :(A)ring)
           (jacobian_of_weierstrass (f :(A)ring) (SOME (p1,p2))) <=>
           weierstrass_point (f :(A)ring) (SOME (p1,p2))) [sufficient] by (REWRITE_TAC [weierstrass_point; jacobian_of_weierstrass] THEN SIMP_TAC [jacobian_point; RING_0; RING_1]);
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM], sufficient;
|miz}));;

let JACOBIAN_OF_WEIERSTRASS_POINT = Miz3_inline.prove
 (`!(f:A ring) p.
        weierstrass_point f p
        ==> jacobian_point f (jacobian_of_weierstrass f p)`,
  ("@binding:EC/jacobian.ml:91:4:JACOBIAN_OF_WEIERSTRASS_POINT:0", {miz|!(f:(A)ring) p. (weierstrass_point f p
==> jacobian_point f (jacobian_of_weierstrass f p)) by REWRITE_TAC [JACOBIAN_OF_WEIERSTRASS_POINT_EQ];
|miz}));;

let WEIERSTRASS_OF_JACOBIAN_POINT = Miz3_inline.prove
 (`!(f:A ring) p.
        jacobian_point f p
        ==> weierstrass_point f (weierstrass_of_jacobian f p)`,
  ("@binding:EC/jacobian.ml:97:4:WEIERSTRASS_OF_JACOBIAN_POINT:0", {miz|!(f:(A)ring) p. (jacobian_point f p
==> weierstrass_point f (weierstrass_of_jacobian f p))
proof
  forall f (p1 :A) p1' p2.
      (p1 :A) IN ring_carrier f /\
      p1' IN ring_carrier f /\
      p2 IN ring_carrier f
      ==> weierstrass_point f
          (if p2 = ring_0 f
           then NONE
           else SOME
                (ring_div f (p1 :A) (ring_pow f p2 2),
                 ring_div f p1' (ring_pow f p2 3))) [sufficient]
  proof
    let f be (A)ring;
    let p1 p1' p2 be A;
    cases;
    suppose p2 = ring_0 f [case_hyp];
    qed by ASM_SIMP_TAC [weierstrass_point; RING_DIV; RING_POW], case_hyp;
    suppose ~(p2 = ring_0 f) [case_hyp2];
    qed by ASM_SIMP_TAC [weierstrass_point; RING_DIV; RING_POW], case_hyp2;
  end;
qed by SIMP_TAC [FORALL_PAIR_THM; weierstrass_of_jacobian; jacobian_point], sufficient;
|miz}));;

let JACOBIAN_OF_WEIERSTRASS_EQ = Miz3_inline.prove
 (`!(f:A ring) p q.
        field f
        ==> (jacobian_of_weierstrass f p = jacobian_of_weierstrass f q <=>
             p = q)`,
  ("@binding:EC/jacobian.ml:105:4:JACOBIAN_OF_WEIERSTRASS_EQ:0", {miz|!(f:(A)ring) p q. (field f
==> (jacobian_of_weierstrass f p = jacobian_of_weierstrass f q <=>
     p = q))
proof
  forall (f :(A)ring).
      (forall p1 p2.
           ~(ring_1 (f :(A)ring) = ring_0 (f :(A)ring)) /\
           (forall x.
                x IN ring_carrier (f :(A)ring) /\
                ~(x = ring_0 (f :(A)ring))
                ==> (exists y.
                         y IN ring_carrier (f :(A)ring) /\
                         ring_mul (f :(A)ring) x y = ring_1 (f :(A)ring)))
           ==> (jacobian_of_weierstrass (f :(A)ring) NONE =
                jacobian_of_weierstrass (f :(A)ring) (SOME (p1,p2)) <=>
                NONE = SOME (p1,p2))) /\
      (forall p1 p2.
           (~(ring_1 (f :(A)ring) = ring_0 (f :(A)ring)) /\
            (forall x.
                 x IN ring_carrier (f :(A)ring) /\
                 ~(x = ring_0 (f :(A)ring))
                 ==> (exists y.
                          y IN ring_carrier (f :(A)ring) /\
                          ring_mul (f :(A)ring) x y = ring_1 (f :(A)ring)))
            ==> (jacobian_of_weierstrass (f :(A)ring) (SOME (p1,p2)) =
                 jacobian_of_weierstrass (f :(A)ring) NONE <=>
                 SOME (p1,p2) = NONE)) /\
           (forall p1' p2'.
                ~(ring_1 (f :(A)ring) = ring_0 (f :(A)ring)) /\
                (forall x.
                     x IN ring_carrier (f :(A)ring) /\
                     ~(x = ring_0 (f :(A)ring))
                     ==> (exists y.
                              y IN ring_carrier (f :(A)ring) /\
                              ring_mul (f :(A)ring) x y =
                              ring_1 (f :(A)ring)))
                ==> (jacobian_of_weierstrass (f :(A)ring) (SOME (p1,p2)) =
                     jacobian_of_weierstrass (f :(A)ring)
                     (SOME (p1',p2')) <=>
                     SOME (p1,p2) = SOME (p1',p2')))) [sufficient] by (REWRITE_TAC [jacobian_of_weierstrass; option_DISTINCT; option_INJ] THEN SIMP_TAC [PAIR_EQ]);
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM; field], sufficient;
|miz}));;

let WEIERSTRASS_OF_JACOBIAN_EQ = Miz3_inline.prove
 (`!(f:A ring) p q.
        field f /\ jacobian_point f p /\ jacobian_point f q
        ==> (weierstrass_of_jacobian f p = weierstrass_of_jacobian f q <=>
             jacobian_eq f p q)`,
  ("@binding:EC/jacobian.ml:114:4:WEIERSTRASS_OF_JACOBIAN_EQ:0", {miz|!(f:(A)ring) p q. (field f /\ jacobian_point f p /\ jacobian_point f q
==> (weierstrass_of_jacobian f p = weierstrass_of_jacobian f q <=>
     jacobian_eq f p q))
proof
  forall (f :(A)ring) p1 p1' p2 p1'' p1''' p2'.
      field (f :(A)ring) /\
      (p1 IN ring_carrier (f :(A)ring) /\
       p1' IN ring_carrier (f :(A)ring) /\
       p2 IN ring_carrier (f :(A)ring)) /\
      p1'' IN ring_carrier (f :(A)ring) /\
      p1''' IN ring_carrier (f :(A)ring) /\
      p2' IN ring_carrier (f :(A)ring)
      ==> ((if p2 = ring_0 (f :(A)ring)
            then NONE
            else SOME
                 (ring_div (f :(A)ring) p1 (ring_pow (f :(A)ring) p2 2),
                  ring_div (f :(A)ring) p1' (ring_pow (f :(A)ring) p2 3))) =
           (if p2' = ring_0 (f :(A)ring)
            then NONE
            else SOME
                 (ring_div (f :(A)ring) p1''
                  (ring_pow (f :(A)ring) p2' 2),
                  ring_div (f :(A)ring) p1'''
                  (ring_pow (f :(A)ring) p2' 3))) <=>
           (p2 = ring_0 (f :(A)ring) <=> p2' = ring_0 (f :(A)ring)) /\
           ring_mul (f :(A)ring) p1 (ring_pow (f :(A)ring) p2' 2) =
           ring_mul (f :(A)ring) p1'' (ring_pow (f :(A)ring) p2 2) /\
           ring_mul (f :(A)ring) p1' (ring_pow (f :(A)ring) p2' 3) =
           ring_mul (f :(A)ring) p1''' (ring_pow (f :(A)ring) p2 3)) [sufficient2]
  proof
    let f be (A)ring;
    let p1 p1' p2 p1'' p1''' p2' be A;
    assume field f /\
    (p1 IN ring_carrier f /\ p1' IN ring_carrier f /\ p2 IN ring_carrier f) /\
    p1'' IN ring_carrier f /\
    p1''' IN ring_carrier f /\
    p2' IN ring_carrier f [hyp];
    field f [part] by MESON_TAC, hyp;
    p1 IN ring_carrier f [part2] by MESON_TAC, hyp;
    p1' IN ring_carrier f [part3] by MESON_TAC, hyp;
    p2 IN ring_carrier f [part4] by MESON_TAC, hyp;
    p1'' IN ring_carrier f [part5] by MESON_TAC, hyp;
    p1''' IN ring_carrier f [part6] by MESON_TAC, hyp;
    p2' IN ring_carrier f [part7] by MESON_TAC, hyp;
    now [first]
      assume p2 = ring_0 f [hyp2];
      assume p2' = ring_0 f [hyp3];
      thus ring_mul f p1 (ring_pow f (ring_0 f) 2) =
      ring_mul f p1'' (ring_pow f (ring_0 f) 2) /\
      ring_mul f p1' (ring_pow f (ring_0 f) 3) =
      ring_mul f p1''' (ring_pow f (ring_0 f) 3) by FIELD_TAC, part, part2, part3, part4, part5, part6, part7, hyp2, hyp3;
    end;
    now [second]
      assume ~(p2 = ring_0 f) [hyp4];
      assume ~(p2' = ring_0 f) [hyp5];
      thus ring_div f p1 (ring_pow f p2 2),ring_div f p1' (ring_pow f p2 3) =
      ring_div f p1'' (ring_pow f p2' 2),ring_div f p1''' (ring_pow f p2' 3) <=>
      ring_mul f p1 (ring_pow f p2' 2) = ring_mul f p1'' (ring_pow f p2 2) /\
      ring_mul f p1' (ring_pow f p2' 3) = ring_mul f p1''' (ring_pow f p2 3) by (ASM_SIMP_TAC [RING_MUL_RZERO; PAIR_EQ] THEN FIELD_TAC), part, part2, part3, part4, part5, part6, part7, hyp4, hyp5;
    end;
  qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [option_INJ; option_DISTINCT])), part, part2, part3, part4, part5, part6, part7, first, second;
  forall (f :(A)ring) p1 p1' p2 p1'' p1''' p2'.
      field (f :(A)ring) /\
      (p1 IN ring_carrier (f :(A)ring) /\
       p1' IN ring_carrier (f :(A)ring) /\
       p2 IN ring_carrier (f :(A)ring)) /\
      p1'' IN ring_carrier (f :(A)ring) /\
      p1''' IN ring_carrier (f :(A)ring) /\
      p2' IN ring_carrier (f :(A)ring)
      ==> (weierstrass_of_jacobian (f :(A)ring) (p1,p1',p2) =
           weierstrass_of_jacobian (f :(A)ring) (p1'',p1''',p2') <=>
           jacobian_eq (f :(A)ring) (p1,p1',p2) (p1'',p1''',p2')) [sufficient] by REWRITE_TAC [weierstrass_of_jacobian; jacobian_eq], sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; jacobian_point], sufficient;
|miz}));;

let WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS = Miz3_inline.prove
 (`!(f:A ring) p.
        field f /\ weierstrass_point f p
        ==> weierstrass_of_jacobian f (jacobian_of_weierstrass f p) = p`,
  ("@binding:EC/jacobian.ml:126:4:WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS:0", {miz|!(f:(A)ring) p. (field f /\ weierstrass_point f p
==> weierstrass_of_jacobian f (jacobian_of_weierstrass f p) = p)
proof
  forall (f :(A)ring).
      ((~(ring_1 (f :(A)ring) = ring_0 (f :(A)ring)) /\
        (forall x.
             x IN ring_carrier (f :(A)ring) /\ ~(x = ring_0 (f :(A)ring))
             ==> (exists y.
                      y IN ring_carrier (f :(A)ring) /\
                      ring_mul (f :(A)ring) x y = ring_1 (f :(A)ring)))) /\
       weierstrass_point (f :(A)ring) NONE
       ==> weierstrass_of_jacobian (f :(A)ring)
           (jacobian_of_weierstrass (f :(A)ring) NONE) =
           NONE) /\
      (forall p1 p2.
           (~(ring_1 (f :(A)ring) = ring_0 (f :(A)ring)) /\
            (forall x.
                 x IN ring_carrier (f :(A)ring) /\
                 ~(x = ring_0 (f :(A)ring))
                 ==> (exists y.
                          y IN ring_carrier (f :(A)ring) /\
                          ring_mul (f :(A)ring) x y = ring_1 (f :(A)ring)))) /\
           weierstrass_point (f :(A)ring) (SOME (p1,p2))
           ==> weierstrass_of_jacobian (f :(A)ring)
               (jacobian_of_weierstrass (f :(A)ring) (SOME (p1,p2))) =
               SOME (p1,p2)) [sufficient] by SIMP_TAC
    [weierstrass_of_jacobian;
    jacobian_of_weierstrass;
    weierstrass_point;
    RING_POW_ONE;
    RING_DIV_1];
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM; field], sufficient;
|miz}));;

let JACOBIAN_OF_WEIERSTRASS_OF_JACOBIAN = Miz3_inline.prove
 (`!(f:A ring) p.
        field f /\ jacobian_point f p
        ==> jacobian_eq f
             (jacobian_of_weierstrass f (weierstrass_of_jacobian f p)) p`,
  ("@binding:EC/jacobian.ml:134:4:JACOBIAN_OF_WEIERSTRASS_OF_JACOBIAN:0", {miz|!(f:(A)ring) p. (field f /\ jacobian_point f p
==> jacobian_eq f
    (jacobian_of_weierstrass f (weierstrass_of_jacobian f p))
    p) by SIMP_TAC
  [GSYM WEIERSTRASS_OF_JACOBIAN_EQ;
  WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS;
  JACOBIAN_OF_WEIERSTRASS_POINT_EQ;
  WEIERSTRASS_OF_JACOBIAN_POINT];
|miz}));;

let JACOBIAN_OF_WEIERSTRASS_CURVE_EQ = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_point f p
        ==> (jacobian_curve (f,a,b) (jacobian_of_weierstrass f p) <=>
             weierstrass_curve (f,a,b) p)`,
  ("@binding:EC/jacobian.ml:144:4:JACOBIAN_OF_WEIERSTRASS_CURVE_EQ:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_point f p
==> (jacobian_curve (f,a,b) (jacobian_of_weierstrass f p) <=>
     weierstrass_curve (f,a,b) p))
proof
  now [first]
    let a b be A;
    let f be (A)ring;
    assume field f [hyp];
    assume a IN ring_carrier f [hyp2];
    assume b IN ring_carrier f [hyp3];
    thus ring_pow f (ring_1 f) 2 =
    ring_add f (ring_pow f (ring_1 f) 3)
    (ring_add f
     (ring_mul f a (ring_mul f (ring_1 f) (ring_pow f (ring_0 f) 4)))
    (ring_mul f b (ring_pow f (ring_0 f) 6))) by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]), hyp, hyp2, hyp3;
  end;
  now [second]
    let p2 a p1 b be A;
    let f be (A)ring;
    assume field f [hyp4];
    assume a IN ring_carrier f [hyp5];
    assume b IN ring_carrier f [hyp6];
    assume p1 IN ring_carrier f [hyp7];
    assume p2 IN ring_carrier f [hyp8];
    thus ring_pow f p2 2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f (ring_1 f) 4)))
    (ring_mul f b (ring_pow f (ring_1 f) 6))) <=>
    ring_pow f p2 2 =
    ring_add f (ring_pow f p1 3) (ring_add f (ring_mul f a p1) b) by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]), hyp4, hyp5, hyp6, hyp7, hyp8;
  end;
  forall (f :(A)ring) a b.
      (field (f :(A)ring) /\
       a IN ring_carrier (f :(A)ring) /\
       b IN ring_carrier (f :(A)ring)
       ==> ring_pow (f :(A)ring) (ring_1 (f :(A)ring)) 2 =
           ring_add (f :(A)ring)
           (ring_pow (f :(A)ring) (ring_1 (f :(A)ring)) 3)
           (ring_add (f :(A)ring)
            (ring_mul (f :(A)ring) a
            (ring_mul (f :(A)ring) (ring_1 (f :(A)ring))
            (ring_pow (f :(A)ring) (ring_0 (f :(A)ring)) 4)))
           (ring_mul (f :(A)ring) b
           (ring_pow (f :(A)ring) (ring_0 (f :(A)ring)) 6)))) /\
      (forall p1 p2.
           field (f :(A)ring) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           p1 IN ring_carrier (f :(A)ring) /\
           p2 IN ring_carrier (f :(A)ring)
           ==> (ring_pow (f :(A)ring) p2 2 =
                ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
                (ring_add (f :(A)ring)
                 (ring_mul (f :(A)ring) a
                 (ring_mul (f :(A)ring) p1
                 (ring_pow (f :(A)ring) (ring_1 (f :(A)ring)) 4)))
                (ring_mul (f :(A)ring) b
                (ring_pow (f :(A)ring) (ring_1 (f :(A)ring)) 6))) <=>
                ring_pow (f :(A)ring) p2 2 =
                ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
                (ring_add (f :(A)ring) (ring_mul (f :(A)ring) a p1) b))) [sufficient3] by REPEAT STRIP_TAC, first, second;
  forall (f :(A)ring) a b.
      (field (f :(A)ring) /\
       a IN ring_carrier (f :(A)ring) /\
       b IN ring_carrier (f :(A)ring)
       ==> jacobian_curve ((f :(A)ring),a,b)
           (ring_1 (f :(A)ring),ring_1 (f :(A)ring),ring_0 (f :(A)ring))) /\
      (forall p1 p2.
           field (f :(A)ring) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           p1 IN ring_carrier (f :(A)ring) /\
           p2 IN ring_carrier (f :(A)ring)
           ==> (jacobian_curve ((f :(A)ring),a,b)
                (p1,p2,ring_1 (f :(A)ring)) <=>
                p1 IN ring_carrier (f :(A)ring) /\
                p2 IN ring_carrier (f :(A)ring) /\
                ring_pow (f :(A)ring) p2 2 =
                ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
                (ring_add (f :(A)ring) (ring_mul (f :(A)ring) a p1) b))) [sufficient2] by SIMP_TAC [jacobian_curve; RING_0; RING_1], sufficient3;
  forall (f :(A)ring) a b.
      (field (f :(A)ring) /\
       a IN ring_carrier (f :(A)ring) /\
       b IN ring_carrier (f :(A)ring)
       ==> (jacobian_curve ((f :(A)ring),a,b)
            (jacobian_of_weierstrass (f :(A)ring) NONE) <=>
            weierstrass_curve ((f :(A)ring),a,b) NONE)) /\
      (forall p1 p2.
           field (f :(A)ring) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           p1 IN ring_carrier (f :(A)ring) /\
           p2 IN ring_carrier (f :(A)ring)
           ==> (jacobian_curve ((f :(A)ring),a,b)
                (jacobian_of_weierstrass (f :(A)ring) (SOME (p1,p2))) <=>
                weierstrass_curve ((f :(A)ring),a,b) (SOME (p1,p2)))) [sufficient] by REWRITE_TAC [weierstrass_curve; jacobian_of_weierstrass], sufficient2;
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM; weierstrass_point], sufficient;
|miz}));;

let JACOBIAN_OF_WEIERSTRASS_CURVE = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_curve (f,a,b) p
        ==> jacobian_curve (f,a,b) (jacobian_of_weierstrass f p)`,
  ("@binding:EC/jacobian.ml:157:4:JACOBIAN_OF_WEIERSTRASS_CURVE:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_curve (f,a,b) p
==> jacobian_curve (f,a,b) (jacobian_of_weierstrass f p)) by MESON_TAC [JACOBIAN_OF_WEIERSTRASS_CURVE_EQ; WEIERSTRASS_CURVE_IMP_POINT];
|miz}));;

let WEIERSTRASS_OF_JACOBIAN_CURVE = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_curve (f,a,b) p
        ==> weierstrass_curve (f,a,b) (weierstrass_of_jacobian f p)`,
  ("@binding:EC/jacobian.ml:165:4:WEIERSTRASS_OF_JACOBIAN_CURVE:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
jacobian_curve (f,a,b) p
==> weierstrass_curve (f,a,b) (weierstrass_of_jacobian f p))
proof
  forall (f :(A)ring) a b p1 p1' p2.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p1' IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      ring_pow (f :(A)ring) p1' 2 =
      ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
      (ring_add (f :(A)ring)
       (ring_mul (f :(A)ring) a
       (ring_mul (f :(A)ring) p1 (ring_pow (f :(A)ring) p2 4)))
      (ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 6)))
      ==> weierstrass_curve ((f :(A)ring),a,b)
          (if p2 = ring_0 (f :(A)ring)
           then NONE
           else SOME
                (ring_div (f :(A)ring) p1 (ring_pow (f :(A)ring) p2 2),
                 ring_div (f :(A)ring) p1' (ring_pow (f :(A)ring) p2 3))) [sufficient]
  proof
    let f be (A)ring;
    let a b p1 p1' p2 be A;
    assume field f /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    p1 IN ring_carrier f /\
    p1' IN ring_carrier f /\
    p2 IN ring_carrier f /\
    ring_pow f p1' 2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
    (ring_mul f b (ring_pow f p2 6))) [hyp];
    field f [part] by MESON_TAC, hyp;
    a IN ring_carrier f [part2] by MESON_TAC, hyp;
    b IN ring_carrier f [part3] by MESON_TAC, hyp;
    p1 IN ring_carrier f [part4] by MESON_TAC, hyp;
    p1' IN ring_carrier f [part5] by MESON_TAC, hyp;
    p2 IN ring_carrier f [part6] by MESON_TAC, hyp;
    ring_pow f p1' 2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
    (ring_mul f b (ring_pow f p2 6))) [part7] by MESON_TAC, hyp;
    cases;
    suppose p2 = ring_0 f [case_hyp];
    qed by ASM_SIMP_TAC [weierstrass_curve; RING_DIV; RING_POW], part, part2, part3, part4, part5, part6, part7, case_hyp;
    suppose ~(p2 = ring_0 f) [case_hyp2];
      weierstrass_curve (f,a,b)
      (SOME
      (ring_div f p1 (ring_pow f p2 2),ring_div f p1' (ring_pow f p2 3))) [reduced] by (ASM_SIMP_TAC [weierstrass_curve; RING_DIV; RING_POW] THEN FIELD_TAC), part, part2, part3, part4, part5, part6, part7, case_hyp2;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
qed by SIMP_TAC [FORALL_PAIR_THM; weierstrass_of_jacobian; jacobian_curve], sufficient;
|miz}));;

let JACOBIAN_POINT_NEG = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_point f p
        ==> jacobian_point f (jacobian_neg (f,a,b) p)`,
  ("@binding:EC/jacobian.ml:175:4:JACOBIAN_POINT_NEG:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
jacobian_point f p
==> jacobian_point f (jacobian_neg (f,a,b) p))
proof
  now [branch]
    let p2 p1' b a p1 be A;
    let f be (A)ring;
    assume field f [hyp];
    assume a IN ring_carrier f [hyp2];
    assume b IN ring_carrier f [hyp3];
    assume p1 IN ring_carrier f [hyp4];
    assume p1' IN ring_carrier f [hyp5];
    assume p2 IN ring_carrier f [hyp6];
    thus p1 IN ring_carrier f by TRY RING_CARRIER_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
  end;
  now [branch2]
    let p2 p1 b a p1' be A;
    let f be (A)ring;
    assume field f [hyp7];
    assume a IN ring_carrier f [hyp8];
    assume b IN ring_carrier f [hyp9];
    assume p1 IN ring_carrier f [hyp10];
    assume p1' IN ring_carrier f [hyp11];
    assume p2 IN ring_carrier f [hyp12];
    thus ring_neg f p1' IN ring_carrier f by TRY RING_CARRIER_TAC, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12;
  end;
  now [branch3]
    let p1' p1 b a p2 be A;
    let f be (A)ring;
    assume field f [hyp13];
    assume a IN ring_carrier f [hyp14];
    assume b IN ring_carrier f [hyp15];
    assume p1 IN ring_carrier f [hyp16];
    assume p1' IN ring_carrier f [hyp17];
    assume p2 IN ring_carrier f [hyp18];
    thus p2 IN ring_carrier f by TRY RING_CARRIER_TAC, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18;
  end;
  forall (f :(A)ring) a b p1 p1' p2.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p1' IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring)
      ==> p1 IN ring_carrier (f :(A)ring) /\
          ring_neg (f :(A)ring) p1' IN ring_carrier (f :(A)ring) /\
          p2 IN ring_carrier (f :(A)ring) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3;
qed by REWRITE_TAC [FORALL_PAIR_THM; jacobian_neg; jacobian_point], sufficient;
|miz}));;

let JACOBIAN_CURVE_NEG = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_curve (f,a,b) p
        ==> jacobian_curve (f,a,b) (jacobian_neg (f,a,b) p)`,
  ("@binding:EC/jacobian.ml:186:4:JACOBIAN_CURVE_NEG:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
jacobian_curve (f,a,b) p
==> jacobian_curve (f,a,b) (jacobian_neg (f,a,b) p))
proof
  now [branch]
    let p2 p1' b a p1 be A;
    let f be (A)ring;
    assume field f [hyp];
    assume a IN ring_carrier f [hyp2];
    assume b IN ring_carrier f [hyp3];
    assume p1 IN ring_carrier f [hyp4];
    assume p1' IN ring_carrier f [hyp5];
    assume p2 IN ring_carrier f [hyp6];
    assume ring_pow f p1' 2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
    (ring_mul f b (ring_pow f p2 6))) [hyp7];
    thus p1 IN ring_carrier f by TRY RING_CARRIER_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
  end;
  now [branch2]
    let p2 p1 b a p1' be A;
    let f be (A)ring;
    assume field f [hyp8];
    assume a IN ring_carrier f [hyp9];
    assume b IN ring_carrier f [hyp10];
    assume p1 IN ring_carrier f [hyp11];
    assume p1' IN ring_carrier f [hyp12];
    assume p2 IN ring_carrier f [hyp13];
    assume ring_pow f p1' 2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
    (ring_mul f b (ring_pow f p2 6))) [hyp14];
    thus ring_neg f p1' IN ring_carrier f by TRY RING_CARRIER_TAC, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14;
  end;
  now [branch3]
    let p1' p1 b a p2 be A;
    let f be (A)ring;
    assume field f [hyp15];
    assume a IN ring_carrier f [hyp16];
    assume b IN ring_carrier f [hyp17];
    assume p1 IN ring_carrier f [hyp18];
    assume p1' IN ring_carrier f [hyp19];
    assume p2 IN ring_carrier f [hyp20];
    assume ring_pow f p1' 2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
    (ring_mul f b (ring_pow f p2 6))) [hyp21];
    thus p2 IN ring_carrier f by TRY RING_CARRIER_TAC, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21;
  end;
  now [branch4]
    let p1' a p1 b p2 be A;
    let f be (A)ring;
    assume field f [hyp22];
    assume a IN ring_carrier f [hyp23];
    assume b IN ring_carrier f [hyp24];
    assume p1 IN ring_carrier f [hyp25];
    assume p1' IN ring_carrier f [hyp26];
    assume p2 IN ring_carrier f [hyp27];
    assume ring_pow f p1' 2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
    (ring_mul f b (ring_pow f p2 6))) [hyp28];
    thus ring_pow f (ring_neg f p1') 2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
    (ring_mul f b (ring_pow f p2 6)))
    proof
      ring_add f (ring_pow f p1 3)
      (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
      (ring_mul f b (ring_pow f p2 6))) =
      ring_pow f p1' 2
      ==> ring_pow f (ring_neg f p1') 2 =
          ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
          (ring_mul f b (ring_pow f p2 6))) [sufficient2] by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27;
    qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC SYM)), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, hyp28, sufficient2;
  end;
  forall (f :(A)ring) a b p1 p1' p2.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p1' IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      ring_pow (f :(A)ring) p1' 2 =
      ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
      (ring_add (f :(A)ring)
       (ring_mul (f :(A)ring) a
       (ring_mul (f :(A)ring) p1 (ring_pow (f :(A)ring) p2 4)))
      (ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 6)))
      ==> p1 IN ring_carrier (f :(A)ring) /\
          ring_neg (f :(A)ring) p1' IN ring_carrier (f :(A)ring) /\
          p2 IN ring_carrier (f :(A)ring) /\
          ring_pow (f :(A)ring) (ring_neg (f :(A)ring) p1') 2 =
          ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
          (ring_add (f :(A)ring)
           (ring_mul (f :(A)ring) a
           (ring_mul (f :(A)ring) p1 (ring_pow (f :(A)ring) p2 4)))
          (ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 6))) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
qed by REWRITE_TAC [FORALL_PAIR_THM; jacobian_neg; jacobian_curve], sufficient;
|miz}));;

let WEIERSTRASS_OF_JACOBIAN_NEG = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_point f p
        ==> weierstrass_of_jacobian f (jacobian_neg (f,a,b) p) =
            weierstrass_neg (f,a,b) (weierstrass_of_jacobian f p)`,
  ("@binding:EC/jacobian.ml:197:4:WEIERSTRASS_OF_JACOBIAN_NEG:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
jacobian_point f p
==> weierstrass_of_jacobian f (jacobian_neg (f,a,b) p) =
    weierstrass_neg (f,a,b) (weierstrass_of_jacobian f p))
proof
  forall (f :(A)ring) a b p1 p1' p2.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p1' IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring)
      ==> (if p2 = ring_0 (f :(A)ring)
           then NONE
           else SOME
                (ring_div (f :(A)ring) p1 (ring_pow (f :(A)ring) p2 2),
                 ring_div (f :(A)ring) (ring_neg (f :(A)ring) p1')
                 (ring_pow (f :(A)ring) p2 3))) =
          weierstrass_neg ((f :(A)ring),a,b)
          (if p2 = ring_0 (f :(A)ring)
           then NONE
           else SOME
                (ring_div (f :(A)ring) p1 (ring_pow (f :(A)ring) p2 2),
                 ring_div (f :(A)ring) p1' (ring_pow (f :(A)ring) p2 3))) [sufficient]
  proof
    let f be (A)ring;
    let a b p1 p1' p2 be A;
    assume field f /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    p1 IN ring_carrier f /\
    p1' IN ring_carrier f /\
    p2 IN ring_carrier f [hyp];
    cases;
    suppose p2 = ring_0 f [case_hyp];
    qed by ASM_REWRITE_TAC [weierstrass_neg; option_INJ; PAIR_EQ], hyp, case_hyp;
    suppose ~(p2 = ring_0 f) [case_hyp2];
      SOME
      (ring_div f p1 (ring_pow f p2 2),
       ring_div f (ring_neg f p1') (ring_pow f p2 3)) =
      weierstrass_neg (f,a,b)
      (if false
       then NONE
       else SOME
            (ring_div f p1 (ring_pow f p2 2),
             ring_div f p1' (ring_pow f p2 3))) [reduced] by (ASM_REWRITE_TAC [weierstrass_neg; option_INJ; PAIR_EQ] THEN FIELD_TAC), hyp, case_hyp2;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
qed by REWRITE_TAC
  [FORALL_PAIR_THM; jacobian_neg; weierstrass_of_jacobian; jacobian_point], sufficient;
|miz}));;

let JACOBIAN_EQ_NEG = Miz3_inline.prove
 (`!(f:A ring) a b p p'.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_point f p /\ jacobian_point f p' /\ jacobian_eq f p p'
        ==> jacobian_eq f
              (jacobian_neg (f,a,b) p) (jacobian_neg (f,a,b) p')`,
  ("@binding:EC/jacobian.ml:209:4:JACOBIAN_EQ_NEG:0", {miz|!(f:(A)ring) a b p p'. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
jacobian_point f p /\
jacobian_point f p' /\
jacobian_eq f p p'
==> jacobian_eq f (jacobian_neg (f,a,b) p) (jacobian_neg (f,a,b) p'))
proof
  let f be (A)ring;
  let a b be A;
  let p p' be A#A#A;
  now [sufficient]
    assume field f [hyp];
    assume a IN ring_carrier f [hyp2];
    assume b IN ring_carrier f [hyp3];
    assume jacobian_point f p [hyp4];
    assume jacobian_point f p' [hyp5];
    thus jacobian_eq f p p'
    ==> jacobian_eq f (jacobian_neg (f,a,b) p) (jacobian_neg (f,a,b) p') by ASM_SIMP_TAC [GSYM WEIERSTRASS_OF_JACOBIAN_EQ; JACOBIAN_POINT_NEG; WEIERSTRASS_OF_JACOBIAN_NEG], hyp, hyp2, hyp3, hyp4, hyp5;
  end;
qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), sufficient;
|miz}));;

let WEIERSTRASS_OF_JACOBIAN_NEG_OF_WEIERSTRASS = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_point f p
        ==> weierstrass_of_jacobian f
             (jacobian_neg (f,a,b) (jacobian_of_weierstrass f p)) =
            weierstrass_neg (f,a,b) p`,
  ("@binding:EC/jacobian.ml:220:4:WEIERSTRASS_OF_JACOBIAN_NEG_OF_WEIERSTRASS:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_point f p
==> weierstrass_of_jacobian f
    (jacobian_neg (f,a,b) (jacobian_of_weierstrass f p)) =
    weierstrass_neg (f,a,b) p) by SIMP_TAC
  [WEIERSTRASS_OF_JACOBIAN_NEG;
  JACOBIAN_OF_WEIERSTRASS_POINT;
  WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS];
|miz}));;

let JACOBIAN_OF_WEIERSTRASS_NEG = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_point f p
        ==> jacobian_eq f
             (jacobian_of_weierstrass f (weierstrass_neg (f,a,b) p))
             (jacobian_neg (f,a,b) (jacobian_of_weierstrass f p))`,
  ("@binding:EC/jacobian.ml:231:4:JACOBIAN_OF_WEIERSTRASS_NEG:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_point f p
==> jacobian_eq f
    (jacobian_of_weierstrass f (weierstrass_neg (f,a,b) p))
    (jacobian_neg (f,a,b) (jacobian_of_weierstrass f p))) by SIMP_TAC
  [GSYM WEIERSTRASS_OF_JACOBIAN_EQ;
  JACOBIAN_OF_WEIERSTRASS_POINT;
  JACOBIAN_POINT_NEG;
  WEIERSTRASS_POINT_NEG;
  WEIERSTRASS_OF_JACOBIAN_NEG;
  WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS];
|miz}));;

let JACOBIAN_POINT_ADD = Miz3_inline.prove
 (`!(f:A ring) a b p q.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_point f p /\ jacobian_point f q
        ==> jacobian_point f (jacobian_add (f,a,b) p q)`,
  ("@binding:EC/jacobian.ml:244:4:JACOBIAN_POINT_ADD:0", {miz|!(f:(A)ring) a b p q. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
jacobian_point f p /\
jacobian_point f q
==> jacobian_point f (jacobian_add (f,a,b) p q))
proof
  forall (f :(A)ring) a b p1 p1' p2 p1'' p1''' p2'.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      (p1 IN ring_carrier (f :(A)ring) /\
       p1' IN ring_carrier (f :(A)ring) /\
       p2 IN ring_carrier (f :(A)ring)) /\
      p1'' IN ring_carrier (f :(A)ring) /\
      p1''' IN ring_carrier (f :(A)ring) /\
      p2' IN ring_carrier (f :(A)ring)
      ==> jacobian_point (f :(A)ring)
          (if p2 = ring_0 (f :(A)ring)
           then p1'',p1''',p2'
           else if p2' = ring_0 (f :(A)ring)
                then p1,p1',p2
                else if (p2 = ring_0 (f :(A)ring) <=>
                         p2' = ring_0 (f :(A)ring)) /\
                        ring_mul (f :(A)ring) p1
                        (ring_pow (f :(A)ring) p2' 2) =
                        ring_mul (f :(A)ring) p1''
                        (ring_pow (f :(A)ring) p2 2) /\
                        ring_mul (f :(A)ring) p1'
                        (ring_pow (f :(A)ring) p2' 3) =
                        ring_mul (f :(A)ring) p1'''
                        (ring_pow (f :(A)ring) p2 3)
                     then ring_add (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_neg (f :(A)ring)
                           (ring_of_num (f :(A)ring) 2))
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 4)
                          (ring_mul (f :(A)ring) p1
                          (ring_pow (f :(A)ring) p1' 2))))
                          (ring_pow (f :(A)ring)
                           (ring_add (f :(A)ring)
                            (ring_mul (f :(A)ring)
                             (ring_of_num (f :(A)ring) 3)
                            (ring_pow (f :(A)ring) p1 2))
                           (ring_mul (f :(A)ring) a
                           (ring_pow (f :(A)ring) p2 4)))
                          2),
                          ring_add (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_neg (f :(A)ring)
                           (ring_of_num (f :(A)ring) 8))
                          (ring_pow (f :(A)ring) p1' 4))
                          (ring_mul (f :(A)ring)
                           (ring_sub (f :(A)ring)
                            (ring_mul (f :(A)ring)
                             (ring_of_num (f :(A)ring) 4)
                            (ring_mul (f :(A)ring) p1
                            (ring_pow (f :(A)ring) p1' 2)))
                           (ring_add (f :(A)ring)
                            (ring_mul (f :(A)ring)
                             (ring_neg (f :(A)ring)
                             (ring_of_num (f :(A)ring) 2))
                            (ring_mul (f :(A)ring)
                             (ring_of_num (f :(A)ring) 4)
                            (ring_mul (f :(A)ring) p1
                            (ring_pow (f :(A)ring) p1' 2))))
                           (ring_pow (f :(A)ring)
                            (ring_add (f :(A)ring)
                             (ring_mul (f :(A)ring)
                              (ring_of_num (f :(A)ring) 3)
                             (ring_pow (f :(A)ring) p1 2))
                            (ring_mul (f :(A)ring) a
                            (ring_pow (f :(A)ring) p2 4)))
                           2)))
                          (ring_add (f :(A)ring)
                           (ring_mul (f :(A)ring)
                            (ring_of_num (f :(A)ring) 3)
                           (ring_pow (f :(A)ring) p1 2))
                          (ring_mul (f :(A)ring) a
                          (ring_pow (f :(A)ring) p2 4)))),
                          ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                          (ring_mul (f :(A)ring) p1' p2)
                     else if jacobian_eq (f :(A)ring)
                             (jacobian_neg ((f :(A)ring),a,b)
                             (p1,p1',p2))
                             (p1'',p1''',p2')
                          then ring_1 (f :(A)ring),
                               ring_1 (f :(A)ring),
                               ring_0 (f :(A)ring)
                          else ring_add (f :(A)ring)
                               (ring_sub (f :(A)ring)
                                (ring_neg (f :(A)ring)
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1''
                                  (ring_pow (f :(A)ring) p2 2))
                                 (ring_mul (f :(A)ring) p1
                                 (ring_pow (f :(A)ring) p2' 2)))
                                3))
                               (ring_mul (f :(A)ring)
                                (ring_of_num (f :(A)ring) 2)
                               (ring_mul (f :(A)ring)
                                (ring_mul (f :(A)ring) p1
                                (ring_pow (f :(A)ring) p2' 2))
                               (ring_pow (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring) p1''
                                 (ring_pow (f :(A)ring) p2 2))
                                (ring_mul (f :(A)ring) p1
                                (ring_pow (f :(A)ring) p2' 2)))
                               2))))
                               (ring_pow (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring) p1'''
                                 (ring_pow (f :(A)ring) p2 3))
                                (ring_mul (f :(A)ring) p1'
                                (ring_pow (f :(A)ring) p2' 3)))
                               2),
                               ring_add (f :(A)ring)
                               (ring_mul (f :(A)ring)
                                (ring_neg (f :(A)ring)
                                (ring_mul (f :(A)ring) p1'
                                (ring_pow (f :(A)ring) p2' 3)))
                               (ring_pow (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring) p1''
                                 (ring_pow (f :(A)ring) p2 2))
                                (ring_mul (f :(A)ring) p1
                                (ring_pow (f :(A)ring) p2' 2)))
                               3))
                               (ring_mul (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1
                                  (ring_pow (f :(A)ring) p2' 2))
                                 (ring_pow (f :(A)ring)
                                  (ring_sub (f :(A)ring)
                                   (ring_mul (f :(A)ring) p1''
                                   (ring_pow (f :(A)ring) p2 2))
                                  (ring_mul (f :(A)ring) p1
                                  (ring_pow (f :(A)ring) p2' 2)))
                                 2))
                                (ring_add (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_neg (f :(A)ring)
                                  (ring_pow (f :(A)ring)
                                   (ring_sub (f :(A)ring)
                                    (ring_mul (f :(A)ring) p1''
                                    (ring_pow (f :(A)ring) p2 2))
                                   (ring_mul (f :(A)ring) p1
                                   (ring_pow (f :(A)ring) p2' 2)))
                                  3))
                                 (ring_mul (f :(A)ring)
                                  (ring_of_num (f :(A)ring) 2)
                                 (ring_mul (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1
                                  (ring_pow (f :(A)ring) p2' 2))
                                 (ring_pow (f :(A)ring)
                                  (ring_sub (f :(A)ring)
                                   (ring_mul (f :(A)ring) p1''
                                   (ring_pow (f :(A)ring) p2 2))
                                  (ring_mul (f :(A)ring) p1
                                  (ring_pow (f :(A)ring) p2' 2)))
                                 2))))
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1'''
                                  (ring_pow (f :(A)ring) p2 3))
                                 (ring_mul (f :(A)ring) p1'
                                 (ring_pow (f :(A)ring) p2' 3)))
                                2)))
                               (ring_sub (f :(A)ring)
                                (ring_mul (f :(A)ring) p1'''
                                (ring_pow (f :(A)ring) p2 3))
                               (ring_mul (f :(A)ring) p1'
                               (ring_pow (f :(A)ring) p2' 3)))),
                               ring_mul (f :(A)ring)
                               (ring_sub (f :(A)ring)
                                (ring_mul (f :(A)ring) p1''
                                (ring_pow (f :(A)ring) p2 2))
                               (ring_mul (f :(A)ring) p1
                               (ring_pow (f :(A)ring) p2' 2)))
                               (ring_mul (f :(A)ring) p2 p2')) [sufficient]
  proof
    let f be (A)ring;
    let a b p1 p1' p2 p1'' p1''' p2' be A;
    assume field f /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (p1 IN ring_carrier f /\ p1' IN ring_carrier f /\ p2 IN ring_carrier f) /\
    p1'' IN ring_carrier f /\
    p1''' IN ring_carrier f /\
    p2' IN ring_carrier f [hyp];
    now [branch]
      assume ~(p2 = ring_0 f) [hyp2];
      assume ~(p2' = ring_0 f) [hyp3];
      assume ring_mul f p1 (ring_pow f p2' 2) = ring_mul f p1'' (ring_pow f p2 2) /\
      ring_mul f p1' (ring_pow f p2' 3) = ring_mul f p1''' (ring_pow f p2 3) [hyp4];
      thus ring_add f
      (ring_mul f (ring_neg f (ring_of_num f 2))
      (ring_mul f (ring_of_num f 4) (ring_mul f p1 (ring_pow f p1' 2))))
      (ring_pow f
       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
       (ring_mul f a (ring_pow f p2 4)))
      2) IN
      ring_carrier f /\
      ring_add f
      (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f p1' 4))
      (ring_mul f
       (ring_sub f
        (ring_mul f (ring_of_num f 4) (ring_mul f p1 (ring_pow f p1' 2)))
       (ring_add f
        (ring_mul f (ring_neg f (ring_of_num f 2))
        (ring_mul f (ring_of_num f 4) (ring_mul f p1 (ring_pow f p1' 2))))
       (ring_pow f
        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
        (ring_mul f a (ring_pow f p2 4)))
       2)))
      (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
      (ring_mul f a (ring_pow f p2 4)))) IN
      ring_carrier f /\
      ring_mul f (ring_of_num f 2) (ring_mul f p1' p2) IN ring_carrier f
      proof
        ring_add f
        (ring_mul f (ring_neg f (ring_of_num f 2))
        (ring_mul f (ring_of_num f 4) (ring_mul f p1 (ring_pow f p1' 2))))
        (ring_pow f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
         (ring_mul f a (ring_pow f p2 4)))
        2) IN
        ring_carrier f [branch2] by RING_CARRIER_TAC, hyp, hyp2, hyp3, hyp4;
        ring_add f
        (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f p1' 4))
        (ring_mul f
         (ring_sub f
          (ring_mul f (ring_of_num f 4) (ring_mul f p1 (ring_pow f p1' 2)))
         (ring_add f
          (ring_mul f (ring_neg f (ring_of_num f 2))
          (ring_mul f (ring_of_num f 4) (ring_mul f p1 (ring_pow f p1' 2))))
         (ring_pow f
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
          (ring_mul f a (ring_pow f p2 4)))
         2)))
        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
        (ring_mul f a (ring_pow f p2 4)))) IN
        ring_carrier f [branch3] by RING_CARRIER_TAC, hyp, hyp2, hyp3, hyp4;
        ring_mul f (ring_of_num f 2) (ring_mul f p1' p2) IN ring_carrier f [branch4] by RING_CARRIER_TAC, hyp, hyp2, hyp3, hyp4;
      qed by REPEAT STRIP_TAC, hyp, hyp2, hyp3, hyp4, branch2, branch3, branch4;
    end;
    now [branch5]
      assume ~(p2 = ring_0 f) [hyp5];
      assume ~(p2' = ring_0 f) [hyp6];
      assume ~(ring_mul f p1 (ring_pow f p2' 2) = ring_mul f p1'' (ring_pow f p2 2) /\
        ring_mul f p1' (ring_pow f p2' 3) =
        ring_mul f p1''' (ring_pow f p2 3)) [hyp7];
      assume jacobian_eq f (jacobian_neg (f,a,b) (p1,p1',p2)) (p1'',p1''',p2') [hyp8];
      thus ring_1 f IN ring_carrier f /\
      ring_1 f IN ring_carrier f /\
      ring_0 f IN ring_carrier f
      proof
        ring_1 f IN ring_carrier f [branch6] by RING_CARRIER_TAC, hyp, hyp5, hyp6, hyp7, hyp8;
        ring_1 f IN ring_carrier f [branch7] by RING_CARRIER_TAC, hyp, hyp5, hyp6, hyp7, hyp8;
        ring_0 f IN ring_carrier f [branch8] by RING_CARRIER_TAC, hyp, hyp5, hyp6, hyp7, hyp8;
      qed by REPEAT STRIP_TAC, hyp, hyp5, hyp6, hyp7, hyp8, branch6, branch7, branch8;
    end;
    now [branch9]
      assume ~(p2 = ring_0 f) [hyp9];
      assume ~(p2' = ring_0 f) [hyp10];
      assume ~(ring_mul f p1 (ring_pow f p2' 2) = ring_mul f p1'' (ring_pow f p2 2) /\
        ring_mul f p1' (ring_pow f p2' 3) =
        ring_mul f p1''' (ring_pow f p2 3)) [hyp11];
      assume ~jacobian_eq f (jacobian_neg (f,a,b) (p1,p1',p2)) (p1'',p1''',p2') [hyp12];
      thus ring_add f
      (ring_sub f
       (ring_neg f
       (ring_pow f
        (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
        (ring_mul f p1 (ring_pow f p2' 2)))
       3))
      (ring_mul f (ring_of_num f 2)
      (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
      (ring_pow f
       (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
       (ring_mul f p1 (ring_pow f p2' 2)))
      2))))
      (ring_pow f
       (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
       (ring_mul f p1' (ring_pow f p2' 3)))
      2) IN
      ring_carrier f /\
      ring_add f
      (ring_mul f (ring_neg f (ring_mul f p1' (ring_pow f p2' 3)))
      (ring_pow f
       (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
       (ring_mul f p1 (ring_pow f p2' 2)))
      3))
      (ring_mul f
       (ring_sub f
        (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
        (ring_pow f
         (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
         (ring_mul f p1 (ring_pow f p2' 2)))
        2))
       (ring_add f
        (ring_sub f
         (ring_neg f
         (ring_pow f
          (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
          (ring_mul f p1 (ring_pow f p2' 2)))
         3))
        (ring_mul f (ring_of_num f 2)
        (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
        (ring_pow f
         (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
         (ring_mul f p1 (ring_pow f p2' 2)))
        2))))
       (ring_pow f
        (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
        (ring_mul f p1' (ring_pow f p2' 3)))
       2)))
      (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
      (ring_mul f p1' (ring_pow f p2' 3)))) IN
      ring_carrier f /\
      ring_mul f
      (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
      (ring_mul f p1 (ring_pow f p2' 2)))
      (ring_mul f p2 p2') IN
      ring_carrier f
      proof
        ring_add f
        (ring_sub f
         (ring_neg f
         (ring_pow f
          (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
          (ring_mul f p1 (ring_pow f p2' 2)))
         3))
        (ring_mul f (ring_of_num f 2)
        (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
        (ring_pow f
         (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
         (ring_mul f p1 (ring_pow f p2' 2)))
        2))))
        (ring_pow f
         (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
         (ring_mul f p1' (ring_pow f p2' 3)))
        2) IN
        ring_carrier f [branch10] by RING_CARRIER_TAC, hyp, hyp9, hyp10, hyp11, hyp12;
        ring_add f
        (ring_mul f (ring_neg f (ring_mul f p1' (ring_pow f p2' 3)))
        (ring_pow f
         (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
         (ring_mul f p1 (ring_pow f p2' 2)))
        3))
        (ring_mul f
         (ring_sub f
          (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
          (ring_pow f
           (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
           (ring_mul f p1 (ring_pow f p2' 2)))
          2))
         (ring_add f
          (ring_sub f
           (ring_neg f
           (ring_pow f
            (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
            (ring_mul f p1 (ring_pow f p2' 2)))
           3))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
          (ring_pow f
           (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
           (ring_mul f p1 (ring_pow f p2' 2)))
          2))))
         (ring_pow f
          (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
          (ring_mul f p1' (ring_pow f p2' 3)))
         2)))
        (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
        (ring_mul f p1' (ring_pow f p2' 3)))) IN
        ring_carrier f [branch11] by RING_CARRIER_TAC, hyp, hyp9, hyp10, hyp11, hyp12;
        ring_mul f
        (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
        (ring_mul f p1 (ring_pow f p2' 2)))
        (ring_mul f p2 p2') IN
        ring_carrier f [branch12] by RING_CARRIER_TAC, hyp, hyp9, hyp10, hyp11, hyp12;
      qed by REPEAT STRIP_TAC, hyp, hyp9, hyp10, hyp11, hyp12, branch10, branch11, branch12;
    end;
  qed by REPEAT
    (then_ COND_CASES_TAC
       (ASM_REWRITE_TAC
          [jacobian_add; jacobian_point; jacobian_eq; LET_DEF; LET_END_DEF])), hyp, branch, branch5, branch9;
qed by REWRITE_TAC
  [FORALL_PAIR_THM;
  jacobian_add;
  jacobian_point;
  jacobian_0;
  jacobian_eq;
  LET_DEF;
  LET_END_DEF], sufficient;
|miz}));;

let JACOBIAN_CURVE_ADD = Miz3_inline.prove
 (`!(f:A ring) a b p q.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_curve (f,a,b) p /\ jacobian_curve (f,a,b) q
        ==> jacobian_curve (f,a,b) (jacobian_add (f,a,b) p q)`,
  ("@binding:EC/jacobian.ml:257:4:JACOBIAN_CURVE_ADD:0", {miz|!(f:(A)ring) a b p q. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
jacobian_curve (f,a,b) p /\
jacobian_curve (f,a,b) q
==> jacobian_curve (f,a,b) (jacobian_add (f,a,b) p q))
proof
  forall (f :(A)ring) a b p1 p1' p2 p1'' p1''' p2'.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      (p1 IN ring_carrier (f :(A)ring) /\
       p1' IN ring_carrier (f :(A)ring) /\
       p2 IN ring_carrier (f :(A)ring) /\
       ring_pow (f :(A)ring) p1' 2 =
       ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
       (ring_add (f :(A)ring)
        (ring_mul (f :(A)ring) a
        (ring_mul (f :(A)ring) p1 (ring_pow (f :(A)ring) p2 4)))
       (ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 6)))) /\
      p1'' IN ring_carrier (f :(A)ring) /\
      p1''' IN ring_carrier (f :(A)ring) /\
      p2' IN ring_carrier (f :(A)ring) /\
      ring_pow (f :(A)ring) p1''' 2 =
      ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1'' 3)
      (ring_add (f :(A)ring)
       (ring_mul (f :(A)ring) a
       (ring_mul (f :(A)ring) p1'' (ring_pow (f :(A)ring) p2' 4)))
      (ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2' 6)))
      ==> jacobian_curve ((f :(A)ring),a,b)
          (if p2 = ring_0 (f :(A)ring)
           then p1'',p1''',p2'
           else if p2' = ring_0 (f :(A)ring)
                then p1,p1',p2
                else if (p2 = ring_0 (f :(A)ring) <=>
                         p2' = ring_0 (f :(A)ring)) /\
                        ring_mul (f :(A)ring) p1
                        (ring_pow (f :(A)ring) p2' 2) =
                        ring_mul (f :(A)ring) p1''
                        (ring_pow (f :(A)ring) p2 2) /\
                        ring_mul (f :(A)ring) p1'
                        (ring_pow (f :(A)ring) p2' 3) =
                        ring_mul (f :(A)ring) p1'''
                        (ring_pow (f :(A)ring) p2 3)
                     then ring_add (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_neg (f :(A)ring)
                           (ring_of_num (f :(A)ring) 2))
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 4)
                          (ring_mul (f :(A)ring) p1
                          (ring_pow (f :(A)ring) p1' 2))))
                          (ring_pow (f :(A)ring)
                           (ring_add (f :(A)ring)
                            (ring_mul (f :(A)ring)
                             (ring_of_num (f :(A)ring) 3)
                            (ring_pow (f :(A)ring) p1 2))
                           (ring_mul (f :(A)ring) a
                           (ring_pow (f :(A)ring) p2 4)))
                          2),
                          ring_add (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_neg (f :(A)ring)
                           (ring_of_num (f :(A)ring) 8))
                          (ring_pow (f :(A)ring) p1' 4))
                          (ring_mul (f :(A)ring)
                           (ring_sub (f :(A)ring)
                            (ring_mul (f :(A)ring)
                             (ring_of_num (f :(A)ring) 4)
                            (ring_mul (f :(A)ring) p1
                            (ring_pow (f :(A)ring) p1' 2)))
                           (ring_add (f :(A)ring)
                            (ring_mul (f :(A)ring)
                             (ring_neg (f :(A)ring)
                             (ring_of_num (f :(A)ring) 2))
                            (ring_mul (f :(A)ring)
                             (ring_of_num (f :(A)ring) 4)
                            (ring_mul (f :(A)ring) p1
                            (ring_pow (f :(A)ring) p1' 2))))
                           (ring_pow (f :(A)ring)
                            (ring_add (f :(A)ring)
                             (ring_mul (f :(A)ring)
                              (ring_of_num (f :(A)ring) 3)
                             (ring_pow (f :(A)ring) p1 2))
                            (ring_mul (f :(A)ring) a
                            (ring_pow (f :(A)ring) p2 4)))
                           2)))
                          (ring_add (f :(A)ring)
                           (ring_mul (f :(A)ring)
                            (ring_of_num (f :(A)ring) 3)
                           (ring_pow (f :(A)ring) p1 2))
                          (ring_mul (f :(A)ring) a
                          (ring_pow (f :(A)ring) p2 4)))),
                          ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                          (ring_mul (f :(A)ring) p1' p2)
                     else if jacobian_eq (f :(A)ring)
                             (jacobian_neg ((f :(A)ring),a,b)
                             (p1,p1',p2))
                             (p1'',p1''',p2')
                          then ring_1 (f :(A)ring),
                               ring_1 (f :(A)ring),
                               ring_0 (f :(A)ring)
                          else ring_add (f :(A)ring)
                               (ring_sub (f :(A)ring)
                                (ring_neg (f :(A)ring)
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1''
                                  (ring_pow (f :(A)ring) p2 2))
                                 (ring_mul (f :(A)ring) p1
                                 (ring_pow (f :(A)ring) p2' 2)))
                                3))
                               (ring_mul (f :(A)ring)
                                (ring_of_num (f :(A)ring) 2)
                               (ring_mul (f :(A)ring)
                                (ring_mul (f :(A)ring) p1
                                (ring_pow (f :(A)ring) p2' 2))
                               (ring_pow (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring) p1''
                                 (ring_pow (f :(A)ring) p2 2))
                                (ring_mul (f :(A)ring) p1
                                (ring_pow (f :(A)ring) p2' 2)))
                               2))))
                               (ring_pow (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring) p1'''
                                 (ring_pow (f :(A)ring) p2 3))
                                (ring_mul (f :(A)ring) p1'
                                (ring_pow (f :(A)ring) p2' 3)))
                               2),
                               ring_add (f :(A)ring)
                               (ring_mul (f :(A)ring)
                                (ring_neg (f :(A)ring)
                                (ring_mul (f :(A)ring) p1'
                                (ring_pow (f :(A)ring) p2' 3)))
                               (ring_pow (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring) p1''
                                 (ring_pow (f :(A)ring) p2 2))
                                (ring_mul (f :(A)ring) p1
                                (ring_pow (f :(A)ring) p2' 2)))
                               3))
                               (ring_mul (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1
                                  (ring_pow (f :(A)ring) p2' 2))
                                 (ring_pow (f :(A)ring)
                                  (ring_sub (f :(A)ring)
                                   (ring_mul (f :(A)ring) p1''
                                   (ring_pow (f :(A)ring) p2 2))
                                  (ring_mul (f :(A)ring) p1
                                  (ring_pow (f :(A)ring) p2' 2)))
                                 2))
                                (ring_add (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_neg (f :(A)ring)
                                  (ring_pow (f :(A)ring)
                                   (ring_sub (f :(A)ring)
                                    (ring_mul (f :(A)ring) p1''
                                    (ring_pow (f :(A)ring) p2 2))
                                   (ring_mul (f :(A)ring) p1
                                   (ring_pow (f :(A)ring) p2' 2)))
                                  3))
                                 (ring_mul (f :(A)ring)
                                  (ring_of_num (f :(A)ring) 2)
                                 (ring_mul (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1
                                  (ring_pow (f :(A)ring) p2' 2))
                                 (ring_pow (f :(A)ring)
                                  (ring_sub (f :(A)ring)
                                   (ring_mul (f :(A)ring) p1''
                                   (ring_pow (f :(A)ring) p2 2))
                                  (ring_mul (f :(A)ring) p1
                                  (ring_pow (f :(A)ring) p2' 2)))
                                 2))))
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1'''
                                  (ring_pow (f :(A)ring) p2 3))
                                 (ring_mul (f :(A)ring) p1'
                                 (ring_pow (f :(A)ring) p2' 3)))
                                2)))
                               (ring_sub (f :(A)ring)
                                (ring_mul (f :(A)ring) p1'''
                                (ring_pow (f :(A)ring) p2 3))
                               (ring_mul (f :(A)ring) p1'
                               (ring_pow (f :(A)ring) p2' 3)))),
                               ring_mul (f :(A)ring)
                               (ring_sub (f :(A)ring)
                                (ring_mul (f :(A)ring) p1''
                                (ring_pow (f :(A)ring) p2 2))
                               (ring_mul (f :(A)ring) p1
                               (ring_pow (f :(A)ring) p2' 2)))
                               (ring_mul (f :(A)ring) p2 p2')) [sufficient]
  proof
    let f be (A)ring;
    let a b p1 p1' p2 p1'' p1''' p2' be A;
    assume field f /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (p1 IN ring_carrier f /\
     p1' IN ring_carrier f /\
     p2 IN ring_carrier f /\
     ring_pow f p1' 2 =
     ring_add f (ring_pow f p1 3)
     (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
     (ring_mul f b (ring_pow f p2 6)))) /\
    p1'' IN ring_carrier f /\
    p1''' IN ring_carrier f /\
    p2' IN ring_carrier f /\
    ring_pow f p1''' 2 =
    ring_add f (ring_pow f p1'' 3)
    (ring_add f (ring_mul f a (ring_mul f p1'' (ring_pow f p2' 4)))
    (ring_mul f b (ring_pow f p2' 6))) [hyp];
    field f [part] by MESON_TAC, hyp;
    a IN ring_carrier f [part2] by MESON_TAC, hyp;
    b IN ring_carrier f [part3] by MESON_TAC, hyp;
    p1 IN ring_carrier f [part4] by MESON_TAC, hyp;
    p1' IN ring_carrier f [part5] by MESON_TAC, hyp;
    p2 IN ring_carrier f [part6] by MESON_TAC, hyp;
    ring_pow f p1' 2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
    (ring_mul f b (ring_pow f p2 6))) [part7] by MESON_TAC, hyp;
    p1'' IN ring_carrier f [part8] by MESON_TAC, hyp;
    p1''' IN ring_carrier f [part9] by MESON_TAC, hyp;
    p2' IN ring_carrier f [part10] by MESON_TAC, hyp;
    ring_pow f p1''' 2 =
    ring_add f (ring_pow f p1'' 3)
    (ring_add f (ring_mul f a (ring_mul f p1'' (ring_pow f p2' 4)))
    (ring_mul f b (ring_pow f p2' 6))) [part11] by MESON_TAC, hyp;
    now [branch]
      assume ~(p2 = ring_0 f) [hyp2];
      assume ~(p2' = ring_0 f) [hyp3];
      assume ring_mul f p1 (ring_pow f p2' 2) = ring_mul f p1'' (ring_pow f p2 2) /\
      ring_mul f p1' (ring_pow f p2' 3) = ring_mul f p1''' (ring_pow f p2 3) [hyp4];
      thus ring_add f
      (ring_mul f (ring_neg f (ring_of_num f 2))
      (ring_mul f (ring_of_num f 4)
      (ring_mul f p1
      (ring_add f (ring_pow f p1 3)
      (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
      (ring_mul f b (ring_pow f p2 6)))))))
      (ring_pow f
       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
       (ring_mul f a (ring_pow f p2 4)))
      2) IN
      ring_carrier f /\
      ring_add f
      (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f p1' 4))
      (ring_mul f
       (ring_sub f
        (ring_mul f (ring_of_num f 4)
        (ring_mul f p1
        (ring_add f (ring_pow f p1 3)
        (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
        (ring_mul f b (ring_pow f p2 6))))))
       (ring_add f
        (ring_mul f (ring_neg f (ring_of_num f 2))
        (ring_mul f (ring_of_num f 4)
        (ring_mul f p1
        (ring_add f (ring_pow f p1 3)
        (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
        (ring_mul f b (ring_pow f p2 6)))))))
       (ring_pow f
        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
        (ring_mul f a (ring_pow f p2 4)))
       2)))
      (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
      (ring_mul f a (ring_pow f p2 4)))) IN
      ring_carrier f /\
      ring_mul f (ring_of_num f 2) (ring_mul f p1' p2) IN ring_carrier f /\
      ring_pow f
      (ring_add f
       (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f p1' 4))
      (ring_mul f
       (ring_sub f
        (ring_mul f (ring_of_num f 4)
        (ring_mul f p1
        (ring_add f (ring_pow f p1 3)
        (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
        (ring_mul f b (ring_pow f p2 6))))))
       (ring_add f
        (ring_mul f (ring_neg f (ring_of_num f 2))
        (ring_mul f (ring_of_num f 4)
        (ring_mul f p1
        (ring_add f (ring_pow f p1 3)
        (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
        (ring_mul f b (ring_pow f p2 6)))))))
       (ring_pow f
        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
        (ring_mul f a (ring_pow f p2 4)))
       2)))
      (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
      (ring_mul f a (ring_pow f p2 4)))))
      2 =
      ring_add f
      (ring_pow f
       (ring_add f
        (ring_mul f (ring_neg f (ring_of_num f 2))
        (ring_mul f (ring_of_num f 4)
        (ring_mul f p1
        (ring_add f (ring_pow f p1 3)
        (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
        (ring_mul f b (ring_pow f p2 6)))))))
       (ring_pow f
        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
        (ring_mul f a (ring_pow f p2 4)))
       2))
      3)
      (ring_add f
       (ring_mul f a
       (ring_mul f
        (ring_add f
         (ring_mul f (ring_neg f (ring_of_num f 2))
         (ring_mul f (ring_of_num f 4)
         (ring_mul f p1
         (ring_add f (ring_pow f p1 3)
         (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
         (ring_mul f b (ring_pow f p2 6)))))))
        (ring_pow f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
         (ring_mul f a (ring_pow f p2 4)))
        2))
       (ring_pow f (ring_mul f (ring_of_num f 2) (ring_mul f p1' p2)) 4)))
      (ring_mul f b
      (ring_pow f (ring_mul f (ring_of_num f 2) (ring_mul f p1' p2)) 6)))
      proof
        ring_add f
        (ring_mul f (ring_neg f (ring_of_num f 2))
        (ring_mul f (ring_of_num f 4)
        (ring_mul f p1
        (ring_add f (ring_pow f p1 3)
        (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
        (ring_mul f b (ring_pow f p2 6)))))))
        (ring_pow f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
         (ring_mul f a (ring_pow f p2 4)))
        2) IN
        ring_carrier f [branch2] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp2, hyp3, hyp4;
        ring_add f
        (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f p1' 4))
        (ring_mul f
         (ring_sub f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f p1
          (ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
          (ring_mul f b (ring_pow f p2 6))))))
         (ring_add f
          (ring_mul f (ring_neg f (ring_of_num f 2))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f p1
          (ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
          (ring_mul f b (ring_pow f p2 6)))))))
         (ring_pow f
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
          (ring_mul f a (ring_pow f p2 4)))
         2)))
        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
        (ring_mul f a (ring_pow f p2 4)))) IN
        ring_carrier f [branch3] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp2, hyp3, hyp4;
        ring_mul f (ring_of_num f 2) (ring_mul f p1' p2) IN ring_carrier f [branch4] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp2, hyp3, hyp4;
        ring_pow f
        (ring_add f
         (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f p1' 4))
        (ring_mul f
         (ring_sub f
          (ring_mul f (ring_of_num f 4)
          (ring_mul f p1
          (ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
          (ring_mul f b (ring_pow f p2 6))))))
         (ring_add f
          (ring_mul f (ring_neg f (ring_of_num f 2))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f p1
          (ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
          (ring_mul f b (ring_pow f p2 6)))))))
         (ring_pow f
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
          (ring_mul f a (ring_pow f p2 4)))
         2)))
        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
        (ring_mul f a (ring_pow f p2 4)))))
        2 =
        ring_add f
        (ring_pow f
         (ring_add f
          (ring_mul f (ring_neg f (ring_of_num f 2))
          (ring_mul f (ring_of_num f 4)
          (ring_mul f p1
          (ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
          (ring_mul f b (ring_pow f p2 6)))))))
         (ring_pow f
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
          (ring_mul f a (ring_pow f p2 4)))
         2))
        3)
        (ring_add f
         (ring_mul f a
         (ring_mul f
          (ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 2))
           (ring_mul f (ring_of_num f 4)
           (ring_mul f p1
           (ring_add f (ring_pow f p1 3)
           (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
           (ring_mul f b (ring_pow f p2 6)))))))
          (ring_pow f
           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
           (ring_mul f a (ring_pow f p2 4)))
          2))
         (ring_pow f (ring_mul f (ring_of_num f 2) (ring_mul f p1' p2)) 4)))
        (ring_mul f b
        (ring_pow f (ring_mul f (ring_of_num f 2) (ring_mul f p1' p2)) 6))) [branch5]
        proof
          ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
          (ring_mul f b (ring_pow f p2 6))) =
          ring_pow f p1' 2
          ==> ring_add f (ring_pow f p1'' 3)
              (ring_add f (ring_mul f a (ring_mul f p1'' (ring_pow f p2' 4)))
              (ring_mul f b (ring_pow f p2' 6))) =
              ring_pow f p1''' 2
          ==> ring_pow f
              (ring_add f
               (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f p1' 4))
              (ring_mul f
               (ring_sub f
                (ring_mul f (ring_of_num f 4)
                (ring_mul f p1
                (ring_add f (ring_pow f p1 3)
                (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
                (ring_mul f b (ring_pow f p2 6))))))
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 2))
                (ring_mul f (ring_of_num f 4)
                (ring_mul f p1
                (ring_add f (ring_pow f p1 3)
                (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
                (ring_mul f b (ring_pow f p2 6)))))))
               (ring_pow f
                (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
                (ring_mul f a (ring_pow f p2 4)))
               2)))
              (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
              (ring_mul f a (ring_pow f p2 4)))))
              2 =
              ring_add f
              (ring_pow f
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 2))
                (ring_mul f (ring_of_num f 4)
                (ring_mul f p1
                (ring_add f (ring_pow f p1 3)
                (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
                (ring_mul f b (ring_pow f p2 6)))))))
               (ring_pow f
                (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
                (ring_mul f a (ring_pow f p2 4)))
               2))
              3)
              (ring_add f
               (ring_mul f a
               (ring_mul f
                (ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2))
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f p1
                 (ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
                 (ring_mul f b (ring_pow f p2 6)))))))
                (ring_pow f
                 (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
                 (ring_mul f a (ring_pow f p2 4)))
                2))
               (ring_pow f (ring_mul f (ring_of_num f 2) (ring_mul f p1' p2)) 4)))
              (ring_mul f b
              (ring_pow f (ring_mul f (ring_of_num f 2) (ring_mul f p1' p2)) 6))) [sufficient2] by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]), part, part2, part3, part4, part5, part6, part8, part9, part10, hyp2, hyp3, hyp4;
        qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC SYM)), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp2, hyp3, hyp4, sufficient2;
      qed by REPEAT STRIP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp2, hyp3, hyp4, branch2, branch3, branch4, branch5;
    end;
    now [branch6]
      assume ~(p2 = ring_0 f) [hyp5];
      assume ~(p2' = ring_0 f) [hyp6];
      assume ~(ring_mul f p1 (ring_pow f p2' 2) = ring_mul f p1'' (ring_pow f p2 2) /\
        ring_mul f p1' (ring_pow f p2' 3) =
        ring_mul f p1''' (ring_pow f p2 3)) [hyp7];
      assume jacobian_eq f (jacobian_neg (f,a,b) (p1,p1',p2)) (p1'',p1''',p2') [hyp8];
      thus ring_1 f IN ring_carrier f /\
      ring_1 f IN ring_carrier f /\
      ring_0 f IN ring_carrier f /\
      ring_pow f (ring_1 f) 2 =
      ring_add f (ring_pow f (ring_1 f) 3)
      (ring_add f
       (ring_mul f a (ring_mul f (ring_1 f) (ring_pow f (ring_0 f) 4)))
      (ring_mul f b (ring_pow f (ring_0 f) 6)))
      proof
        ring_1 f IN ring_carrier f [branch7] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp5, hyp6, hyp7, hyp8;
        ring_1 f IN ring_carrier f [branch8] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp5, hyp6, hyp7, hyp8;
        ring_0 f IN ring_carrier f [branch9] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp5, hyp6, hyp7, hyp8;
        ring_pow f (ring_1 f) 2 =
        ring_add f (ring_pow f (ring_1 f) 3)
        (ring_add f
         (ring_mul f a (ring_mul f (ring_1 f) (ring_pow f (ring_0 f) 4)))
        (ring_mul f b (ring_pow f (ring_0 f) 6))) [branch10]
        proof
          ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
          (ring_mul f b (ring_pow f p2 6))) =
          ring_pow f p1' 2
          ==> ring_add f (ring_pow f p1'' 3)
              (ring_add f (ring_mul f a (ring_mul f p1'' (ring_pow f p2' 4)))
              (ring_mul f b (ring_pow f p2' 6))) =
              ring_pow f p1''' 2
          ==> ring_pow f (ring_1 f) 2 =
              ring_add f (ring_pow f (ring_1 f) 3)
              (ring_add f
               (ring_mul f a (ring_mul f (ring_1 f) (ring_pow f (ring_0 f) 4)))
              (ring_mul f b (ring_pow f (ring_0 f) 6))) [sufficient3] by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]), part, part2, part3, part4, part5, part6, part8, part9, part10, hyp5, hyp6, hyp7, hyp8;
        qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC SYM)), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp5, hyp6, hyp7, hyp8, sufficient3;
      qed by REPEAT STRIP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp5, hyp6, hyp7, hyp8, branch7, branch8, branch9, branch10;
    end;
    now [branch11]
      assume ~(p2 = ring_0 f) [hyp9];
      assume ~(p2' = ring_0 f) [hyp10];
      assume ~(ring_mul f p1 (ring_pow f p2' 2) = ring_mul f p1'' (ring_pow f p2 2) /\
        ring_mul f p1' (ring_pow f p2' 3) =
        ring_mul f p1''' (ring_pow f p2 3)) [hyp11];
      assume ~jacobian_eq f (jacobian_neg (f,a,b) (p1,p1',p2)) (p1'',p1''',p2') [hyp12];
      thus ring_add f
      (ring_sub f
       (ring_neg f
       (ring_pow f
        (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
        (ring_mul f p1 (ring_pow f p2' 2)))
       3))
      (ring_mul f (ring_of_num f 2)
      (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
      (ring_pow f
       (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
       (ring_mul f p1 (ring_pow f p2' 2)))
      2))))
      (ring_pow f
       (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
       (ring_mul f p1' (ring_pow f p2' 3)))
      2) IN
      ring_carrier f /\
      ring_add f
      (ring_mul f (ring_neg f (ring_mul f p1' (ring_pow f p2' 3)))
      (ring_pow f
       (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
       (ring_mul f p1 (ring_pow f p2' 2)))
      3))
      (ring_mul f
       (ring_sub f
        (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
        (ring_pow f
         (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
         (ring_mul f p1 (ring_pow f p2' 2)))
        2))
       (ring_add f
        (ring_sub f
         (ring_neg f
         (ring_pow f
          (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
          (ring_mul f p1 (ring_pow f p2' 2)))
         3))
        (ring_mul f (ring_of_num f 2)
        (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
        (ring_pow f
         (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
         (ring_mul f p1 (ring_pow f p2' 2)))
        2))))
       (ring_pow f
        (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
        (ring_mul f p1' (ring_pow f p2' 3)))
       2)))
      (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
      (ring_mul f p1' (ring_pow f p2' 3)))) IN
      ring_carrier f /\
      ring_mul f
      (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
      (ring_mul f p1 (ring_pow f p2' 2)))
      (ring_mul f p2 p2') IN
      ring_carrier f /\
      ring_pow f
      (ring_add f
       (ring_mul f (ring_neg f (ring_mul f p1' (ring_pow f p2' 3)))
       (ring_pow f
        (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
        (ring_mul f p1 (ring_pow f p2' 2)))
       3))
      (ring_mul f
       (ring_sub f
        (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
        (ring_pow f
         (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
         (ring_mul f p1 (ring_pow f p2' 2)))
        2))
       (ring_add f
        (ring_sub f
         (ring_neg f
         (ring_pow f
          (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
          (ring_mul f p1 (ring_pow f p2' 2)))
         3))
        (ring_mul f (ring_of_num f 2)
        (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
        (ring_pow f
         (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
         (ring_mul f p1 (ring_pow f p2' 2)))
        2))))
       (ring_pow f
        (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
        (ring_mul f p1' (ring_pow f p2' 3)))
       2)))
      (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
      (ring_mul f p1' (ring_pow f p2' 3)))))
      2 =
      ring_add f
      (ring_pow f
       (ring_add f
        (ring_sub f
         (ring_neg f
         (ring_pow f
          (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
          (ring_mul f p1 (ring_pow f p2' 2)))
         3))
        (ring_mul f (ring_of_num f 2)
        (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
        (ring_pow f
         (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
         (ring_mul f p1 (ring_pow f p2' 2)))
        2))))
       (ring_pow f
        (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
        (ring_mul f p1' (ring_pow f p2' 3)))
       2))
      3)
      (ring_add f
       (ring_mul f a
       (ring_mul f
        (ring_add f
         (ring_sub f
          (ring_neg f
          (ring_pow f
           (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
           (ring_mul f p1 (ring_pow f p2' 2)))
          3))
         (ring_mul f (ring_of_num f 2)
         (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
         (ring_pow f
          (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
          (ring_mul f p1 (ring_pow f p2' 2)))
         2))))
        (ring_pow f
         (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
         (ring_mul f p1' (ring_pow f p2' 3)))
        2))
       (ring_pow f
        (ring_mul f
         (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
         (ring_mul f p1 (ring_pow f p2' 2)))
        (ring_mul f p2 p2'))
       4)))
      (ring_mul f b
      (ring_pow f
       (ring_mul f
        (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
        (ring_mul f p1 (ring_pow f p2' 2)))
       (ring_mul f p2 p2'))
      6)))
      proof
        ring_add f
        (ring_sub f
         (ring_neg f
         (ring_pow f
          (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
          (ring_mul f p1 (ring_pow f p2' 2)))
         3))
        (ring_mul f (ring_of_num f 2)
        (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
        (ring_pow f
         (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
         (ring_mul f p1 (ring_pow f p2' 2)))
        2))))
        (ring_pow f
         (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
         (ring_mul f p1' (ring_pow f p2' 3)))
        2) IN
        ring_carrier f [branch12] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp9, hyp10, hyp11, hyp12;
        ring_add f
        (ring_mul f (ring_neg f (ring_mul f p1' (ring_pow f p2' 3)))
        (ring_pow f
         (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
         (ring_mul f p1 (ring_pow f p2' 2)))
        3))
        (ring_mul f
         (ring_sub f
          (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
          (ring_pow f
           (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
           (ring_mul f p1 (ring_pow f p2' 2)))
          2))
         (ring_add f
          (ring_sub f
           (ring_neg f
           (ring_pow f
            (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
            (ring_mul f p1 (ring_pow f p2' 2)))
           3))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
          (ring_pow f
           (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
           (ring_mul f p1 (ring_pow f p2' 2)))
          2))))
         (ring_pow f
          (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
          (ring_mul f p1' (ring_pow f p2' 3)))
         2)))
        (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
        (ring_mul f p1' (ring_pow f p2' 3)))) IN
        ring_carrier f [branch13] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp9, hyp10, hyp11, hyp12;
        ring_mul f
        (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
        (ring_mul f p1 (ring_pow f p2' 2)))
        (ring_mul f p2 p2') IN
        ring_carrier f [branch14] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp9, hyp10, hyp11, hyp12;
        ring_pow f
        (ring_add f
         (ring_mul f (ring_neg f (ring_mul f p1' (ring_pow f p2' 3)))
         (ring_pow f
          (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
          (ring_mul f p1 (ring_pow f p2' 2)))
         3))
        (ring_mul f
         (ring_sub f
          (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
          (ring_pow f
           (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
           (ring_mul f p1 (ring_pow f p2' 2)))
          2))
         (ring_add f
          (ring_sub f
           (ring_neg f
           (ring_pow f
            (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
            (ring_mul f p1 (ring_pow f p2' 2)))
           3))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
          (ring_pow f
           (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
           (ring_mul f p1 (ring_pow f p2' 2)))
          2))))
         (ring_pow f
          (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
          (ring_mul f p1' (ring_pow f p2' 3)))
         2)))
        (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
        (ring_mul f p1' (ring_pow f p2' 3)))))
        2 =
        ring_add f
        (ring_pow f
         (ring_add f
          (ring_sub f
           (ring_neg f
           (ring_pow f
            (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
            (ring_mul f p1 (ring_pow f p2' 2)))
           3))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
          (ring_pow f
           (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
           (ring_mul f p1 (ring_pow f p2' 2)))
          2))))
         (ring_pow f
          (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
          (ring_mul f p1' (ring_pow f p2' 3)))
         2))
        3)
        (ring_add f
         (ring_mul f a
         (ring_mul f
          (ring_add f
           (ring_sub f
            (ring_neg f
            (ring_pow f
             (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
             (ring_mul f p1 (ring_pow f p2' 2)))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
           (ring_pow f
            (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
            (ring_mul f p1 (ring_pow f p2' 2)))
           2))))
          (ring_pow f
           (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
           (ring_mul f p1' (ring_pow f p2' 3)))
          2))
         (ring_pow f
          (ring_mul f
           (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
           (ring_mul f p1 (ring_pow f p2' 2)))
          (ring_mul f p2 p2'))
         4)))
        (ring_mul f b
        (ring_pow f
         (ring_mul f
          (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
          (ring_mul f p1 (ring_pow f p2' 2)))
         (ring_mul f p2 p2'))
        6))) [branch15]
        proof
          ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 4)))
          (ring_mul f b (ring_pow f p2 6))) =
          ring_pow f p1' 2
          ==> ring_add f (ring_pow f p1'' 3)
              (ring_add f (ring_mul f a (ring_mul f p1'' (ring_pow f p2' 4)))
              (ring_mul f b (ring_pow f p2' 6))) =
              ring_pow f p1''' 2
          ==> ring_pow f
              (ring_add f
               (ring_mul f (ring_neg f (ring_mul f p1' (ring_pow f p2' 3)))
               (ring_pow f
                (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
                (ring_mul f p1 (ring_pow f p2' 2)))
               3))
              (ring_mul f
               (ring_sub f
                (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
                (ring_pow f
                 (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
                 (ring_mul f p1 (ring_pow f p2' 2)))
                2))
               (ring_add f
                (ring_sub f
                 (ring_neg f
                 (ring_pow f
                  (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
                  (ring_mul f p1 (ring_pow f p2' 2)))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
                (ring_pow f
                 (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
                 (ring_mul f p1 (ring_pow f p2' 2)))
                2))))
               (ring_pow f
                (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
                (ring_mul f p1' (ring_pow f p2' 3)))
               2)))
              (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
              (ring_mul f p1' (ring_pow f p2' 3)))))
              2 =
              ring_add f
              (ring_pow f
               (ring_add f
                (ring_sub f
                 (ring_neg f
                 (ring_pow f
                  (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
                  (ring_mul f p1 (ring_pow f p2' 2)))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
                (ring_pow f
                 (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
                 (ring_mul f p1 (ring_pow f p2' 2)))
                2))))
               (ring_pow f
                (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
                (ring_mul f p1' (ring_pow f p2' 3)))
               2))
              3)
              (ring_add f
               (ring_mul f a
               (ring_mul f
                (ring_add f
                 (ring_sub f
                  (ring_neg f
                  (ring_pow f
                   (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
                   (ring_mul f p1 (ring_pow f p2' 2)))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f p1 (ring_pow f p2' 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
                  (ring_mul f p1 (ring_pow f p2' 2)))
                 2))))
                (ring_pow f
                 (ring_sub f (ring_mul f p1''' (ring_pow f p2 3))
                 (ring_mul f p1' (ring_pow f p2' 3)))
                2))
               (ring_pow f
                (ring_mul f
                 (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
                 (ring_mul f p1 (ring_pow f p2' 2)))
                (ring_mul f p2 p2'))
               4)))
              (ring_mul f b
              (ring_pow f
               (ring_mul f
                (ring_sub f (ring_mul f p1'' (ring_pow f p2 2))
                (ring_mul f p1 (ring_pow f p2' 2)))
               (ring_mul f p2 p2'))
              6))) [sufficient4] by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]), part, part2, part3, part4, part5, part6, part8, part9, part10, hyp9, hyp10, hyp11, hyp12;
        qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC SYM)), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp9, hyp10, hyp11, hyp12, sufficient4;
      qed by REPEAT STRIP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp9, hyp10, hyp11, hyp12, branch12, branch13, branch14, branch15;
    end;
  qed by REPEAT
    (then_ COND_CASES_TAC
       (ASM_REWRITE_TAC
          [jacobian_add; jacobian_curve; jacobian_eq; LET_DEF; LET_END_DEF])), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, branch, branch6, branch11;
qed by REWRITE_TAC
  [FORALL_PAIR_THM;
  jacobian_add;
  jacobian_curve;
  jacobian_0;
  jacobian_eq;
  LET_DEF;
  LET_END_DEF], sufficient;
|miz}));;

let WEIERSTRASS_OF_JACOBIAN_ADD = Miz3_inline.prove
 (`!(f:A ring) a b p q.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_point f p /\ jacobian_point f q
        ==> weierstrass_of_jacobian f (jacobian_add (f,a,b) p q) =
            weierstrass_add (f,a,b)
             (weierstrass_of_jacobian f p)
             (weierstrass_of_jacobian f q)`,
  ("@binding:EC/jacobian.ml:273:4:WEIERSTRASS_OF_JACOBIAN_ADD:0", {miz|!(f :(A)ring) a b p q.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    ~(ring_char (f :(A)ring) = 3) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    jacobian_point (f :(A)ring) p /\
    jacobian_point (f :(A)ring) q
    ==> weierstrass_of_jacobian (f :(A)ring)
        (jacobian_add ((f :(A)ring),a,b) p q) =
        weierstrass_add ((f :(A)ring),a,b)
        (weierstrass_of_jacobian (f :(A)ring) p)
        (weierstrass_of_jacobian (f :(A)ring) q) [1]
proof
  !a b x1 y1 z1 x2 y2 z2 (f :(A)ring).
      field (f :(A)ring) /\
      ~num_divides (ring_char (f :(A)ring)) 2 /\
      ~num_divides (ring_char (f :(A)ring)) 3 /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      (x1 IN ring_carrier (f :(A)ring) /\
       y1 IN ring_carrier (f :(A)ring) /\
       z1 IN ring_carrier (f :(A)ring)) /\
      x2 IN ring_carrier (f :(A)ring) /\
      y2 IN ring_carrier (f :(A)ring) /\
      z2 IN ring_carrier (f :(A)ring)
      ==> weierstrass_of_jacobian (f :(A)ring)
          (jacobian_add ((f :(A)ring),a,b) (x1,y1,z1) (x2,y2,z2)) =
          weierstrass_add ((f :(A)ring),a,b)
          (weierstrass_of_jacobian (f :(A)ring) (x1,y1,z1))
          (weierstrass_of_jacobian (f :(A)ring) (x2,y2,z2)) [2]
  proof
    let a b x1 y1 z1 x2 y2 z2 be A;
    let f be (A)ring;
    z2 IN ring_carrier f
    ==> y2 IN ring_carrier f
    ==> x2 IN ring_carrier f
    ==> z1 IN ring_carrier f
    ==> y1 IN ring_carrier f
    ==> x1 IN ring_carrier f
    ==> b IN ring_carrier f
    ==> a IN ring_carrier f
    ==> ~num_divides (ring_char f) 3
    ==> ~num_divides (ring_char f) 2
    ==> field f
    ==> weierstrass_of_jacobian f (jacobian_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) =
    weierstrass_add (f,a,b) (weierstrass_of_jacobian f (x1,y1,z1))
    (weierstrass_of_jacobian f (x2,y2,z2)) [3]
    proof
      assume z2 IN ring_carrier f [4];
      assume y2 IN ring_carrier f [5];
      assume x2 IN ring_carrier f [6];
      assume z1 IN ring_carrier f [7];
      assume y1 IN ring_carrier f [8];
      assume x1 IN ring_carrier f [9];
      assume b IN ring_carrier f [10];
      assume a IN ring_carrier f [11];
      assume ~num_divides (ring_char f) 3 [12];
      assume ~num_divides (ring_char f) 2 [13];
      assume field f [14];
      z2 = ring_0 f
      ==> z1 = ring_0 f
      ==> weierstrass_of_jacobian f
          (if z1 = ring_0 f
           then x2,y2,z2
           else if z2 = ring_0 f
                then x1,y1,z1
                else if jacobian_eq f (x1,y1,z1) (x2,y2,z2)
                     then let v =
                              ring_mul f (ring_of_num f 4)
                              (ring_mul f x1 (ring_pow f y1 2))
                          and w =
                              ring_add f
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x1 2))
                              (ring_mul f a (ring_pow f z1 4)) in
                          let x3 =
                              ring_add f
                              (ring_mul f
                               (ring_neg f (ring_of_num f 2))
                              v)
                              (ring_pow f w 2) in
                          x3,
                          ring_add f
                          (ring_mul f (ring_neg f (ring_of_num f 8))
                          (ring_pow f y1 4))
                          (ring_mul f (ring_sub f v x3) w),
                          ring_mul f (ring_of_num f 2)
                          (ring_mul f y1 z1)
                     else if jacobian_eq f
                             (jacobian_neg (f,a,b) (x1,y1,z1))
                             (x2,y2,z2)
                          then jacobian_0 (f,a,b)
                          else let r = ring_mul f x1 (ring_pow f z2 2)
                               and s = ring_mul f x2 (ring_pow f z1 2)
                               and t = ring_mul f y1 (ring_pow f z2 3)
                               and u = ring_mul f y2 (ring_pow f z1 3) in
                               let v = ring_sub f s r
                               and w = ring_sub f u t in
                               let x3 =
                                   ring_add f
                                   (ring_sub f
                                    (ring_neg f (ring_pow f v 3))
                                   (ring_mul f (ring_of_num f 2)
                                   (ring_mul f r (ring_pow f v 2))))
                                   (ring_pow f w 2) in
                               x3,
                               ring_add f
                               (ring_mul f (ring_neg f t)
                               (ring_pow f v 3))
                               (ring_mul f
                                (ring_sub f
                                 (ring_mul f r (ring_pow f v 2))
                                x3)
                               w),
                               ring_mul f v (ring_mul f z1 z2)) =
          weierstrass_add (f,a,b)
          (if z1 = ring_0 f
           then NONE
           else SOME
                (ring_div f x1 (ring_pow f z1 2),
                 ring_div f y1 (ring_pow f z1 3)))
          (if z2 = ring_0 f
           then NONE
           else SOME
                (ring_div f x2 (ring_pow f z2 2),
                 ring_div f y2 (ring_pow f z2 3))) [15]
      proof
        assume z2 = ring_0 f [16];
        assume z1 = ring_0 f [17];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [weierstrass_of_jacobian; weierstrass_add]),14,13,12,11,10,9,8,7,6,5,4,17,16;
      ~(z2 = ring_0 f)
      ==> z1 = ring_0 f
      ==> weierstrass_of_jacobian f
          (if z1 = ring_0 f
           then x2,y2,z2
           else if z2 = ring_0 f
                then x1,y1,z1
                else if jacobian_eq f (x1,y1,z1) (x2,y2,z2)
                     then let v =
                              ring_mul f (ring_of_num f 4)
                              (ring_mul f x1 (ring_pow f y1 2))
                          and w =
                              ring_add f
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x1 2))
                              (ring_mul f a (ring_pow f z1 4)) in
                          let x3 =
                              ring_add f
                              (ring_mul f
                               (ring_neg f (ring_of_num f 2))
                              v)
                              (ring_pow f w 2) in
                          x3,
                          ring_add f
                          (ring_mul f (ring_neg f (ring_of_num f 8))
                          (ring_pow f y1 4))
                          (ring_mul f (ring_sub f v x3) w),
                          ring_mul f (ring_of_num f 2)
                          (ring_mul f y1 z1)
                     else if jacobian_eq f
                             (jacobian_neg (f,a,b) (x1,y1,z1))
                             (x2,y2,z2)
                          then jacobian_0 (f,a,b)
                          else let r = ring_mul f x1 (ring_pow f z2 2)
                               and s = ring_mul f x2 (ring_pow f z1 2)
                               and t = ring_mul f y1 (ring_pow f z2 3)
                               and u = ring_mul f y2 (ring_pow f z1 3) in
                               let v = ring_sub f s r
                               and w = ring_sub f u t in
                               let x3 =
                                   ring_add f
                                   (ring_sub f
                                    (ring_neg f (ring_pow f v 3))
                                   (ring_mul f (ring_of_num f 2)
                                   (ring_mul f r (ring_pow f v 2))))
                                   (ring_pow f w 2) in
                               x3,
                               ring_add f
                               (ring_mul f (ring_neg f t)
                               (ring_pow f v 3))
                               (ring_mul f
                                (ring_sub f
                                 (ring_mul f r (ring_pow f v 2))
                                x3)
                               w),
                               ring_mul f v (ring_mul f z1 z2)) =
          weierstrass_add (f,a,b)
          (if z1 = ring_0 f
           then NONE
           else SOME
                (ring_div f x1 (ring_pow f z1 2),
                 ring_div f y1 (ring_pow f z1 3)))
          (if z2 = ring_0 f
           then NONE
           else SOME
                (ring_div f x2 (ring_pow f z2 2),
                 ring_div f y2 (ring_pow f z2 3))) [18]
      proof
        assume ~(z2 = ring_0 f) [19];
        assume z1 = ring_0 f [20];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [weierstrass_of_jacobian; weierstrass_add]),14,13,12,11,10,9,8,7,6,5,4,20,19;
      z2 = ring_0 f
      ==> ~(z1 = ring_0 f)
      ==> weierstrass_of_jacobian f
          (if z1 = ring_0 f
           then x2,y2,z2
           else if z2 = ring_0 f
                then x1,y1,z1
                else if jacobian_eq f (x1,y1,z1) (x2,y2,z2)
                     then let v =
                              ring_mul f (ring_of_num f 4)
                              (ring_mul f x1 (ring_pow f y1 2))
                          and w =
                              ring_add f
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x1 2))
                              (ring_mul f a (ring_pow f z1 4)) in
                          let x3 =
                              ring_add f
                              (ring_mul f
                               (ring_neg f (ring_of_num f 2))
                              v)
                              (ring_pow f w 2) in
                          x3,
                          ring_add f
                          (ring_mul f (ring_neg f (ring_of_num f 8))
                          (ring_pow f y1 4))
                          (ring_mul f (ring_sub f v x3) w),
                          ring_mul f (ring_of_num f 2)
                          (ring_mul f y1 z1)
                     else if jacobian_eq f
                             (jacobian_neg (f,a,b) (x1,y1,z1))
                             (x2,y2,z2)
                          then jacobian_0 (f,a,b)
                          else let r = ring_mul f x1 (ring_pow f z2 2)
                               and s = ring_mul f x2 (ring_pow f z1 2)
                               and t = ring_mul f y1 (ring_pow f z2 3)
                               and u = ring_mul f y2 (ring_pow f z1 3) in
                               let v = ring_sub f s r
                               and w = ring_sub f u t in
                               let x3 =
                                   ring_add f
                                   (ring_sub f
                                    (ring_neg f (ring_pow f v 3))
                                   (ring_mul f (ring_of_num f 2)
                                   (ring_mul f r (ring_pow f v 2))))
                                   (ring_pow f w 2) in
                               x3,
                               ring_add f
                               (ring_mul f (ring_neg f t)
                               (ring_pow f v 3))
                               (ring_mul f
                                (ring_sub f
                                 (ring_mul f r (ring_pow f v 2))
                                x3)
                               w),
                               ring_mul f v (ring_mul f z1 z2)) =
          weierstrass_add (f,a,b)
          (if z1 = ring_0 f
           then NONE
           else SOME
                (ring_div f x1 (ring_pow f z1 2),
                 ring_div f y1 (ring_pow f z1 3)))
          (if z2 = ring_0 f
           then NONE
           else SOME
                (ring_div f x2 (ring_pow f z2 2),
                 ring_div f y2 (ring_pow f z2 3))) [21]
      proof
        assume z2 = ring_0 f [22];
        assume ~(z1 = ring_0 f) [23];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [weierstrass_of_jacobian; weierstrass_add]),14,13,12,11,10,9,8,7,6,5,4,23,22;
      ~(z2 = ring_0 f)
      ==> ~(z1 = ring_0 f)
      ==> weierstrass_of_jacobian f
          (if z1 = ring_0 f
           then x2,y2,z2
           else if z2 = ring_0 f
                then x1,y1,z1
                else if jacobian_eq f (x1,y1,z1) (x2,y2,z2)
                     then let v =
                              ring_mul f (ring_of_num f 4)
                              (ring_mul f x1 (ring_pow f y1 2))
                          and w =
                              ring_add f
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x1 2))
                              (ring_mul f a (ring_pow f z1 4)) in
                          let x3 =
                              ring_add f
                              (ring_mul f
                               (ring_neg f (ring_of_num f 2))
                              v)
                              (ring_pow f w 2) in
                          x3,
                          ring_add f
                          (ring_mul f (ring_neg f (ring_of_num f 8))
                          (ring_pow f y1 4))
                          (ring_mul f (ring_sub f v x3) w),
                          ring_mul f (ring_of_num f 2)
                          (ring_mul f y1 z1)
                     else if jacobian_eq f
                             (jacobian_neg (f,a,b) (x1,y1,z1))
                             (x2,y2,z2)
                          then jacobian_0 (f,a,b)
                          else let r = ring_mul f x1 (ring_pow f z2 2)
                               and s = ring_mul f x2 (ring_pow f z1 2)
                               and t = ring_mul f y1 (ring_pow f z2 3)
                               and u = ring_mul f y2 (ring_pow f z1 3) in
                               let v = ring_sub f s r
                               and w = ring_sub f u t in
                               let x3 =
                                   ring_add f
                                   (ring_sub f
                                    (ring_neg f (ring_pow f v 3))
                                   (ring_mul f (ring_of_num f 2)
                                   (ring_mul f r (ring_pow f v 2))))
                                   (ring_pow f w 2) in
                               x3,
                               ring_add f
                               (ring_mul f (ring_neg f t)
                               (ring_pow f v 3))
                               (ring_mul f
                                (ring_sub f
                                 (ring_mul f r (ring_pow f v 2))
                                x3)
                               w),
                               ring_mul f v (ring_mul f z1 z2)) =
          weierstrass_add (f,a,b)
          (if z1 = ring_0 f
           then NONE
           else SOME
                (ring_div f x1 (ring_pow f z1 2),
                 ring_div f y1 (ring_pow f z1 3)))
          (if z2 = ring_0 f
           then NONE
           else SOME
                (ring_div f x2 (ring_pow f z2 2),
                 ring_div f y2 (ring_pow f z2 3))) [24]
      proof
        assume ~(z2 = ring_0 f) [25];
        assume ~(z1 = ring_0 f) [26];
        ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
        ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
        ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f)
        ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
            ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
        ==> ring_mul f x1 (ring_pow f z2 2) =
            ring_mul f x2 (ring_pow f z1 2) /\
            ring_mul f y1 (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
        ==> weierstrass_of_jacobian f
            (let v =
                 ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2))
             and w =
                 ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)) in
             let x3 =
                 ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2)) v)
                 (ring_pow f w 2) in
             x3,
             ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 8))
             (ring_pow f y1 4))
             (ring_mul f (ring_sub f v x3) w),
             ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
            (let m =
                 ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) in
             let y3 =
                 ring_sub f
                 (ring_mul f m
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 x3))
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) in
             SOME (x3,y3)) [27]
        proof
          assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                 ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                 ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                   ring_0 f) [28];
          assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                 ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [29];
          assume ring_mul f x1 (ring_pow f z2 2) =
                 ring_mul f x2 (ring_pow f z1 2) /\
                 ring_mul f y1 (ring_pow f z2 3) =
                 ring_mul f y2 (ring_pow f z1 3) [30];
          ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) = ring_0 f
          ==> NONE =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
               2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
               (ring_sub f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [31]
          proof
            assume ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
                   ring_0 f [32];
            ring_mul f y1 (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
            ==> ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2)
            ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f)
            ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
            ==> F [33]
            proof
              assume ring_mul f y1 (ring_pow f z2 3) =
                     ring_mul f y2 (ring_pow f z1 3) [34];
              assume ring_mul f x1 (ring_pow f z2 2) =
                     ring_mul f x2 (ring_pow f z1 2) [35];
              assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f) [36];
              assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [37];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,29,32,37,36,35,34;
            F [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,32,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,32,38;
          ~(ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) = ring_0 f)
          ==> SOME
              (ring_div f
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 2))
                (ring_mul f (ring_of_num f 4)
                (ring_mul f x1 (ring_pow f y1 2))))
               (ring_pow f
                (ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                (ring_mul f a (ring_pow f z1 4)))
               2))
               (ring_pow f
                (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
               2),
               ring_div f
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 8))
                (ring_pow f y1 4))
               (ring_mul f
                (ring_sub f
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2)))
                (ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2))
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2))))
                (ring_pow f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)))
                2)))
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f z1 4)))))
               (ring_pow f
                (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
               3)) =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
               2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
               (ring_sub f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [39]
          proof
            assume ~(ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
                     ring_0 f) [40];
            ring_mul f y1 (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
            ==> ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2)
            ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f)
            ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
            ==> ring_div f
                (ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2))
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2))))
                (ring_pow f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)))
                2))
                (ring_pow f
                 (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                2) =
                ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                2)
                (ring_mul f (ring_of_num f 2)
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                ring_div f
                (ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 8))
                 (ring_pow f y1 4))
                (ring_mul f
                 (ring_sub f
                  (ring_mul f (ring_of_num f 4)
                  (ring_mul f x1 (ring_pow f y1 2)))
                 (ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 2))
                  (ring_mul f (ring_of_num f 4)
                  (ring_mul f x1 (ring_pow f y1 2))))
                 (ring_pow f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                  (ring_mul f a (ring_pow f z1 4)))
                 2)))
                (ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                (ring_mul f a (ring_pow f z1 4)))))
                (ring_pow f
                 (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                3) =
                ring_sub f
                (ring_mul f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_sub f
                 (ring_pow f
                  (ring_mul f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3)
                    (ring_pow f
                     (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                    2))
                   a)
                  (ring_inv f
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                 2)
                (ring_mul f (ring_of_num f 2)
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [41]
            proof
              assume ring_mul f y1 (ring_pow f z2 3) =
                     ring_mul f y2 (ring_pow f z1 3) [42];
              assume ring_mul f x1 (ring_pow f z2 2) =
                     ring_mul f x2 (ring_pow f z1 2) [43];
              assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f) [44];
              assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [45];
              !z''''''' z'''''' z''''' z'''' z''' z'' z' z.
                  z''''''' IN ring_carrier f
                  ==> z'''''' IN ring_carrier f
                  ==> z''''' IN ring_carrier f
                  ==> z'''' IN ring_carrier f
                  ==> z''' IN ring_carrier f
                  ==> z'' IN ring_carrier f
                  ==> z' IN ring_carrier f
                  ==> z IN ring_carrier f
                  ==> ~num_divides (ring_char f) 4 [46]
              proof
                let z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                assume z''''''' IN ring_carrier f [47];
                assume z'''''' IN ring_carrier f [48];
                assume z''''' IN ring_carrier f [49];
                assume z'''' IN ring_carrier f [50];
                assume z''' IN ring_carrier f [51];
                assume z'' IN ring_carrier f [52];
                assume z' IN ring_carrier f [53];
                assume z IN ring_carrier f [54];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,54,53,52,51,50,49,48,47;
              !z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z.
                  z'''''''' IN ring_carrier f
                  ==> z''''''' IN ring_carrier f
                  ==> z'''''' IN ring_carrier f
                  ==> z''''' IN ring_carrier f
                  ==> z'''' IN ring_carrier f
                  ==> z''' IN ring_carrier f
                  ==> z'' IN ring_carrier f
                  ==> z' IN ring_carrier f
                  ==> z IN ring_carrier f
                  ==> ~num_divides (ring_char f) 288 [55]
              proof
                let z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                assume z'''''''' IN ring_carrier f [56];
                assume z''''''' IN ring_carrier f [57];
                assume z'''''' IN ring_carrier f [58];
                assume z''''' IN ring_carrier f [59];
                assume z'''' IN ring_carrier f [60];
                assume z''' IN ring_carrier f [61];
                assume z'' IN ring_carrier f [62];
                assume z' IN ring_carrier f [63];
                assume z IN ring_carrier f [64];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,64,63,62,61,60,59,58,57,56;
              !z''''''' z'''''' z''''' z'''' z''' z'' z' z.
                  z''''''' IN ring_carrier f
                  ==> z'''''' IN ring_carrier f
                  ==> z''''' IN ring_carrier f
                  ==> z'''' IN ring_carrier f
                  ==> z''' IN ring_carrier f
                  ==> z'' IN ring_carrier f
                  ==> z' IN ring_carrier f
                  ==> z IN ring_carrier f
                  ==> ~num_divides (ring_char f) 8 [65]
              proof
                let z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                assume z''''''' IN ring_carrier f [66];
                assume z'''''' IN ring_carrier f [67];
                assume z''''' IN ring_carrier f [68];
                assume z'''' IN ring_carrier f [69];
                assume z''' IN ring_carrier f [70];
                assume z'' IN ring_carrier f [71];
                assume z' IN ring_carrier f [72];
                assume z IN ring_carrier f [73];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,73,72,71,70,69,68,67,66;
              !z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z.
                  z'''''''' IN ring_carrier f
                  ==> z''''''' IN ring_carrier f
                  ==> z'''''' IN ring_carrier f
                  ==> z''''' IN ring_carrier f
                  ==> z'''' IN ring_carrier f
                  ==> z''' IN ring_carrier f
                  ==> z'' IN ring_carrier f
                  ==> z' IN ring_carrier f
                  ==> z IN ring_carrier f
                  ==> ~num_divides (ring_char f) 864 [74]
              proof
                let z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                assume z'''''''' IN ring_carrier f [75];
                assume z''''''' IN ring_carrier f [76];
                assume z'''''' IN ring_carrier f [77];
                assume z''''' IN ring_carrier f [78];
                assume z'''' IN ring_carrier f [79];
                assume z''' IN ring_carrier f [80];
                assume z'' IN ring_carrier f [81];
                assume z' IN ring_carrier f [82];
                assume z IN ring_carrier f [83];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,83,82,81,80,79,78,77,76,75;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,29,40,45,44,43,42,46,55,65,74;
            ring_div f
            (ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 2))
             (ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2))))
            (ring_pow f
             (ring_add f
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f a (ring_pow f z1 4)))
            2))
            (ring_pow f
             (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
            2) =
            ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            2)
            (ring_mul f (ring_of_num f 2)
            (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
            ring_div f
            (ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 8))
             (ring_pow f y1 4))
            (ring_mul f
             (ring_sub f
              (ring_mul f (ring_of_num f 4)
              (ring_mul f x1 (ring_pow f y1 2)))
             (ring_add f
              (ring_mul f (ring_neg f (ring_of_num f 2))
              (ring_mul f (ring_of_num f 4)
              (ring_mul f x1 (ring_pow f y1 2))))
             (ring_pow f
              (ring_add f
               (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
              (ring_mul f a (ring_pow f z1 4)))
             2)))
            (ring_add f
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
            (ring_mul f a (ring_pow f z1 4)))))
            (ring_pow f
             (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
            3) =
            ring_sub f
            (ring_mul f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_sub f
             (ring_pow f
              (ring_mul f
               (ring_add f
                (ring_mul f (ring_of_num f 3)
                (ring_pow f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                2))
               a)
              (ring_inv f
              (ring_mul f (ring_of_num f 2)
              (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
             2)
            (ring_mul f (ring_of_num f 2)
            (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [84]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,40,41;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,40,84;
          (if ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 2))
                  (ring_mul f (ring_of_num f 4)
                  (ring_mul f x1 (ring_pow f y1 2))))
                 (ring_pow f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                  (ring_mul f a (ring_pow f z1 4)))
                 2))
                 (ring_pow f
                  (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                 2),
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 8))
                  (ring_pow f y1 4))
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f (ring_of_num f 4)
                   (ring_mul f x1 (ring_pow f y1 2)))
                  (ring_add f
                   (ring_mul f (ring_neg f (ring_of_num f 2))
                   (ring_mul f (ring_of_num f 4)
                   (ring_mul f x1 (ring_pow f y1 2))))
                  (ring_pow f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                   (ring_mul f a (ring_pow f z1 4)))
                  2)))
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)))))
                 (ring_pow f
                  (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                 3))) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [85]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,31,39;
          weierstrass_of_jacobian f
          (ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 2))
           (ring_mul f (ring_of_num f 4)
           (ring_mul f x1 (ring_pow f y1 2))))
           (ring_pow f
            (ring_add f
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
            (ring_mul f a (ring_pow f z1 4)))
           2),
           ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 8))
           (ring_pow f y1 4))
           (ring_mul f
            (ring_sub f
             (ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2)))
            (ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 2))
             (ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2))))
            (ring_pow f
             (ring_add f
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f a (ring_pow f z1 4)))
            2)))
           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_mul f a (ring_pow f z1 4)))),
           ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [86]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,85;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,86;
        ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
          ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
          ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f))
        ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
            ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
        ==> ring_mul f x1 (ring_pow f z2 2) =
            ring_mul f x2 (ring_pow f z1 2) /\
            ring_mul f y1 (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
        ==> weierstrass_of_jacobian f
            (let v =
                 ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2))
             and w =
                 ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)) in
             let x3 =
                 ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2)) v)
                 (ring_pow f w 2) in
             x3,
             ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 8))
             (ring_pow f y1 4))
             (ring_mul f (ring_sub f v x3) w),
             ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
            NONE [87]
        proof
          assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                   ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                   ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_0 f)) [88];
          assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                 ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [89];
          assume ring_mul f x1 (ring_pow f z2 2) =
                 ring_mul f x2 (ring_pow f z1 2) /\
                 ring_mul f y1 (ring_pow f z2 3) =
                 ring_mul f y2 (ring_pow f z1 3) [90];
          ~(ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) = ring_0 f)
          ==> SOME
              (ring_div f
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 2))
                (ring_mul f (ring_of_num f 4)
                (ring_mul f x1 (ring_pow f y1 2))))
               (ring_pow f
                (ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                (ring_mul f a (ring_pow f z1 4)))
               2))
               (ring_pow f
                (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
               2),
               ring_div f
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 8))
                (ring_pow f y1 4))
               (ring_mul f
                (ring_sub f
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2)))
                (ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2))
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2))))
                (ring_pow f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)))
                2)))
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f z1 4)))))
               (ring_pow f
                (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
               3)) =
              NONE [91]
          proof
            assume ~(ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
                     ring_0 f) [92];
            ~(ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
              ring_0 f)
            ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) \/
                ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f
            ==> F [93]
            proof
              assume ~(ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
                       ring_0 f) [94];
              assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) \/
                     ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_0 f [95];
              ring_mul f y1 (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3)
              ==> ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)
              ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                    ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              ==> F [96]
              proof
                assume ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3) [97];
                assume ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2) [98];
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [99];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,89,94,99,98,97;
              ring_mul f y1 (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3)
              ==> ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f
              ==> F [100]
              proof
                assume ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3) [101];
                assume ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2) [102];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f [103];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,89,94,103,102,101;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,90,89,95,94,96,100;
            F [104]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,90,89,88,92,93;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,90,89,88,92,104;
          (if ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 2))
                  (ring_mul f (ring_of_num f 4)
                  (ring_mul f x1 (ring_pow f y1 2))))
                 (ring_pow f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                  (ring_mul f a (ring_pow f z1 4)))
                 2))
                 (ring_pow f
                  (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                 2),
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 8))
                  (ring_pow f y1 4))
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f (ring_of_num f 4)
                   (ring_mul f x1 (ring_pow f y1 2)))
                  (ring_add f
                   (ring_mul f (ring_neg f (ring_of_num f 2))
                   (ring_mul f (ring_of_num f 4)
                   (ring_mul f x1 (ring_pow f y1 2))))
                  (ring_pow f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                   (ring_mul f a (ring_pow f z1 4)))
                  2)))
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)))))
                 (ring_pow f
                  (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                 3))) =
          NONE [105]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,90,89,88,91;
          weierstrass_of_jacobian f
          (ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 2))
           (ring_mul f (ring_of_num f 4)
           (ring_mul f x1 (ring_pow f y1 2))))
           (ring_pow f
            (ring_add f
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
            (ring_mul f a (ring_pow f z1 4)))
           2),
           ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 8))
           (ring_pow f y1 4))
           (ring_mul f
            (ring_sub f
             (ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2)))
            (ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 2))
             (ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2))))
            (ring_pow f
             (ring_add f
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f a (ring_pow f z1 4)))
            2)))
           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_mul f a (ring_pow f z1 4)))),
           ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
          NONE [106]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),14,13,12,11,10,9,8,7,6,5,4,26,25,90,89,88,105;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,90,89,88,106;
        ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
          ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
        ==> ring_mul f x1 (ring_pow f z2 2) =
            ring_mul f x2 (ring_pow f z1 2) /\
            ring_mul f y1 (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
        ==> weierstrass_of_jacobian f
            (let v =
                 ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2))
             and w =
                 ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)) in
             let x3 =
                 ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2)) v)
                 (ring_pow f w 2) in
             x3,
             ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 8))
             (ring_pow f y1 4))
             (ring_mul f (ring_sub f v x3) w),
             ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
            (let m =
                 ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_add f
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) in
             let y3 =
                 ring_sub f
                 (ring_mul f m
                 (ring_sub f
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                 x3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) in
             SOME (x3,y3)) [107]
        proof
          assume ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                   ring_mul f x2 (ring_pow f (ring_inv f z2) 2)) [108];
          assume ring_mul f x1 (ring_pow f z2 2) =
                 ring_mul f x2 (ring_pow f z1 2) /\
                 ring_mul f y1 (ring_pow f z2 3) =
                 ring_mul f y2 (ring_pow f z1 3) [109];
          ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) = ring_0 f
          ==> NONE =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                (ring_inv f
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
               2)
               (ring_add f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                (ring_inv f
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
               (ring_sub f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                2)
               (ring_add f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
               (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [110]
          proof
            assume ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
                   ring_0 f [111];
            ring_mul f y1 (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
            ==> ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2)
            ==> F [112]
            proof
              assume ring_mul f y1 (ring_pow f z2 3) =
                     ring_mul f y2 (ring_pow f z1 3) [113];
              assume ring_mul f x1 (ring_pow f z2 2) =
                     ring_mul f x2 (ring_pow f z1 2) [114];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,108,111,114,113;
            F [115]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,109,108,111,112;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,109,108,111,115;
          ~(ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) = ring_0 f)
          ==> SOME
              (ring_div f
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 2))
                (ring_mul f (ring_of_num f 4)
                (ring_mul f x1 (ring_pow f y1 2))))
               (ring_pow f
                (ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                (ring_mul f a (ring_pow f z1 4)))
               2))
               (ring_pow f
                (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
               2),
               ring_div f
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 8))
                (ring_pow f y1 4))
               (ring_mul f
                (ring_sub f
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2)))
                (ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2))
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2))))
                (ring_pow f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)))
                2)))
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f z1 4)))))
               (ring_pow f
                (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
               3)) =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                (ring_inv f
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
               2)
               (ring_add f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                (ring_inv f
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
               (ring_sub f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                2)
               (ring_add f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
               (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [116]
          proof
            assume ~(ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
                     ring_0 f) [117];
            ring_mul f y1 (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
            ==> ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2)
            ==> ring_div f
                (ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2))
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2))))
                (ring_pow f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)))
                2))
                (ring_pow f
                 (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                2) =
                ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                2)
                (ring_add f
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                ring_div f
                (ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 8))
                 (ring_pow f y1 4))
                (ring_mul f
                 (ring_sub f
                  (ring_mul f (ring_of_num f 4)
                  (ring_mul f x1 (ring_pow f y1 2)))
                 (ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 2))
                  (ring_mul f (ring_of_num f 4)
                  (ring_mul f x1 (ring_pow f y1 2))))
                 (ring_pow f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                  (ring_mul f a (ring_pow f z1 4)))
                 2)))
                (ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                (ring_mul f a (ring_pow f z1 4)))))
                (ring_pow f
                 (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                3) =
                ring_sub f
                (ring_mul f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                (ring_sub f
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                (ring_sub f
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                   (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                  (ring_inv f
                  (ring_sub f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                 2)
                (ring_add f
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) [118]
            proof
              assume ring_mul f y1 (ring_pow f z2 3) =
                     ring_mul f y2 (ring_pow f z1 3) [119];
              assume ring_mul f x1 (ring_pow f z2 2) =
                     ring_mul f x2 (ring_pow f z1 2) [120];
              !z'''''' z''''' z'''' z''' z'' z' z.
                  z'''''' IN ring_carrier f
                  ==> z''''' IN ring_carrier f
                  ==> z'''' IN ring_carrier f
                  ==> z''' IN ring_carrier f
                  ==> z'' IN ring_carrier f
                  ==> z' IN ring_carrier f
                  ==> z IN ring_carrier f
                  ==> ~num_divides (ring_char f) 4 [121]
              proof
                let z'''''' z''''' z'''' z''' z'' z' z be A;
                assume z'''''' IN ring_carrier f [122];
                assume z''''' IN ring_carrier f [123];
                assume z'''' IN ring_carrier f [124];
                assume z''' IN ring_carrier f [125];
                assume z'' IN ring_carrier f [126];
                assume z' IN ring_carrier f [127];
                assume z IN ring_carrier f [128];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,128,127,126,125,124,123,122;
              !z''''''' z'''''' z''''' z'''' z''' z'' z' z.
                  z''''''' IN ring_carrier f
                  ==> z'''''' IN ring_carrier f
                  ==> z''''' IN ring_carrier f
                  ==> z'''' IN ring_carrier f
                  ==> z''' IN ring_carrier f
                  ==> z'' IN ring_carrier f
                  ==> z' IN ring_carrier f
                  ==> z IN ring_carrier f
                  ==> ~num_divides (ring_char f) 4 [129]
              proof
                let z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                assume z''''''' IN ring_carrier f [130];
                assume z'''''' IN ring_carrier f [131];
                assume z''''' IN ring_carrier f [132];
                assume z'''' IN ring_carrier f [133];
                assume z''' IN ring_carrier f [134];
                assume z'' IN ring_carrier f [135];
                assume z' IN ring_carrier f [136];
                assume z IN ring_carrier f [137];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,137,136,135,134,133,132,131,130;
              !z'''''' z''''' z'''' z''' z'' z' z.
                  z'''''' IN ring_carrier f
                  ==> z''''' IN ring_carrier f
                  ==> z'''' IN ring_carrier f
                  ==> z''' IN ring_carrier f
                  ==> z'' IN ring_carrier f
                  ==> z' IN ring_carrier f
                  ==> z IN ring_carrier f
                  ==> ~num_divides (ring_char f) 8 [138]
              proof
                let z'''''' z''''' z'''' z''' z'' z' z be A;
                assume z'''''' IN ring_carrier f [139];
                assume z''''' IN ring_carrier f [140];
                assume z'''' IN ring_carrier f [141];
                assume z''' IN ring_carrier f [142];
                assume z'' IN ring_carrier f [143];
                assume z' IN ring_carrier f [144];
                assume z IN ring_carrier f [145];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,145,144,143,142,141,140,139;
              !z''''''' z'''''' z''''' z'''' z''' z'' z' z.
                  z''''''' IN ring_carrier f
                  ==> z'''''' IN ring_carrier f
                  ==> z''''' IN ring_carrier f
                  ==> z'''' IN ring_carrier f
                  ==> z''' IN ring_carrier f
                  ==> z'' IN ring_carrier f
                  ==> z' IN ring_carrier f
                  ==> z IN ring_carrier f
                  ==> ~num_divides (ring_char f) 8 [146]
              proof
                let z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                assume z''''''' IN ring_carrier f [147];
                assume z'''''' IN ring_carrier f [148];
                assume z''''' IN ring_carrier f [149];
                assume z'''' IN ring_carrier f [150];
                assume z''' IN ring_carrier f [151];
                assume z'' IN ring_carrier f [152];
                assume z' IN ring_carrier f [153];
                assume z IN ring_carrier f [154];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,154,153,152,151,150,149,148,147;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,108,117,120,119,121,129,138,146;
            ring_div f
            (ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 2))
             (ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2))))
            (ring_pow f
             (ring_add f
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f a (ring_pow f z1 4)))
            2))
            (ring_pow f
             (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
            2) =
            ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            2)
            (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
            (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
            ring_div f
            (ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 8))
             (ring_pow f y1 4))
            (ring_mul f
             (ring_sub f
              (ring_mul f (ring_of_num f 4)
              (ring_mul f x1 (ring_pow f y1 2)))
             (ring_add f
              (ring_mul f (ring_neg f (ring_of_num f 2))
              (ring_mul f (ring_of_num f 4)
              (ring_mul f x1 (ring_pow f y1 2))))
             (ring_pow f
              (ring_add f
               (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
              (ring_mul f a (ring_pow f z1 4)))
             2)))
            (ring_add f
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
            (ring_mul f a (ring_pow f z1 4)))))
            (ring_pow f
             (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
            3) =
            ring_sub f
            (ring_mul f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
            (ring_sub f
             (ring_pow f
              (ring_mul f
               (ring_sub f
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
               (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
              (ring_inv f
              (ring_sub f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
             2)
            (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
            (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
            (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) [155]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,109,108,117,118;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,109,108,117,155;
          (if ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 2))
                  (ring_mul f (ring_of_num f 4)
                  (ring_mul f x1 (ring_pow f y1 2))))
                 (ring_pow f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                  (ring_mul f a (ring_pow f z1 4)))
                 2))
                 (ring_pow f
                  (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                 2),
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 8))
                  (ring_pow f y1 4))
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f (ring_of_num f 4)
                   (ring_mul f x1 (ring_pow f y1 2)))
                  (ring_add f
                   (ring_mul f (ring_neg f (ring_of_num f 2))
                   (ring_mul f (ring_of_num f 4)
                   (ring_mul f x1 (ring_pow f y1 2))))
                  (ring_pow f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                   (ring_mul f a (ring_pow f z1 4)))
                  2)))
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)))))
                 (ring_pow f
                  (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                 3))) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [156]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,109,108,110,116;
          weierstrass_of_jacobian f
          (ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 2))
           (ring_mul f (ring_of_num f 4)
           (ring_mul f x1 (ring_pow f y1 2))))
           (ring_pow f
            (ring_add f
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
            (ring_mul f a (ring_pow f z1 4)))
           2),
           ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 8))
           (ring_pow f y1 4))
           (ring_mul f
            (ring_sub f
             (ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2)))
            (ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 2))
             (ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2))))
            (ring_pow f
             (ring_add f
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f a (ring_pow f z1 4)))
            2)))
           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_mul f a (ring_pow f z1 4)))),
           ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [157]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),14,13,12,11,10,9,8,7,6,5,4,26,25,109,108,156;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,109,108,157;
        ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
        ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
        ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f)
        ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
            ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
        ==> ring_mul f x1 (ring_pow f z2 2) =
            ring_mul f x2 (ring_pow f z1 2) /\
            ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
        ==> ~(ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f y1 (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> weierstrass_of_jacobian f (ring_1 f,ring_1 f,ring_0 f) =
            (let m =
                 ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) in
             let y3 =
                 ring_sub f
                 (ring_mul f m
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 x3))
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) in
             SOME (x3,y3)) [158]
        proof
          assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                 ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                 ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                   ring_0 f) [159];
          assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                 ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [160];
          assume ring_mul f x1 (ring_pow f z2 2) =
                 ring_mul f x2 (ring_pow f z1 2) /\
                 ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                 ring_mul f y2 (ring_pow f z1 3) [161];
          assume ~(ring_mul f x1 (ring_pow f z2 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f y1 (ring_pow f z2 3) =
                   ring_mul f y2 (ring_pow f z1 3)) [162];
          ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
          ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
          ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f)
          ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
              ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
          ==> ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3)
          ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2)) \/
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
          ==> F [163]
          proof
            assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                   ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                   ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_0 f) [164];
            assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                   ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [165];
            assume ring_mul f x1 (ring_pow f z2 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                   ring_mul f y2 (ring_pow f z1 3) [166];
            assume ~(ring_mul f x1 (ring_pow f z2 2) =
                     ring_mul f x2 (ring_pow f z1 2)) \/
                   ~(ring_mul f y1 (ring_pow f z2 3) =
                     ring_mul f y2 (ring_pow f z1 3)) [167];
            ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
            ==> ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2)
            ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f)
            ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2))
            ==> F [168]
            proof
              assume ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                     ring_mul f y2 (ring_pow f z1 3) [169];
              assume ring_mul f x1 (ring_pow f z2 2) =
                     ring_mul f x2 (ring_pow f z1 2) [170];
              assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f) [171];
              assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [172];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) [173];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,165,173,172,171,170,169;
            ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
            ==> ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2)
            ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f)
            ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
            ==> ~(ring_mul f y1 (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> F [174]
            proof
              assume ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                     ring_mul f y2 (ring_pow f z1 3) [175];
              assume ring_mul f x1 (ring_pow f z2 2) =
                     ring_mul f x2 (ring_pow f z1 2) [176];
              assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f) [177];
              assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [178];
              assume ~(ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [179];
              !z''''' z'''' z''' z'' z' z.
                  z''''' IN ring_carrier f
                  ==> z'''' IN ring_carrier f
                  ==> z''' IN ring_carrier f
                  ==> z'' IN ring_carrier f
                  ==> z' IN ring_carrier f
                  ==> z IN ring_carrier f
                  ==> ~num_divides (ring_char f) 4 [180]
              proof
                let z''''' z'''' z''' z'' z' z be A;
                assume z''''' IN ring_carrier f [181];
                assume z'''' IN ring_carrier f [182];
                assume z''' IN ring_carrier f [183];
                assume z'' IN ring_carrier f [184];
                assume z' IN ring_carrier f [185];
                assume z IN ring_carrier f [186];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,186,185,184,183,182,181;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,165,179,178,177,176,175,180;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,167,166,165,164,168,174;
          F [187]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,162,161,160,159,163;
          NONE =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [188]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,162,161,160,159,187;
          weierstrass_of_jacobian f (ring_1 f,ring_1 f,ring_0 f) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [189]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),14,13,12,11,10,9,8,7,6,5,4,26,25,162,161,160,159,188;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,162,161,160,159,189;
        ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
          ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
          ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f))
        ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
            ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
        ==> ring_mul f x1 (ring_pow f z2 2) =
            ring_mul f x2 (ring_pow f z1 2) /\
            ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
        ==> ~(ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f y1 (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> weierstrass_of_jacobian f (ring_1 f,ring_1 f,ring_0 f) =
            NONE [190]
        proof
          assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                   ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                   ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_0 f)) [191];
          assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                 ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [192];
          assume ring_mul f x1 (ring_pow f z2 2) =
                 ring_mul f x2 (ring_pow f z1 2) /\
                 ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                 ring_mul f y2 (ring_pow f z1 3) [193];
          assume ~(ring_mul f x1 (ring_pow f z2 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f y1 (ring_pow f z2 3) =
                   ring_mul f y2 (ring_pow f z1 3)) [194];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [weierstrass_of_jacobian]),14,13,12,11,10,9,8,7,6,5,4,26,25,194,193,192,191;
        ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
          ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
        ==> ring_mul f x1 (ring_pow f z2 2) =
            ring_mul f x2 (ring_pow f z1 2) /\
            ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
        ==> ~(ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f y1 (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> weierstrass_of_jacobian f (ring_1 f,ring_1 f,ring_0 f) =
            (let m =
                 ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_add f
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) in
             let y3 =
                 ring_sub f
                 (ring_mul f m
                 (ring_sub f
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                 x3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) in
             SOME (x3,y3)) [195]
        proof
          assume ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                   ring_mul f x2 (ring_pow f (ring_inv f z2) 2)) [196];
          assume ring_mul f x1 (ring_pow f z2 2) =
                 ring_mul f x2 (ring_pow f z1 2) /\
                 ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                 ring_mul f y2 (ring_pow f z1 3) [197];
          assume ~(ring_mul f x1 (ring_pow f z2 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f y1 (ring_pow f z2 3) =
                   ring_mul f y2 (ring_pow f z1 3)) [198];
          ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
            ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
          ==> ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3)
          ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2)) \/
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
          ==> F [199]
          proof
            assume ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                     ring_mul f x2 (ring_pow f (ring_inv f z2) 2)) [200];
            assume ring_mul f x1 (ring_pow f z2 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                   ring_mul f y2 (ring_pow f z1 3) [201];
            assume ~(ring_mul f x1 (ring_pow f z2 2) =
                     ring_mul f x2 (ring_pow f z1 2)) \/
                   ~(ring_mul f y1 (ring_pow f z2 3) =
                     ring_mul f y2 (ring_pow f z1 3)) [202];
            ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
            ==> ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2)
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2))
            ==> F [203]
            proof
              assume ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                     ring_mul f y2 (ring_pow f z1 3) [204];
              assume ring_mul f x1 (ring_pow f z2 2) =
                     ring_mul f x2 (ring_pow f z1 2) [205];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) [206];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,200,206,205,204;
            ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
            ==> ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2)
            ==> ~(ring_mul f y1 (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> F [207]
            proof
              assume ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                     ring_mul f y2 (ring_pow f z1 3) [208];
              assume ring_mul f x1 (ring_pow f z2 2) =
                     ring_mul f x2 (ring_pow f z1 2) [209];
              assume ~(ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [210];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,200,210,209,208;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,202,201,200,203,207;
          F [211]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,198,197,196,199;
          NONE =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [212]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,198,197,196,211;
          weierstrass_of_jacobian f (ring_1 f,ring_1 f,ring_0 f) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [213]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),14,13,12,11,10,9,8,7,6,5,4,26,25,198,197,196,212;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,198,197,196,213;
        ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
        ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
        ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f)
        ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
            ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
        ==> ~(ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> ~(ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f y1 (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> weierstrass_of_jacobian f
            (let r = ring_mul f x1 (ring_pow f z2 2)
             and s = ring_mul f x2 (ring_pow f z1 2)
             and t = ring_mul f y1 (ring_pow f z2 3)
             and u = ring_mul f y2 (ring_pow f z1 3) in
             let v = ring_sub f s r
             and w = ring_sub f u t in
             let x3 =
                 ring_add f
                 (ring_sub f (ring_neg f (ring_pow f v 3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f r (ring_pow f v 2))))
                 (ring_pow f w 2) in
             x3,
             ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
             (ring_mul f
              (ring_sub f (ring_mul f r (ring_pow f v 2)) x3)
             w),
             ring_mul f v (ring_mul f z1 z2)) =
            (let m =
                 ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) in
             let y3 =
                 ring_sub f
                 (ring_mul f m
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 x3))
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) in
             SOME (x3,y3)) [214]
        proof
          assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                 ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                 ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                   ring_0 f) [215];
          assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                 ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [216];
          assume ~(ring_mul f x1 (ring_pow f z2 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                   ring_mul f y2 (ring_pow f z1 3)) [217];
          assume ~(ring_mul f x1 (ring_pow f z2 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f y1 (ring_pow f z2 3) =
                   ring_mul f y2 (ring_pow f z1 3)) [218];
          ring_mul f
          (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
          (ring_mul f x1 (ring_pow f z2 2)))
          (ring_mul f z1 z2) =
          ring_0 f
          ==> NONE =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
               2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
               (ring_sub f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [219]
          proof
            assume ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2) =
                   ring_0 f [220];
            ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
            (ring_mul f z1 z2) =
            ring_0 f
            ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f)
            ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f y1 (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> F [221]
            proof
              assume ring_mul f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                     (ring_mul f z1 z2) =
                     ring_0 f [222];
              assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                     ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f) [223];
              assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                     ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [224];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [225];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [226];
              ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_0 f)
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> F [227]
              proof
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_0 f) [228];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [229];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [230];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [231];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,224,222,231,231,229,228;
              ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_0 f)
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
              ==> ~(ring_mul f y1 (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> F [232]
              proof
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_0 f) [233];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [234];
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [235];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [236];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,224,222,236,235,234,233;
              ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_0 f)
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> F [237]
              proof
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_0 f) [238];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [239];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [240];
                assume ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [241];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,224,222,241,240,239,238;
              ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_0 f)
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
              ==> ~(ring_mul f y1 (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> F [242]
              proof
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_0 f) [243];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [244];
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [245];
                assume ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [246];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,224,222,246,245,244,243;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,226,225,224,223,222,227,232,237,242;
            F [247]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,218,217,216,215,220,221;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,218,217,216,215,220,247;
          ~(ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
            (ring_mul f z1 z2) =
            ring_0 f)
          ==> SOME
              (ring_div f
               (ring_add f
                (ring_sub f
                 (ring_neg f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                2))))
               (ring_pow f
                (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                (ring_mul f y1 (ring_pow f z2 3)))
               2))
               (ring_pow f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                (ring_mul f z1 z2))
               2),
               ring_div f
               (ring_add f
                (ring_mul f
                 (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                3))
               (ring_mul f
                (ring_sub f
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))
                (ring_add f
                 (ring_sub f
                  (ring_neg f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))))
                (ring_pow f
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))
                2)))
               (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
               (ring_mul f y1 (ring_pow f z2 3)))))
               (ring_pow f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                (ring_mul f z1 z2))
               3)) =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
               2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
               (ring_sub f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [248]
          proof
            assume ~(ring_mul f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                     (ring_mul f z1 z2) =
                     ring_0 f) [249];
            ~(ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
              (ring_mul f z1 z2) =
              ring_0 f)
            ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f)
            ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f y1 (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> ring_div f
                (ring_add f
                 (ring_sub f
                  (ring_neg f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))))
                (ring_pow f
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))
                2))
                (ring_pow f
                 (ring_mul f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 (ring_mul f z1 z2))
                2) =
                ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                2)
                (ring_mul f (ring_of_num f 2)
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                ring_div f
                (ring_add f
                 (ring_mul f
                  (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 3))
                (ring_mul f
                 (ring_sub f
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))
                 (ring_add f
                  (ring_sub f
                   (ring_neg f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))))
                 (ring_pow f
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))
                 2)))
                (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                (ring_mul f y1 (ring_pow f z2 3)))))
                (ring_pow f
                 (ring_mul f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 (ring_mul f z1 z2))
                3) =
                ring_sub f
                (ring_mul f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_sub f
                 (ring_pow f
                  (ring_mul f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3)
                    (ring_pow f
                     (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                    2))
                   a)
                  (ring_inv f
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                 2)
                (ring_mul f (ring_of_num f 2)
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [250]
            proof
              assume ~(ring_mul f
                       (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                       (ring_mul f x1 (ring_pow f z2 2)))
                       (ring_mul f z1 z2) =
                       ring_0 f) [251];
              assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                     ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f) [252];
              assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                     ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [253];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [254];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [255];
              ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_0 f)
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> ring_div f
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  2) =
                  ring_sub f
                  (ring_pow f
                   (ring_mul f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f
                      (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                     2))
                    a)
                   (ring_inv f
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                  2)
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                  ring_div f
                  (ring_add f
                   (ring_mul f
                    (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))
                   (ring_add f
                    (ring_sub f
                     (ring_neg f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                      (ring_mul f x1 (ring_pow f z2 2)))
                     3))
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))))
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                    (ring_mul f y1 (ring_pow f z2 3)))
                   2)))
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  3) =
                  ring_sub f
                  (ring_mul f
                   (ring_mul f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f
                      (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                     2))
                    a)
                   (ring_inv f
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                  (ring_sub f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  (ring_sub f
                   (ring_pow f
                    (ring_mul f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f
                       (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                      2))
                     a)
                    (ring_inv f
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                   2)
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [256]
              proof
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_0 f) [257];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [258];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [259];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [260];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,253,251,260,260,258,257;
              ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_0 f)
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
              ==> ~(ring_mul f y1 (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> ring_div f
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  2) =
                  ring_sub f
                  (ring_pow f
                   (ring_mul f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f
                      (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                     2))
                    a)
                   (ring_inv f
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                  2)
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                  ring_div f
                  (ring_add f
                   (ring_mul f
                    (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))
                   (ring_add f
                    (ring_sub f
                     (ring_neg f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                      (ring_mul f x1 (ring_pow f z2 2)))
                     3))
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))))
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                    (ring_mul f y1 (ring_pow f z2 3)))
                   2)))
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  3) =
                  ring_sub f
                  (ring_mul f
                   (ring_mul f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f
                      (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                     2))
                    a)
                   (ring_inv f
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                  (ring_sub f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  (ring_sub f
                   (ring_pow f
                    (ring_mul f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f
                       (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                      2))
                     a)
                    (ring_inv f
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                   2)
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [261]
              proof
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_0 f) [262];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [263];
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [264];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [265];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,253,251,265,264,263,262;
              ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_0 f)
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> ring_div f
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  2) =
                  ring_sub f
                  (ring_pow f
                   (ring_mul f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f
                      (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                     2))
                    a)
                   (ring_inv f
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                  2)
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                  ring_div f
                  (ring_add f
                   (ring_mul f
                    (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))
                   (ring_add f
                    (ring_sub f
                     (ring_neg f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                      (ring_mul f x1 (ring_pow f z2 2)))
                     3))
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))))
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                    (ring_mul f y1 (ring_pow f z2 3)))
                   2)))
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  3) =
                  ring_sub f
                  (ring_mul f
                   (ring_mul f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f
                      (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                     2))
                    a)
                   (ring_inv f
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                  (ring_sub f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  (ring_sub f
                   (ring_pow f
                    (ring_mul f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f
                       (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                      2))
                     a)
                    (ring_inv f
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                   2)
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [266]
              proof
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_0 f) [267];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [268];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [269];
                assume ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [270];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,253,251,270,269,268,267;
              ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_0 f)
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
              ==> ~(ring_mul f y1 (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> ring_div f
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  2) =
                  ring_sub f
                  (ring_pow f
                   (ring_mul f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f
                      (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                     2))
                    a)
                   (ring_inv f
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                  2)
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                  ring_div f
                  (ring_add f
                   (ring_mul f
                    (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))
                   (ring_add f
                    (ring_sub f
                     (ring_neg f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                      (ring_mul f x1 (ring_pow f z2 2)))
                     3))
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))))
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                    (ring_mul f y1 (ring_pow f z2 3)))
                   2)))
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  3) =
                  ring_sub f
                  (ring_mul f
                   (ring_mul f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f
                      (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                     2))
                    a)
                   (ring_inv f
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                  (ring_sub f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  (ring_sub f
                   (ring_pow f
                    (ring_mul f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f
                       (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                      2))
                     a)
                    (ring_inv f
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                   2)
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [271]
              proof
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_0 f) [272];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [273];
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [274];
                assume ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [275];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,253,251,275,274,273,272;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,255,254,253,252,251,256,261,266,271;
            ring_div f
            (ring_add f
             (ring_sub f
              (ring_neg f
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))))
            (ring_pow f
             (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
             (ring_mul f y1 (ring_pow f z2 3)))
            2))
            (ring_pow f
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             (ring_mul f z1 z2))
            2) =
            ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            2)
            (ring_mul f (ring_of_num f 2)
            (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
            ring_div f
            (ring_add f
             (ring_mul f (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             3))
            (ring_mul f
             (ring_sub f
              (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              2))
             (ring_add f
              (ring_sub f
               (ring_neg f
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                (ring_mul f x1 (ring_pow f z2 2)))
               3))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              2))))
             (ring_pow f
              (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
              (ring_mul f y1 (ring_pow f z2 3)))
             2)))
            (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
            (ring_mul f y1 (ring_pow f z2 3)))))
            (ring_pow f
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             (ring_mul f z1 z2))
            3) =
            ring_sub f
            (ring_mul f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_sub f
             (ring_pow f
              (ring_mul f
               (ring_add f
                (ring_mul f (ring_of_num f 3)
                (ring_pow f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                2))
               a)
              (ring_inv f
              (ring_mul f (ring_of_num f 2)
              (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
             2)
            (ring_mul f (ring_of_num f 2)
            (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [276]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,218,217,216,215,249,250;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,218,217,216,215,249,276;
          (if ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
              (ring_mul f z1 z2) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_add f
                  (ring_sub f
                   (ring_neg f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))))
                 (ring_pow f
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))
                 2))
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  (ring_mul f z1 z2))
                 2),
                 ring_div f
                 (ring_add f
                  (ring_mul f
                   (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2)))
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))))
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  (ring_mul f z1 z2))
                 3))) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [277]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,218,217,216,215,219,248;
          weierstrass_of_jacobian f
          (ring_add f
           (ring_sub f
            (ring_neg f
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2)))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           2))))
           (ring_pow f
            (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
            (ring_mul f y1 (ring_pow f z2 3)))
           2),
           ring_add f
           (ring_mul f (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           3))
           (ring_mul f
            (ring_sub f
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))
            (ring_add f
             (ring_sub f
              (ring_neg f
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))))
            (ring_pow f
             (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
             (ring_mul f y1 (ring_pow f z2 3)))
            2)))
           (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
           (ring_mul f y1 (ring_pow f z2 3)))),
           ring_mul f
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x1 (ring_pow f z2 2)))
           (ring_mul f z1 z2)) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [278]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),14,13,12,11,10,9,8,7,6,5,4,26,25,218,217,216,215,277;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,218,217,216,215,278;
        ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
          ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
          ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f))
        ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
            ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
        ==> ~(ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> ~(ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f y1 (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> weierstrass_of_jacobian f
            (let r = ring_mul f x1 (ring_pow f z2 2)
             and s = ring_mul f x2 (ring_pow f z1 2)
             and t = ring_mul f y1 (ring_pow f z2 3)
             and u = ring_mul f y2 (ring_pow f z1 3) in
             let v = ring_sub f s r
             and w = ring_sub f u t in
             let x3 =
                 ring_add f
                 (ring_sub f (ring_neg f (ring_pow f v 3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f r (ring_pow f v 2))))
                 (ring_pow f w 2) in
             x3,
             ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
             (ring_mul f
              (ring_sub f (ring_mul f r (ring_pow f v 2)) x3)
             w),
             ring_mul f v (ring_mul f z1 z2)) =
            NONE [279]
        proof
          assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                   ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                   ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_0 f)) [280];
          assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                 ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [281];
          assume ~(ring_mul f x1 (ring_pow f z2 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                   ring_mul f y2 (ring_pow f z1 3)) [282];
          assume ~(ring_mul f x1 (ring_pow f z2 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f y1 (ring_pow f z2 3) =
                   ring_mul f y2 (ring_pow f z1 3)) [283];
          ~(ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
            (ring_mul f z1 z2) =
            ring_0 f)
          ==> SOME
              (ring_div f
               (ring_add f
                (ring_sub f
                 (ring_neg f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                2))))
               (ring_pow f
                (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                (ring_mul f y1 (ring_pow f z2 3)))
               2))
               (ring_pow f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                (ring_mul f z1 z2))
               2),
               ring_div f
               (ring_add f
                (ring_mul f
                 (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                3))
               (ring_mul f
                (ring_sub f
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))
                (ring_add f
                 (ring_sub f
                  (ring_neg f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))))
                (ring_pow f
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))
                2)))
               (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
               (ring_mul f y1 (ring_pow f z2 3)))))
               (ring_pow f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                (ring_mul f z1 z2))
               3)) =
              NONE [284]
          proof
            assume ~(ring_mul f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                     (ring_mul f z1 z2) =
                     ring_0 f) [285];
            ~(ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
              (ring_mul f z1 z2) =
              ring_0 f)
            ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) \/
                ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f
            ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f y1 (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> F [286]
            proof
              assume ~(ring_mul f
                       (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                       (ring_mul f x1 (ring_pow f z2 2)))
                       (ring_mul f z1 z2) =
                       ring_0 f) [287];
              assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) \/
                     ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_0 f [288];
              assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                     ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [289];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [290];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [291];
              ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                    ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              ==> F [292]
              proof
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [293];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [294];
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [295];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,289,287,295,294,294;
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                    ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              ==> F [296]
              proof
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [297];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [298];
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [299];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,289,287,299,298,297;
              ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                    ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              ==> F [300]
              proof
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [301];
                assume ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [302];
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [303];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,289,287,303,302,301;
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                    ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              ==> F [304]
              proof
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [305];
                assume ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [306];
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [307];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,289,287,307,306,305;
              ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f
              ==> F [308]
              proof
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [309];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [310];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f [311];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,289,287,311,310,310;
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f
              ==> F [312]
              proof
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [313];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [314];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f [315];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,289,287,315,314,313;
              ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f
              ==> F [316]
              proof
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [317];
                assume ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [318];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f [319];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,289,287,319,318,317;
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f
              ==> F [320]
              proof
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [321];
                assume ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [322];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f [323];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,289,287,323,322,321;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 8 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,291,290,289,288,287,292,296,300,304,308,312,316,320;
            F [324]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,283,282,281,280,285,286;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,283,282,281,280,285,324;
          (if ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
              (ring_mul f z1 z2) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_add f
                  (ring_sub f
                   (ring_neg f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))))
                 (ring_pow f
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))
                 2))
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  (ring_mul f z1 z2))
                 2),
                 ring_div f
                 (ring_add f
                  (ring_mul f
                   (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2)))
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))))
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  (ring_mul f z1 z2))
                 3))) =
          NONE [325]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,283,282,281,280,284;
          weierstrass_of_jacobian f
          (ring_add f
           (ring_sub f
            (ring_neg f
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2)))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           2))))
           (ring_pow f
            (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
            (ring_mul f y1 (ring_pow f z2 3)))
           2),
           ring_add f
           (ring_mul f (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           3))
           (ring_mul f
            (ring_sub f
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))
            (ring_add f
             (ring_sub f
              (ring_neg f
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))))
            (ring_pow f
             (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
             (ring_mul f y1 (ring_pow f z2 3)))
            2)))
           (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
           (ring_mul f y1 (ring_pow f z2 3)))),
           ring_mul f
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x1 (ring_pow f z2 2)))
           (ring_mul f z1 z2)) =
          NONE [326]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),14,13,12,11,10,9,8,7,6,5,4,26,25,283,282,281,280,325;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,283,282,281,280,326;
        ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
          ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
        ==> ~(ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> ~(ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f y1 (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> weierstrass_of_jacobian f
            (let r = ring_mul f x1 (ring_pow f z2 2)
             and s = ring_mul f x2 (ring_pow f z1 2)
             and t = ring_mul f y1 (ring_pow f z2 3)
             and u = ring_mul f y2 (ring_pow f z1 3) in
             let v = ring_sub f s r
             and w = ring_sub f u t in
             let x3 =
                 ring_add f
                 (ring_sub f (ring_neg f (ring_pow f v 3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f r (ring_pow f v 2))))
                 (ring_pow f w 2) in
             x3,
             ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
             (ring_mul f
              (ring_sub f (ring_mul f r (ring_pow f v 2)) x3)
             w),
             ring_mul f v (ring_mul f z1 z2)) =
            (let m =
                 ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_add f
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) in
             let y3 =
                 ring_sub f
                 (ring_mul f m
                 (ring_sub f
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                 x3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) in
             SOME (x3,y3)) [327]
        proof
          assume ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                   ring_mul f x2 (ring_pow f (ring_inv f z2) 2)) [328];
          assume ~(ring_mul f x1 (ring_pow f z2 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                   ring_mul f y2 (ring_pow f z1 3)) [329];
          assume ~(ring_mul f x1 (ring_pow f z2 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f y1 (ring_pow f z2 3) =
                   ring_mul f y2 (ring_pow f z1 3)) [330];
          ring_mul f
          (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
          (ring_mul f x1 (ring_pow f z2 2)))
          (ring_mul f z1 z2) =
          ring_0 f
          ==> NONE =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                (ring_inv f
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
               2)
               (ring_add f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                (ring_inv f
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
               (ring_sub f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                2)
               (ring_add f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
               (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [331]
          proof
            assume ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2) =
                   ring_0 f [332];
            ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
            (ring_mul f z1 z2) =
            ring_0 f
            ==> ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                  ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f y1 (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> F [333]
            proof
              assume ring_mul f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                     (ring_mul f z1 z2) =
                     ring_0 f [334];
              assume ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                       ring_mul f x2 (ring_pow f (ring_inv f z2) 2)) [335];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [336];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [337];
              ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> F [338]
              proof
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [339];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [340];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,335,334,340,340;
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> F [341]
              proof
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [342];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [343];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,335,334,343,342;
              ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> F [344]
              proof
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [345];
                assume ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [346];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,335,334,346,345;
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> F [347]
              proof
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [348];
                assume ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [349];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,335,334,349,348;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,337,336,335,334,338,341,344,347;
            F [350]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,330,329,328,332,333;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,330,329,328,332,350;
          ~(ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
            (ring_mul f z1 z2) =
            ring_0 f)
          ==> SOME
              (ring_div f
               (ring_add f
                (ring_sub f
                 (ring_neg f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                2))))
               (ring_pow f
                (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                (ring_mul f y1 (ring_pow f z2 3)))
               2))
               (ring_pow f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                (ring_mul f z1 z2))
               2),
               ring_div f
               (ring_add f
                (ring_mul f
                 (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                3))
               (ring_mul f
                (ring_sub f
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))
                (ring_add f
                 (ring_sub f
                  (ring_neg f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))))
                (ring_pow f
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))
                2)))
               (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
               (ring_mul f y1 (ring_pow f z2 3)))))
               (ring_pow f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                (ring_mul f z1 z2))
               3)) =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                (ring_inv f
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
               2)
               (ring_add f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                (ring_inv f
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
               (ring_sub f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                2)
               (ring_add f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
               (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [351]
          proof
            assume ~(ring_mul f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                     (ring_mul f z1 z2) =
                     ring_0 f) [352];
            ~(ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
              (ring_mul f z1 z2) =
              ring_0 f)
            ==> ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                  ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f y1 (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> ring_div f
                (ring_add f
                 (ring_sub f
                  (ring_neg f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))))
                (ring_pow f
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))
                2))
                (ring_pow f
                 (ring_mul f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 (ring_mul f z1 z2))
                2) =
                ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                2)
                (ring_add f
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                ring_div f
                (ring_add f
                 (ring_mul f
                  (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 3))
                (ring_mul f
                 (ring_sub f
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))
                 (ring_add f
                  (ring_sub f
                   (ring_neg f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))))
                 (ring_pow f
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))
                 2)))
                (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                (ring_mul f y1 (ring_pow f z2 3)))))
                (ring_pow f
                 (ring_mul f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 (ring_mul f z1 z2))
                3) =
                ring_sub f
                (ring_mul f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                (ring_sub f
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                (ring_sub f
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                   (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                  (ring_inv f
                  (ring_sub f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                 2)
                (ring_add f
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) [353]
            proof
              assume ~(ring_mul f
                       (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                       (ring_mul f x1 (ring_pow f z2 2)))
                       (ring_mul f z1 z2) =
                       ring_0 f) [354];
              assume ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                       ring_mul f x2 (ring_pow f (ring_inv f z2) 2)) [355];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [356];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [357];
              ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> ring_div f
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  2) =
                  ring_sub f
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f
                     (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                    (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                   (ring_inv f
                   (ring_sub f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                  2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                  ring_div f
                  (ring_add f
                   (ring_mul f
                    (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))
                   (ring_add f
                    (ring_sub f
                     (ring_neg f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                      (ring_mul f x1 (ring_pow f z2 2)))
                     3))
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))))
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                    (ring_mul f y1 (ring_pow f z2 3)))
                   2)))
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  3) =
                  ring_sub f
                  (ring_mul f
                   (ring_mul f
                    (ring_sub f
                     (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                    (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                   (ring_inv f
                   (ring_sub f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                  (ring_sub f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_sub f
                   (ring_pow f
                    (ring_mul f
                     (ring_sub f
                      (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                     (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                    (ring_inv f
                    (ring_sub f
                     (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                    (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                   2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) [358]
              proof
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [359];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [360];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,355,354,360,360;
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> ring_div f
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  2) =
                  ring_sub f
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f
                     (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                    (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                   (ring_inv f
                   (ring_sub f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                  2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                  ring_div f
                  (ring_add f
                   (ring_mul f
                    (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))
                   (ring_add f
                    (ring_sub f
                     (ring_neg f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                      (ring_mul f x1 (ring_pow f z2 2)))
                     3))
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))))
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                    (ring_mul f y1 (ring_pow f z2 3)))
                   2)))
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  3) =
                  ring_sub f
                  (ring_mul f
                   (ring_mul f
                    (ring_sub f
                     (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                    (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                   (ring_inv f
                   (ring_sub f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                  (ring_sub f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_sub f
                   (ring_pow f
                    (ring_mul f
                     (ring_sub f
                      (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                     (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                    (ring_inv f
                    (ring_sub f
                     (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                    (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                   2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) [361]
              proof
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [362];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [363];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,355,354,363,362;
              ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> ring_div f
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  2) =
                  ring_sub f
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f
                     (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                    (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                   (ring_inv f
                   (ring_sub f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                  2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                  ring_div f
                  (ring_add f
                   (ring_mul f
                    (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))
                   (ring_add f
                    (ring_sub f
                     (ring_neg f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                      (ring_mul f x1 (ring_pow f z2 2)))
                     3))
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))))
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                    (ring_mul f y1 (ring_pow f z2 3)))
                   2)))
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  3) =
                  ring_sub f
                  (ring_mul f
                   (ring_mul f
                    (ring_sub f
                     (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                    (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                   (ring_inv f
                   (ring_sub f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                  (ring_sub f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_sub f
                   (ring_pow f
                    (ring_mul f
                     (ring_sub f
                      (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                     (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                    (ring_inv f
                    (ring_sub f
                     (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                    (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                   2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) [364]
              proof
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [365];
                assume ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [366];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,355,354,366,365;
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> ring_div f
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  2) =
                  ring_sub f
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f
                     (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                    (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                   (ring_inv f
                   (ring_sub f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                  2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                  ring_div f
                  (ring_add f
                   (ring_mul f
                    (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))
                   (ring_add f
                    (ring_sub f
                     (ring_neg f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                      (ring_mul f x1 (ring_pow f z2 2)))
                     3))
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))))
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                    (ring_mul f y1 (ring_pow f z2 3)))
                   2)))
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  3) =
                  ring_sub f
                  (ring_mul f
                   (ring_mul f
                    (ring_sub f
                     (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                    (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                   (ring_inv f
                   (ring_sub f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                  (ring_sub f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_sub f
                   (ring_pow f
                    (ring_mul f
                     (ring_sub f
                      (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                     (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                    (ring_inv f
                    (ring_sub f
                     (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                    (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                   2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) [367]
              proof
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [368];
                assume ~(ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [369];
                !z'''''''''' z''''''''' z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z.
                    z'''''''''' IN ring_carrier f
                    ==> z''''''''' IN ring_carrier f
                    ==> z'''''''' IN ring_carrier f
                    ==> z''''''' IN ring_carrier f
                    ==> z'''''' IN ring_carrier f
                    ==> z''''' IN ring_carrier f
                    ==> z'''' IN ring_carrier f
                    ==> z''' IN ring_carrier f
                    ==> z'' IN ring_carrier f
                    ==> z' IN ring_carrier f
                    ==> z IN ring_carrier f
                    ==> ~num_divides (ring_char f) 8 [370]
                proof
                  let z'''''''''' z''''''''' z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                  assume z'''''''''' IN ring_carrier f [371];
                  assume z''''''''' IN ring_carrier f [372];
                  assume z'''''''' IN ring_carrier f [373];
                  assume z''''''' IN ring_carrier f [374];
                  assume z'''''' IN ring_carrier f [375];
                  assume z''''' IN ring_carrier f [376];
                  assume z'''' IN ring_carrier f [377];
                  assume z''' IN ring_carrier f [378];
                  assume z'' IN ring_carrier f [379];
                  assume z' IN ring_carrier f [380];
                  assume z IN ring_carrier f [381];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,381,380,379,378,377,376,375,374,373,372,371;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,355,354,369,368,370;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,357,356,355,354,358,361,364,367;
            ring_div f
            (ring_add f
             (ring_sub f
              (ring_neg f
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))))
            (ring_pow f
             (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
             (ring_mul f y1 (ring_pow f z2 3)))
            2))
            (ring_pow f
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             (ring_mul f z1 z2))
            2) =
            ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            2)
            (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
            (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
            ring_div f
            (ring_add f
             (ring_mul f (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             3))
            (ring_mul f
             (ring_sub f
              (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              2))
             (ring_add f
              (ring_sub f
               (ring_neg f
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                (ring_mul f x1 (ring_pow f z2 2)))
               3))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              2))))
             (ring_pow f
              (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
              (ring_mul f y1 (ring_pow f z2 3)))
             2)))
            (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
            (ring_mul f y1 (ring_pow f z2 3)))))
            (ring_pow f
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             (ring_mul f z1 z2))
            3) =
            ring_sub f
            (ring_mul f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
            (ring_sub f
             (ring_pow f
              (ring_mul f
               (ring_sub f
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
               (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
              (ring_inv f
              (ring_sub f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
             2)
            (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
            (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
            (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) [382]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,330,329,328,352,353;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,330,329,328,352,382;
          (if ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
              (ring_mul f z1 z2) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_add f
                  (ring_sub f
                   (ring_neg f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))))
                 (ring_pow f
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))
                 2))
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  (ring_mul f z1 z2))
                 2),
                 ring_div f
                 (ring_add f
                  (ring_mul f
                   (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2)))
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))))
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  (ring_mul f z1 z2))
                 3))) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [383]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,330,329,328,331,351;
          weierstrass_of_jacobian f
          (ring_add f
           (ring_sub f
            (ring_neg f
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2)))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           2))))
           (ring_pow f
            (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
            (ring_mul f y1 (ring_pow f z2 3)))
           2),
           ring_add f
           (ring_mul f (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           3))
           (ring_mul f
            (ring_sub f
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))
            (ring_add f
             (ring_sub f
              (ring_neg f
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))))
            (ring_pow f
             (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
             (ring_mul f y1 (ring_pow f z2 3)))
            2)))
           (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
           (ring_mul f y1 (ring_pow f z2 3)))),
           ring_mul f
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x1 (ring_pow f z2 2)))
           (ring_mul f z1 z2)) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [384]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),14,13,12,11,10,9,8,7,6,5,4,26,25,330,329,328,383;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,330,329,328,384;
        weierstrass_of_jacobian f
        (if ring_mul f x1 (ring_pow f z2 2) =
            ring_mul f x2 (ring_pow f z1 2) /\
            ring_mul f y1 (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
         then let v =
                  ring_mul f (ring_of_num f 4)
                  (ring_mul f x1 (ring_pow f y1 2))
              and w =
                  ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                  (ring_mul f a (ring_pow f z1 4)) in
              let x3 =
                  ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 2)) v)
                  (ring_pow f w 2) in
              x3,
              ring_add f
              (ring_mul f (ring_neg f (ring_of_num f 8))
              (ring_pow f y1 4))
              (ring_mul f (ring_sub f v x3) w),
              ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)
         else if ring_mul f x1 (ring_pow f z2 2) =
                 ring_mul f x2 (ring_pow f z1 2) /\
                 ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                 ring_mul f y2 (ring_pow f z1 3)
              then ring_1 f,ring_1 f,ring_0 f
              else let r = ring_mul f x1 (ring_pow f z2 2)
                   and s = ring_mul f x2 (ring_pow f z1 2)
                   and t = ring_mul f y1 (ring_pow f z2 3)
                   and u = ring_mul f y2 (ring_pow f z1 3) in
                   let v = ring_sub f s r
                   and w = ring_sub f u t in
                   let x3 =
                       ring_add f
                       (ring_sub f (ring_neg f (ring_pow f v 3))
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f r (ring_pow f v 2))))
                       (ring_pow f w 2) in
                   x3,
                   ring_add f
                   (ring_mul f (ring_neg f t) (ring_pow f v 3))
                   (ring_mul f
                    (ring_sub f (ring_mul f r (ring_pow f v 2)) x3)
                   w),
                   ring_mul f v (ring_mul f z1 z2)) =
        (if ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
            ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
         then if ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                 ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                 ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                   ring_0 f)
              then let m =
                       ring_mul f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f
                         (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                        2))
                       a)
                       (ring_inv f
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))) in
                   let x3 =
                       ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) in
                   let y3 =
                       ring_sub f
                       (ring_mul f m
                       (ring_sub f
                        (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                       x3))
                       (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) in
                   SOME (x3,y3)
              else NONE
         else let m =
                  ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                  (ring_inv f
                  (ring_sub f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))) in
              let x3 =
                  ring_sub f (ring_pow f m 2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) in
              let y3 =
                  ring_sub f
                  (ring_mul f m
                  (ring_sub f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  x3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) in
              SOME (x3,y3)) [385]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 9 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,27,87,107,158,190,195,214,279,327;
        weierstrass_of_jacobian f
        (if ring_mul f x1 (ring_pow f z2 2) =
            ring_mul f x2 (ring_pow f z1 2) /\
            ring_mul f y1 (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
         then let v =
                  ring_mul f (ring_of_num f 4)
                  (ring_mul f x1 (ring_pow f y1 2))
              and w =
                  ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                  (ring_mul f a (ring_pow f z1 4)) in
              let x3 =
                  ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 2)) v)
                  (ring_pow f w 2) in
              x3,
              ring_add f
              (ring_mul f (ring_neg f (ring_of_num f 8))
              (ring_pow f y1 4))
              (ring_mul f (ring_sub f v x3) w),
              ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)
         else if ring_mul f x1 (ring_pow f z2 2) =
                 ring_mul f x2 (ring_pow f z1 2) /\
                 ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                 ring_mul f y2 (ring_pow f z1 3)
              then ring_1 f,ring_1 f,ring_0 f
              else let r = ring_mul f x1 (ring_pow f z2 2)
                   and s = ring_mul f x2 (ring_pow f z1 2)
                   and t = ring_mul f y1 (ring_pow f z2 3)
                   and u = ring_mul f y2 (ring_pow f z1 3) in
                   let v = ring_sub f s r
                   and w = ring_sub f u t in
                   let x3 =
                       ring_add f
                       (ring_sub f (ring_neg f (ring_pow f v 3))
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f r (ring_pow f v 2))))
                       (ring_pow f w 2) in
                   x3,
                   ring_add f
                   (ring_mul f (ring_neg f t) (ring_pow f v 3))
                   (ring_mul f
                    (ring_sub f (ring_mul f r (ring_pow f v 2)) x3)
                   w),
                   ring_mul f v (ring_mul f z1 z2)) =
        (if ring_div f x1 (ring_pow f z1 2) =
            ring_div f x2 (ring_pow f z2 2)
         then if ring_div f y1 (ring_pow f z1 3) =
                 ring_div f y2 (ring_pow f z2 3) /\
                 ~(ring_div f y1 (ring_pow f z1 3) = ring_0 f)
              then let m =
                       ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f (ring_div f x1 (ring_pow f z1 2))
                        2))
                       a)
                       (ring_mul f (ring_of_num f 2)
                       (ring_div f y1 (ring_pow f z1 3))) in
                   let x3 =
                       ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2)
                       (ring_div f x1 (ring_pow f z1 2))) in
                   let y3 =
                       ring_sub f
                       (ring_mul f m
                       (ring_sub f (ring_div f x1 (ring_pow f z1 2))
                       x3))
                       (ring_div f y1 (ring_pow f z1 3)) in
                   SOME (x3,y3)
              else NONE
         else let m =
                  ring_div f
                  (ring_sub f (ring_div f y2 (ring_pow f z2 3))
                  (ring_div f y1 (ring_pow f z1 3)))
                  (ring_sub f (ring_div f x2 (ring_pow f z2 2))
                  (ring_div f x1 (ring_pow f z1 2))) in
              let x3 =
                  ring_sub f (ring_pow f m 2)
                  (ring_add f (ring_div f x1 (ring_pow f z1 2))
                  (ring_div f x2 (ring_pow f z2 2))) in
              let y3 =
                  ring_sub f
                  (ring_mul f m
                  (ring_sub f (ring_div f x1 (ring_pow f z1 2)) x3))
                  (ring_div f y1 (ring_pow f z1 3)) in
              SOME (x3,y3)) [386]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ring_div; RING_INV_POW]),14,13,12,11,10,9,8,7,6,5,4,26,25,385;
        weierstrass_of_jacobian f
        (if jacobian_eq f (x1,y1,z1) (x2,y2,z2)
         then let v =
                  ring_mul f (ring_of_num f 4)
                  (ring_mul f x1 (ring_pow f y1 2))
              and w =
                  ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                  (ring_mul f a (ring_pow f z1 4)) in
              let x3 =
                  ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 2)) v)
                  (ring_pow f w 2) in
              x3,
              ring_add f
              (ring_mul f (ring_neg f (ring_of_num f 8))
              (ring_pow f y1 4))
              (ring_mul f (ring_sub f v x3) w),
              ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)
         else if jacobian_eq f (jacobian_neg (f,a,b) (x1,y1,z1))
                 (x2,y2,z2)
              then jacobian_0 (f,a,b)
              else let r = ring_mul f x1 (ring_pow f z2 2)
                   and s = ring_mul f x2 (ring_pow f z1 2)
                   and t = ring_mul f y1 (ring_pow f z2 3)
                   and u = ring_mul f y2 (ring_pow f z1 3) in
                   let v = ring_sub f s r
                   and w = ring_sub f u t in
                   let x3 =
                       ring_add f
                       (ring_sub f (ring_neg f (ring_pow f v 3))
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f r (ring_pow f v 2))))
                       (ring_pow f w 2) in
                   x3,
                   ring_add f
                   (ring_mul f (ring_neg f t) (ring_pow f v 3))
                   (ring_mul f
                    (ring_sub f (ring_mul f r (ring_pow f v 2)) x3)
                   w),
                   ring_mul f v (ring_mul f z1 z2)) =
        (if ring_div f x1 (ring_pow f z1 2) =
            ring_div f x2 (ring_pow f z2 2)
         then if ring_div f y1 (ring_pow f z1 3) =
                 ring_div f y2 (ring_pow f z2 3) /\
                 ~(ring_div f y1 (ring_pow f z1 3) = ring_0 f)
              then let m =
                       ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f (ring_div f x1 (ring_pow f z1 2))
                        2))
                       a)
                       (ring_mul f (ring_of_num f 2)
                       (ring_div f y1 (ring_pow f z1 3))) in
                   let x3 =
                       ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2)
                       (ring_div f x1 (ring_pow f z1 2))) in
                   let y3 =
                       ring_sub f
                       (ring_mul f m
                       (ring_sub f (ring_div f x1 (ring_pow f z1 2))
                       x3))
                       (ring_div f y1 (ring_pow f z1 3)) in
                   SOME (x3,y3)
              else NONE
         else let m =
                  ring_div f
                  (ring_sub f (ring_div f y2 (ring_pow f z2 3))
                  (ring_div f y1 (ring_pow f z1 3)))
                  (ring_sub f (ring_div f x2 (ring_pow f z2 2))
                  (ring_div f x1 (ring_pow f z1 2))) in
              let x3 =
                  ring_sub f (ring_pow f m 2)
                  (ring_add f (ring_div f x1 (ring_pow f z1 2))
                  (ring_div f x2 (ring_pow f z2 2))) in
              let y3 =
                  ring_sub f
                  (ring_mul f m
                  (ring_sub f (ring_div f x1 (ring_pow f z1 2)) x3))
                  (ring_div f y1 (ring_pow f z1 3)) in
              SOME (x3,y3)) [387]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [jacobian_eq; jacobian_neg; jacobian_0]),14,13,12,11,10,9,8,7,6,5,4,26,25,386;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [weierstrass_of_jacobian; weierstrass_add]),14,13,12,11,10,9,8,7,6,5,4,26,25,387;
      weierstrass_of_jacobian f
      (if z1 = ring_0 f
       then x2,y2,z2
       else if z2 = ring_0 f
            then x1,y1,z1
            else if jacobian_eq f (x1,y1,z1) (x2,y2,z2)
                 then let v =
                          ring_mul f (ring_of_num f 4)
                          (ring_mul f x1 (ring_pow f y1 2))
                      and w =
                          ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x1 2))
                          (ring_mul f a (ring_pow f z1 4)) in
                      let x3 =
                          ring_add f
                          (ring_mul f (ring_neg f (ring_of_num f 2)) v)
                          (ring_pow f w 2) in
                      x3,
                      ring_add f
                      (ring_mul f (ring_neg f (ring_of_num f 8))
                      (ring_pow f y1 4))
                      (ring_mul f (ring_sub f v x3) w),
                      ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)
                 else if jacobian_eq f
                         (jacobian_neg (f,a,b) (x1,y1,z1))
                         (x2,y2,z2)
                      then jacobian_0 (f,a,b)
                      else let r = ring_mul f x1 (ring_pow f z2 2)
                           and s = ring_mul f x2 (ring_pow f z1 2)
                           and t = ring_mul f y1 (ring_pow f z2 3)
                           and u = ring_mul f y2 (ring_pow f z1 3) in
                           let v = ring_sub f s r
                           and w = ring_sub f u t in
                           let x3 =
                               ring_add f
                               (ring_sub f
                                (ring_neg f (ring_pow f v 3))
                               (ring_mul f (ring_of_num f 2)
                               (ring_mul f r (ring_pow f v 2))))
                               (ring_pow f w 2) in
                           x3,
                           ring_add f
                           (ring_mul f (ring_neg f t) (ring_pow f v 3))
                           (ring_mul f
                            (ring_sub f (ring_mul f r (ring_pow f v 2))
                            x3)
                           w),
                           ring_mul f v (ring_mul f z1 z2)) =
      weierstrass_add (f,a,b)
      (if z1 = ring_0 f
       then NONE
       else SOME
            (ring_div f x1 (ring_pow f z1 2),
             ring_div f y1 (ring_pow f z1 3)))
      (if z2 = ring_0 f
       then NONE
       else SOME
            (ring_div f x2 (ring_pow f z2 2),
             ring_div f y2 (ring_pow f z2 3))) [388]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (MAP_EVERY ASM_CASES_TAC
  [parse_term "z1:A = ring_0 f"; parse_term "z2:A = ring_0 f"]),14,13,12,11,10,9,8,7,6,5,4,15,18,21,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian; jacobian_add]),14,13,12,11,10,9,8,7,6,5,4,388;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(f :(A)ring) a b p1 p1' p2 p1'' p1''' p2'.
      field (f :(A)ring) /\
      ~num_divides (ring_char (f :(A)ring)) 2 /\
      ~num_divides (ring_char (f :(A)ring)) 3 /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      (p1 IN ring_carrier (f :(A)ring) /\
       p1' IN ring_carrier (f :(A)ring) /\
       p2 IN ring_carrier (f :(A)ring)) /\
      p1'' IN ring_carrier (f :(A)ring) /\
      p1''' IN ring_carrier (f :(A)ring) /\
      p2' IN ring_carrier (f :(A)ring)
      ==> weierstrass_of_jacobian (f :(A)ring)
          (jacobian_add ((f :(A)ring),a,b) (p1,p1',p2)
          (p1'',p1''',p2')) =
          weierstrass_add ((f :(A)ring),a,b)
          (weierstrass_of_jacobian (f :(A)ring) (p1,p1',p2))
          (weierstrass_of_jacobian (f :(A)ring) (p1'',p1''',p2')) [389] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "f:A ring";
  parse_term "a:A";
  parse_term "b:A";
  parse_term "x1:A";
  parse_term "y1:A";
  parse_term "z1:A";
  parse_term "x2:A";
  parse_term "y2:A";
  parse_term "z2:A"]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FIELD_CHAR_NOT23; FORALL_PAIR_THM; jacobian_point]),389;
|miz}));;

let JACOBIAN_EQ_ADD = Miz3_inline.prove
 (`!(f:A ring) a b p p' q q'.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_point f p /\ jacobian_point f p' /\
        jacobian_point f q /\ jacobian_point f q' /\
        jacobian_eq f p p' /\ jacobian_eq f q q'
        ==> jacobian_eq f
              (jacobian_add (f,a,b) p q) (jacobian_add (f,a,b) p' q')`,
  ("@binding:EC/jacobian.ml:301:4:JACOBIAN_EQ_ADD:0", {miz|!(f:(A)ring) a b p p' q q'. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
jacobian_point f p /\
jacobian_point f p' /\
jacobian_point f q /\
jacobian_point f q' /\
jacobian_eq f p p' /\
jacobian_eq f q q'
==> jacobian_eq f (jacobian_add (f,a,b) p q)
    (jacobian_add (f,a,b) p' q'))
proof
  let f be (A)ring;
  let a b be A;
  let p p' q q' be A#A#A;
  now [sufficient]
    assume field f [hyp];
    assume ~(ring_char f = 2) [hyp2];
    assume ~(ring_char f = 3) [hyp3];
    assume a IN ring_carrier f [hyp4];
    assume b IN ring_carrier f [hyp5];
    assume jacobian_point f p [hyp6];
    assume jacobian_point f p' [hyp7];
    assume jacobian_point f q [hyp8];
    assume jacobian_point f q' [hyp9];
    thus jacobian_eq f p p' /\ jacobian_eq f q q'
    ==> jacobian_eq f (jacobian_add (f,a,b) p q)
        (jacobian_add (f,a,b) p' q') by ASM_SIMP_TAC [GSYM WEIERSTRASS_OF_JACOBIAN_EQ; JACOBIAN_POINT_ADD; WEIERSTRASS_OF_JACOBIAN_ADD], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
  end;
qed by REPLICATE_TAC 9 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), sufficient;
|miz}));;

let WEIERSTRASS_OF_JACOBIAN_ADD_OF_WEIERSTRASS = Miz3_inline.prove
 (`!(f:A ring) a b p q.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_point f p /\ weierstrass_point f q
        ==> weierstrass_of_jacobian f
             (jacobian_add (f,a,b)
               (jacobian_of_weierstrass f p)
               (jacobian_of_weierstrass f q)) =
            weierstrass_add (f,a,b) p q`,
  ("@binding:EC/jacobian.ml:315:4:WEIERSTRASS_OF_JACOBIAN_ADD_OF_WEIERSTRASS:0", {miz|!(f:(A)ring) a b p q. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_point f p /\
weierstrass_point f q
==> weierstrass_of_jacobian f
    (jacobian_add (f,a,b) (jacobian_of_weierstrass f p)
    (jacobian_of_weierstrass f q)) =
    weierstrass_add (f,a,b) p q) by SIMP_TAC
  [WEIERSTRASS_OF_JACOBIAN_ADD;
  JACOBIAN_OF_WEIERSTRASS_POINT;
  WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS];
|miz}));;

let JACOBIAN_OF_WEIERSTRASS_ADD = Miz3_inline.prove
 (`!(f:A ring) a b p q.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_point f p /\ weierstrass_point f q
        ==> jacobian_eq f
             (jacobian_of_weierstrass f (weierstrass_add (f,a,b) p q))
             (jacobian_add (f,a,b)
               (jacobian_of_weierstrass f p)
               (jacobian_of_weierstrass f q))`,
  ("@binding:EC/jacobian.ml:329:4:JACOBIAN_OF_WEIERSTRASS_ADD:0", {miz|!(f:(A)ring) a b p q. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_point f p /\
weierstrass_point f q
==> jacobian_eq f
    (jacobian_of_weierstrass f (weierstrass_add (f,a,b) p q))
    (jacobian_add (f,a,b) (jacobian_of_weierstrass f p)
    (jacobian_of_weierstrass f q))) by SIMP_TAC
  [GSYM WEIERSTRASS_OF_JACOBIAN_EQ;
  JACOBIAN_OF_WEIERSTRASS_POINT;
  JACOBIAN_POINT_ADD;
  WEIERSTRASS_POINT_ADD;
  WEIERSTRASS_OF_JACOBIAN_ADD;
  WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some simpler variants that don't take such care over special cases.       *)
(* ------------------------------------------------------------------------- *)

let jacobian_add_unexceptional = new_definition
 `jacobian_add_unexceptional (f:A ring,a:A,b:A) (x1,y1,z1) (x2,y2,z2) =
   if z1 = ring_0 f then (x2,y2,z2)
   else if z2 = ring_0 f then (x1,y1,z1)
   else
     let r = ring_mul f x1 (ring_pow f z2 2)
     and s = ring_mul f x2 (ring_pow f z1 2)
     and t = ring_mul f y1 (ring_pow f z2 3)
     and u = ring_mul f y2 (ring_pow f z1 3) in
     let v = ring_sub f s r
     and w = ring_sub f u t in
     let x3 =
         ring_add f
         (ring_sub f (ring_neg f (ring_pow f v 3))
         (ring_mul f (ring_of_num f 2) (ring_mul f r (ring_pow f v 2))))
         (ring_pow f w 2) in
     x3,
     ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
     (ring_mul f (ring_sub f (ring_mul f r (ring_pow f v 2)) x3) w),
     ring_mul f v (ring_mul f z1 z2)`;;

let WEIERSTRASS_OF_JACOBIAN_ADD_UNEXCEPTIONAL = Miz3_inline.prove
 (`!(f:A ring) a b p q.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_point f p /\ jacobian_point f q /\
        ~(jacobian_eq f p q)
        ==> weierstrass_of_jacobian f (jacobian_add_unexceptional (f,a,b) p q) =
            weierstrass_add (f,a,b)
             (weierstrass_of_jacobian f p)
             (weierstrass_of_jacobian f q)`,
  ("@binding:EC/jacobian.ml:370:4:WEIERSTRASS_OF_JACOBIAN_ADD_UNEXCEPTIONAL:0", {miz|!(f :(A)ring) a b p q.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    ~(ring_char (f :(A)ring) = 3) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    jacobian_point (f :(A)ring) p /\
    jacobian_point (f :(A)ring) q /\
    ~jacobian_eq (f :(A)ring) p q
    ==> weierstrass_of_jacobian (f :(A)ring)
        (jacobian_add_unexceptional ((f :(A)ring),a,b) p q) =
        weierstrass_add ((f :(A)ring),a,b)
        (weierstrass_of_jacobian (f :(A)ring) p)
        (weierstrass_of_jacobian (f :(A)ring) q) [1]
proof
  !a b x1 y1 z1 x2 y2 z2 (f :(A)ring).
      field (f :(A)ring) /\
      ~num_divides (ring_char (f :(A)ring)) 2 /\
      ~num_divides (ring_char (f :(A)ring)) 3 /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      (x1 IN ring_carrier (f :(A)ring) /\
       y1 IN ring_carrier (f :(A)ring) /\
       z1 IN ring_carrier (f :(A)ring)) /\
      (x2 IN ring_carrier (f :(A)ring) /\
       y2 IN ring_carrier (f :(A)ring) /\
       z2 IN ring_carrier (f :(A)ring)) /\
      ~jacobian_eq (f :(A)ring) (x1,y1,z1) (x2,y2,z2)
      ==> weierstrass_of_jacobian (f :(A)ring)
          (jacobian_add_unexceptional ((f :(A)ring),a,b) (x1,y1,z1)
          (x2,y2,z2)) =
          weierstrass_add ((f :(A)ring),a,b)
          (weierstrass_of_jacobian (f :(A)ring) (x1,y1,z1))
          (weierstrass_of_jacobian (f :(A)ring) (x2,y2,z2)) [2]
  proof
    let a b x1 y1 z1 x2 y2 z2 be A;
    let f be (A)ring;
    z2 = ring_0 f
    ==> z1 = ring_0 f
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ z1 IN ring_carrier f) /\
    (x2 IN ring_carrier f /\ y2 IN ring_carrier f /\ z2 IN ring_carrier f) /\
    ~((z1 = ring_0 f) = z2 = ring_0 f /\
    ring_mul f x1 (ring_pow f z2 2) = ring_mul f x2 (ring_pow f z1 2) /\
    ring_mul f y1 (ring_pow f z2 3) = ring_mul f y2 (ring_pow f z1 3))
    ==> weierstrass_of_jacobian f
    (if z1 = ring_0 f
     then x2,y2,z2
     else if z2 = ring_0 f
     then x1,y1,z1
     else let r = ring_mul f x1 (ring_pow f z2 2)
         and s = ring_mul f x2 (ring_pow f z1 2)
         and t = ring_mul f y1 (ring_pow f z2 3)
         and u = ring_mul f y2 (ring_pow f z1 3) in
         let v = ring_sub f s r
         and w = ring_sub f u t in
         let x3 =
             ring_add f
             (ring_sub f (ring_neg f (ring_pow f v 3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f r (ring_pow f v 2))))
             (ring_pow f w 2) in
         x3,
         ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
         (ring_mul f (ring_sub f (ring_mul f r (ring_pow f v 2)) x3) w),
         ring_mul f v (ring_mul f z1 z2)) =
    weierstrass_add (f,a,b)
    (if z1 = ring_0 f
     then NONE
     else SOME
    (ring_div f x1 (ring_pow f z1 2),ring_div f y1 (ring_pow f z1 3)))
    (if z2 = ring_0 f
     then NONE
     else SOME
    (ring_div f x2 (ring_pow f z2 2),ring_div f y2 (ring_pow f z2 3))) [3]
    proof
      assume z2 = ring_0 f [4];
      assume z1 = ring_0 f [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [weierstrass_of_jacobian; weierstrass_add]),5,4;
    ~(z2 = ring_0 f)
    ==> z1 = ring_0 f
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ z1 IN ring_carrier f) /\
    (x2 IN ring_carrier f /\ y2 IN ring_carrier f /\ z2 IN ring_carrier f) /\
    ~((z1 = ring_0 f) = z2 = ring_0 f /\
    ring_mul f x1 (ring_pow f z2 2) = ring_mul f x2 (ring_pow f z1 2) /\
    ring_mul f y1 (ring_pow f z2 3) = ring_mul f y2 (ring_pow f z1 3))
    ==> weierstrass_of_jacobian f
    (if z1 = ring_0 f
     then x2,y2,z2
     else if z2 = ring_0 f
     then x1,y1,z1
     else let r = ring_mul f x1 (ring_pow f z2 2)
         and s = ring_mul f x2 (ring_pow f z1 2)
         and t = ring_mul f y1 (ring_pow f z2 3)
         and u = ring_mul f y2 (ring_pow f z1 3) in
         let v = ring_sub f s r
         and w = ring_sub f u t in
         let x3 =
             ring_add f
             (ring_sub f (ring_neg f (ring_pow f v 3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f r (ring_pow f v 2))))
             (ring_pow f w 2) in
         x3,
         ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
         (ring_mul f (ring_sub f (ring_mul f r (ring_pow f v 2)) x3) w),
         ring_mul f v (ring_mul f z1 z2)) =
    weierstrass_add (f,a,b)
    (if z1 = ring_0 f
     then NONE
     else SOME
    (ring_div f x1 (ring_pow f z1 2),ring_div f y1 (ring_pow f z1 3)))
    (if z2 = ring_0 f
     then NONE
     else SOME
    (ring_div f x2 (ring_pow f z2 2),ring_div f y2 (ring_pow f z2 3))) [6]
    proof
      assume ~(z2 = ring_0 f) [7];
      assume z1 = ring_0 f [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [weierstrass_of_jacobian; weierstrass_add]),8,7;
    z2 = ring_0 f
    ==> ~(z1 = ring_0 f)
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ z1 IN ring_carrier f) /\
    (x2 IN ring_carrier f /\ y2 IN ring_carrier f /\ z2 IN ring_carrier f) /\
    ~((z1 = ring_0 f) = z2 = ring_0 f /\
    ring_mul f x1 (ring_pow f z2 2) = ring_mul f x2 (ring_pow f z1 2) /\
    ring_mul f y1 (ring_pow f z2 3) = ring_mul f y2 (ring_pow f z1 3))
    ==> weierstrass_of_jacobian f
    (if z1 = ring_0 f
     then x2,y2,z2
     else if z2 = ring_0 f
     then x1,y1,z1
     else let r = ring_mul f x1 (ring_pow f z2 2)
         and s = ring_mul f x2 (ring_pow f z1 2)
         and t = ring_mul f y1 (ring_pow f z2 3)
         and u = ring_mul f y2 (ring_pow f z1 3) in
         let v = ring_sub f s r
         and w = ring_sub f u t in
         let x3 =
             ring_add f
             (ring_sub f (ring_neg f (ring_pow f v 3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f r (ring_pow f v 2))))
             (ring_pow f w 2) in
         x3,
         ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
         (ring_mul f (ring_sub f (ring_mul f r (ring_pow f v 2)) x3) w),
         ring_mul f v (ring_mul f z1 z2)) =
    weierstrass_add (f,a,b)
    (if z1 = ring_0 f
     then NONE
     else SOME
    (ring_div f x1 (ring_pow f z1 2),ring_div f y1 (ring_pow f z1 3)))
    (if z2 = ring_0 f
     then NONE
     else SOME
    (ring_div f x2 (ring_pow f z2 2),ring_div f y2 (ring_pow f z2 3))) [9]
    proof
      assume z2 = ring_0 f [10];
      assume ~(z1 = ring_0 f) [11];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [weierstrass_of_jacobian; weierstrass_add]),11,10;
    ~(z2 = ring_0 f)
    ==> ~(z1 = ring_0 f)
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ z1 IN ring_carrier f) /\
    (x2 IN ring_carrier f /\ y2 IN ring_carrier f /\ z2 IN ring_carrier f) /\
    ~((z1 = ring_0 f) = z2 = ring_0 f /\
    ring_mul f x1 (ring_pow f z2 2) = ring_mul f x2 (ring_pow f z1 2) /\
    ring_mul f y1 (ring_pow f z2 3) = ring_mul f y2 (ring_pow f z1 3))
    ==> weierstrass_of_jacobian f
    (if z1 = ring_0 f
     then x2,y2,z2
     else if z2 = ring_0 f
     then x1,y1,z1
     else let r = ring_mul f x1 (ring_pow f z2 2)
         and s = ring_mul f x2 (ring_pow f z1 2)
         and t = ring_mul f y1 (ring_pow f z2 3)
         and u = ring_mul f y2 (ring_pow f z1 3) in
         let v = ring_sub f s r
         and w = ring_sub f u t in
         let x3 =
             ring_add f
             (ring_sub f (ring_neg f (ring_pow f v 3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f r (ring_pow f v 2))))
             (ring_pow f w 2) in
         x3,
         ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
         (ring_mul f (ring_sub f (ring_mul f r (ring_pow f v 2)) x3) w),
         ring_mul f v (ring_mul f z1 z2)) =
    weierstrass_add (f,a,b)
    (if z1 = ring_0 f
     then NONE
     else SOME
    (ring_div f x1 (ring_pow f z1 2),ring_div f y1 (ring_pow f z1 3)))
    (if z2 = ring_0 f
     then NONE
     else SOME
    (ring_div f x2 (ring_pow f z2 2),ring_div f y2 (ring_pow f z2 3))) [12]
    proof
      assume ~(z2 = ring_0 f) [13];
      assume ~(z1 = ring_0 f) [14];
      ~(ring_mul f x1 (ring_pow f z2 2) =
        ring_mul f x2 (ring_pow f z1 2) /\
        ring_mul f y1 (ring_pow f z2 3) =
        ring_mul f y2 (ring_pow f z1 3))
      ==> z2 IN ring_carrier f
      ==> y2 IN ring_carrier f
      ==> x2 IN ring_carrier f
      ==> z1 IN ring_carrier f
      ==> y1 IN ring_carrier f
      ==> x1 IN ring_carrier f
      ==> b IN ring_carrier f
      ==> a IN ring_carrier f
      ==> ~num_divides (ring_char f) 3
      ==> ~num_divides (ring_char f) 2
      ==> field f
      ==> weierstrass_of_jacobian f
          (let r = ring_mul f x1 (ring_pow f z2 2)
           and s = ring_mul f x2 (ring_pow f z1 2)
           and t = ring_mul f y1 (ring_pow f z2 3)
           and u = ring_mul f y2 (ring_pow f z1 3) in
           let v = ring_sub f s r
           and w = ring_sub f u t in
           let x3 =
               ring_add f
               (ring_sub f (ring_neg f (ring_pow f v 3))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f r (ring_pow f v 2))))
               (ring_pow f w 2) in
           x3,
           ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
           (ring_mul f (ring_sub f (ring_mul f r (ring_pow f v 2)) x3)
           w),
           ring_mul f v (ring_mul f z1 z2)) =
          (if ring_div f x1 (ring_pow f z1 2) =
              ring_div f x2 (ring_pow f z2 2)
           then if ring_div f y1 (ring_pow f z1 3) =
                   ring_div f y2 (ring_pow f z2 3) /\
                   ~(ring_div f y1 (ring_pow f z1 3) = ring_0 f)
                then let m =
                         ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f (ring_div f x1 (ring_pow f z1 2))
                          2))
                         a)
                         (ring_mul f (ring_of_num f 2)
                         (ring_div f y1 (ring_pow f z1 3))) in
                     let x3 =
                         ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2)
                         (ring_div f x1 (ring_pow f z1 2))) in
                     let y3 =
                         ring_sub f
                         (ring_mul f m
                         (ring_sub f (ring_div f x1 (ring_pow f z1 2))
                         x3))
                         (ring_div f y1 (ring_pow f z1 3)) in
                     SOME (x3,y3)
                else NONE
           else let m =
                    ring_div f
                    (ring_sub f (ring_div f y2 (ring_pow f z2 3))
                    (ring_div f y1 (ring_pow f z1 3)))
                    (ring_sub f (ring_div f x2 (ring_pow f z2 2))
                    (ring_div f x1 (ring_pow f z1 2))) in
                let x3 =
                    ring_sub f (ring_pow f m 2)
                    (ring_add f (ring_div f x1 (ring_pow f z1 2))
                    (ring_div f x2 (ring_pow f z2 2))) in
                let y3 =
                    ring_sub f
                    (ring_mul f m
                    (ring_sub f (ring_div f x1 (ring_pow f z1 2)) x3))
                    (ring_div f y1 (ring_pow f z1 3)) in
                SOME (x3,y3)) [15]
      proof
        assume ~(ring_mul f x1 (ring_pow f z2 2) =
                 ring_mul f x2 (ring_pow f z1 2) /\
                 ring_mul f y1 (ring_pow f z2 3) =
                 ring_mul f y2 (ring_pow f z1 3)) [16];
        assume z2 IN ring_carrier f [17];
        assume y2 IN ring_carrier f [18];
        assume x2 IN ring_carrier f [19];
        assume z1 IN ring_carrier f [20];
        assume y1 IN ring_carrier f [21];
        assume x1 IN ring_carrier f [22];
        assume b IN ring_carrier f [23];
        assume a IN ring_carrier f [24];
        assume ~num_divides (ring_char f) 3 [25];
        assume ~num_divides (ring_char f) 2 [26];
        assume field f [27];
        ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
        ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
        ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f)
        ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
            ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
        ==> weierstrass_of_jacobian f
            (let r = ring_mul f x1 (ring_pow f z2 2)
             and s = ring_mul f x2 (ring_pow f z1 2)
             and t = ring_mul f y1 (ring_pow f z2 3)
             and u = ring_mul f y2 (ring_pow f z1 3) in
             let v = ring_sub f s r
             and w = ring_sub f u t in
             let x3 =
                 ring_add f
                 (ring_sub f (ring_neg f (ring_pow f v 3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f r (ring_pow f v 2))))
                 (ring_pow f w 2) in
             x3,
             ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
             (ring_mul f
              (ring_sub f (ring_mul f r (ring_pow f v 2)) x3)
             w),
             ring_mul f v (ring_mul f z1 z2)) =
            (let m =
                 ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) in
             let y3 =
                 ring_sub f
                 (ring_mul f m
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 x3))
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) in
             SOME (x3,y3)) [28]
        proof
          assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                 ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                 ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                   ring_0 f) [29];
          assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                 ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [30];
          ring_mul f
          (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
          (ring_mul f x1 (ring_pow f z2 2)))
          (ring_mul f z1 z2) =
          ring_0 f
          ==> NONE =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
               2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
               (ring_sub f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [31]
          proof
            assume ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2) =
                   ring_0 f [32];
            ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
            (ring_mul f z1 z2) =
            ring_0 f
            ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f)
            ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f y1 (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> F [33]
            proof
              assume ring_mul f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                     (ring_mul f z1 z2) =
                     ring_0 f [34];
              assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                     ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f) [35];
              assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                     ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [36];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [37];
              ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_0 f)
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> F [38]
              proof
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_0 f) [39];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [40];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [41];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,27,26,25,24,23,22,21,20,19,18,17,36,34,41,40,39;
              ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_0 f)
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
              ==> ~(ring_mul f y1 (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> F [42]
              proof
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_0 f) [43];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [44];
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [45];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,27,26,25,24,23,22,21,20,19,18,17,36,34,45,44,43;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,27,26,25,24,23,22,21,20,19,18,17,37,36,35,34,38,42;
            F [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,27,26,25,24,23,22,21,20,19,18,17,16,30,29,32,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,27,26,25,24,23,22,21,20,19,18,17,16,30,29,32,46;
          ~(ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
            (ring_mul f z1 z2) =
            ring_0 f)
          ==> SOME
              (ring_div f
               (ring_add f
                (ring_sub f
                 (ring_neg f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                2))))
               (ring_pow f
                (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                (ring_mul f y1 (ring_pow f z2 3)))
               2))
               (ring_pow f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                (ring_mul f z1 z2))
               2),
               ring_div f
               (ring_add f
                (ring_mul f
                 (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                3))
               (ring_mul f
                (ring_sub f
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))
                (ring_add f
                 (ring_sub f
                  (ring_neg f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))))
                (ring_pow f
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))
                2)))
               (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
               (ring_mul f y1 (ring_pow f z2 3)))))
               (ring_pow f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                (ring_mul f z1 z2))
               3)) =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
               2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
               (ring_sub f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [47]
          proof
            assume ~(ring_mul f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                     (ring_mul f z1 z2) =
                     ring_0 f) [48];
            ~(ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
              (ring_mul f z1 z2) =
              ring_0 f)
            ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f)
            ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f y1 (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> ring_div f
                (ring_add f
                 (ring_sub f
                  (ring_neg f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))))
                (ring_pow f
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))
                2))
                (ring_pow f
                 (ring_mul f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 (ring_mul f z1 z2))
                2) =
                ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                2)
                (ring_mul f (ring_of_num f 2)
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                ring_div f
                (ring_add f
                 (ring_mul f
                  (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 3))
                (ring_mul f
                 (ring_sub f
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))
                 (ring_add f
                  (ring_sub f
                   (ring_neg f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))))
                 (ring_pow f
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))
                 2)))
                (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                (ring_mul f y1 (ring_pow f z2 3)))))
                (ring_pow f
                 (ring_mul f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 (ring_mul f z1 z2))
                3) =
                ring_sub f
                (ring_mul f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_sub f
                 (ring_pow f
                  (ring_mul f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3)
                    (ring_pow f
                     (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                    2))
                   a)
                  (ring_inv f
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                 2)
                (ring_mul f (ring_of_num f 2)
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [49]
            proof
              assume ~(ring_mul f
                       (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                       (ring_mul f x1 (ring_pow f z2 2)))
                       (ring_mul f z1 z2) =
                       ring_0 f) [50];
              assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                     ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f) [51];
              assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                     ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [52];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [53];
              ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_0 f)
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
              ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                    ring_mul f x2 (ring_pow f z1 2))
              ==> ring_div f
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  2) =
                  ring_sub f
                  (ring_pow f
                   (ring_mul f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f
                      (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                     2))
                    a)
                   (ring_inv f
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                  2)
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                  ring_div f
                  (ring_add f
                   (ring_mul f
                    (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))
                   (ring_add f
                    (ring_sub f
                     (ring_neg f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                      (ring_mul f x1 (ring_pow f z2 2)))
                     3))
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))))
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                    (ring_mul f y1 (ring_pow f z2 3)))
                   2)))
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  3) =
                  ring_sub f
                  (ring_mul f
                   (ring_mul f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f
                      (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                     2))
                    a)
                   (ring_inv f
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                  (ring_sub f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  (ring_sub f
                   (ring_pow f
                    (ring_mul f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f
                       (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                      2))
                     a)
                    (ring_inv f
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                   2)
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [54]
              proof
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_0 f) [55];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [56];
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [57];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,27,26,25,24,23,22,21,20,19,18,17,52,50,57,56,55;
              ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                ring_0 f)
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)
              ==> ~(ring_mul f y1 (ring_pow f z2 3) =
                    ring_mul f y2 (ring_pow f z1 3))
              ==> ring_div f
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  2) =
                  ring_sub f
                  (ring_pow f
                   (ring_mul f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f
                      (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                     2))
                    a)
                   (ring_inv f
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                  2)
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                  ring_div f
                  (ring_add f
                   (ring_mul f
                    (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))
                   (ring_add f
                    (ring_sub f
                     (ring_neg f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                      (ring_mul f x1 (ring_pow f z2 2)))
                     3))
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))))
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                    (ring_mul f y1 (ring_pow f z2 3)))
                   2)))
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  3) =
                  ring_sub f
                  (ring_mul f
                   (ring_mul f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f
                      (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                     2))
                    a)
                   (ring_inv f
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                  (ring_sub f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  (ring_sub f
                   (ring_pow f
                    (ring_mul f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f
                       (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                      2))
                     a)
                    (ring_inv f
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
                   2)
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [58]
              proof
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_0 f) [59];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3) [60];
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [61];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,27,26,25,24,23,22,21,20,19,18,17,52,50,61,60,59;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,27,26,25,24,23,22,21,20,19,18,17,53,52,51,50,54,58;
            ring_div f
            (ring_add f
             (ring_sub f
              (ring_neg f
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))))
            (ring_pow f
             (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
             (ring_mul f y1 (ring_pow f z2 3)))
            2))
            (ring_pow f
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             (ring_mul f z1 z2))
            2) =
            ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            2)
            (ring_mul f (ring_of_num f 2)
            (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
            ring_div f
            (ring_add f
             (ring_mul f (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             3))
            (ring_mul f
             (ring_sub f
              (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              2))
             (ring_add f
              (ring_sub f
               (ring_neg f
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                (ring_mul f x1 (ring_pow f z2 2)))
               3))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              2))))
             (ring_pow f
              (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
              (ring_mul f y1 (ring_pow f z2 3)))
             2)))
            (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
            (ring_mul f y1 (ring_pow f z2 3)))))
            (ring_pow f
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             (ring_mul f z1 z2))
            3) =
            ring_sub f
            (ring_mul f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_sub f
             (ring_pow f
              (ring_mul f
               (ring_add f
                (ring_mul f (ring_of_num f 3)
                (ring_pow f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                2))
               a)
              (ring_inv f
              (ring_mul f (ring_of_num f 2)
              (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
             2)
            (ring_mul f (ring_of_num f 2)
            (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,27,26,25,24,23,22,21,20,19,18,17,16,30,29,48,49;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,27,26,25,24,23,22,21,20,19,18,17,16,30,29,48,62;
          (if ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
              (ring_mul f z1 z2) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_add f
                  (ring_sub f
                   (ring_neg f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))))
                 (ring_pow f
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))
                 2))
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  (ring_mul f z1 z2))
                 2),
                 ring_div f
                 (ring_add f
                  (ring_mul f
                   (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2)))
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))))
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  (ring_mul f z1 z2))
                 3))) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [63]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,27,26,25,24,23,22,21,20,19,18,17,16,30,29,31,47;
          weierstrass_of_jacobian f
          (ring_add f
           (ring_sub f
            (ring_neg f
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2)))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           2))))
           (ring_pow f
            (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
            (ring_mul f y1 (ring_pow f z2 3)))
           2),
           ring_add f
           (ring_mul f (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           3))
           (ring_mul f
            (ring_sub f
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))
            (ring_add f
             (ring_sub f
              (ring_neg f
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))))
            (ring_pow f
             (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
             (ring_mul f y1 (ring_pow f z2 3)))
            2)))
           (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
           (ring_mul f y1 (ring_pow f z2 3)))),
           ring_mul f
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x1 (ring_pow f z2 2)))
           (ring_mul f z1 z2)) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
           (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))))
            2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))) [64]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),14,13,27,26,25,24,23,22,21,20,19,18,17,16,30,29,63;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,27,26,25,24,23,22,21,20,19,18,17,16,30,29,64;
        ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
          ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
          ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f))
        ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
            ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
        ==> weierstrass_of_jacobian f
            (let r = ring_mul f x1 (ring_pow f z2 2)
             and s = ring_mul f x2 (ring_pow f z1 2)
             and t = ring_mul f y1 (ring_pow f z2 3)
             and u = ring_mul f y2 (ring_pow f z1 3) in
             let v = ring_sub f s r
             and w = ring_sub f u t in
             let x3 =
                 ring_add f
                 (ring_sub f (ring_neg f (ring_pow f v 3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f r (ring_pow f v 2))))
                 (ring_pow f w 2) in
             x3,
             ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
             (ring_mul f
              (ring_sub f (ring_mul f r (ring_pow f v 2)) x3)
             w),
             ring_mul f v (ring_mul f z1 z2)) =
            NONE [65]
        proof
          assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                   ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                   ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_0 f)) [66];
          assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                 ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [67];
          ~(ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
            (ring_mul f z1 z2) =
            ring_0 f)
          ==> SOME
              (ring_div f
               (ring_add f
                (ring_sub f
                 (ring_neg f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                2))))
               (ring_pow f
                (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                (ring_mul f y1 (ring_pow f z2 3)))
               2))
               (ring_pow f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                (ring_mul f z1 z2))
               2),
               ring_div f
               (ring_add f
                (ring_mul f
                 (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                3))
               (ring_mul f
                (ring_sub f
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))
                (ring_add f
                 (ring_sub f
                  (ring_neg f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))))
                (ring_pow f
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))
                2)))
               (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
               (ring_mul f y1 (ring_pow f z2 3)))))
               (ring_pow f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                (ring_mul f z1 z2))
               3)) =
              NONE [68]
          proof
            assume ~(ring_mul f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                     (ring_mul f z1 z2) =
                     ring_0 f) [69];
            ~(ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
              (ring_mul f z1 z2) =
              ring_0 f)
            ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) \/
                ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f
            ==> ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f y1 (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> F [70]
            proof
              assume ~(ring_mul f
                       (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                       (ring_mul f x1 (ring_pow f z2 2)))
                       (ring_mul f z1 z2) =
                       ring_0 f) [71];
              assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) \/
                     ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                     ring_0 f [72];
              assume ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                     ring_mul f x2 (ring_pow f (ring_inv f z2) 2) [73];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [74];
              ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2))
              ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                    ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              ==> F [75]
              proof
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [76];
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [77];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,27,26,25,24,23,22,21,20,19,18,17,73,71,77,76;
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
              ==> ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                    ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              ==> F [78]
              proof
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [79];
                assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                         ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) [80];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,27,26,25,24,23,22,21,20,19,18,17,73,71,80,79;
              ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2))
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f
              ==> F [81]
              proof
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [82];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f [83];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,27,26,25,24,23,22,21,20,19,18,17,73,71,83,82;
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
              ==> ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                  ring_0 f
              ==> F [84]
              proof
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [85];
                assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                       ring_0 f [86];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,27,26,25,24,23,22,21,20,19,18,17,73,71,86,85;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,27,26,25,24,23,22,21,20,19,18,17,74,73,72,71,75,78,81,84;
            F [87]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,27,26,25,24,23,22,21,20,19,18,17,16,67,66,69,70;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,27,26,25,24,23,22,21,20,19,18,17,16,67,66,69,87;
          (if ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
              (ring_mul f z1 z2) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_add f
                  (ring_sub f
                   (ring_neg f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))))
                 (ring_pow f
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))
                 2))
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  (ring_mul f z1 z2))
                 2),
                 ring_div f
                 (ring_add f
                  (ring_mul f
                   (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2)))
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))))
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  (ring_mul f z1 z2))
                 3))) =
          NONE [88]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,27,26,25,24,23,22,21,20,19,18,17,16,67,66,68;
          weierstrass_of_jacobian f
          (ring_add f
           (ring_sub f
            (ring_neg f
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2)))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           2))))
           (ring_pow f
            (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
            (ring_mul f y1 (ring_pow f z2 3)))
           2),
           ring_add f
           (ring_mul f (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           3))
           (ring_mul f
            (ring_sub f
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))
            (ring_add f
             (ring_sub f
              (ring_neg f
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))))
            (ring_pow f
             (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
             (ring_mul f y1 (ring_pow f z2 3)))
            2)))
           (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
           (ring_mul f y1 (ring_pow f z2 3)))),
           ring_mul f
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x1 (ring_pow f z2 2)))
           (ring_mul f z1 z2)) =
          NONE [89]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),14,13,27,26,25,24,23,22,21,20,19,18,17,16,67,66,88;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,27,26,25,24,23,22,21,20,19,18,17,16,67,66,89;
        ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
          ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
        ==> weierstrass_of_jacobian f
            (let r = ring_mul f x1 (ring_pow f z2 2)
             and s = ring_mul f x2 (ring_pow f z1 2)
             and t = ring_mul f y1 (ring_pow f z2 3)
             and u = ring_mul f y2 (ring_pow f z1 3) in
             let v = ring_sub f s r
             and w = ring_sub f u t in
             let x3 =
                 ring_add f
                 (ring_sub f (ring_neg f (ring_pow f v 3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f r (ring_pow f v 2))))
                 (ring_pow f w 2) in
             x3,
             ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
             (ring_mul f
              (ring_sub f (ring_mul f r (ring_pow f v 2)) x3)
             w),
             ring_mul f v (ring_mul f z1 z2)) =
            (let m =
                 ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_add f
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) in
             let y3 =
                 ring_sub f
                 (ring_mul f m
                 (ring_sub f
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                 x3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) in
             SOME (x3,y3)) [90]
        proof
          assume ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                   ring_mul f x2 (ring_pow f (ring_inv f z2) 2)) [91];
          ring_mul f
          (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
          (ring_mul f x1 (ring_pow f z2 2)))
          (ring_mul f z1 z2) =
          ring_0 f
          ==> NONE =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                (ring_inv f
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
               2)
               (ring_add f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                (ring_inv f
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
               (ring_sub f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                2)
               (ring_add f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
               (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [92]
          proof
            assume ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2) =
                   ring_0 f [93];
            ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
            (ring_mul f z1 z2) =
            ring_0 f
            ==> ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                  ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f y1 (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> F [94]
            proof
              assume ring_mul f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                     (ring_mul f z1 z2) =
                     ring_0 f [95];
              assume ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                       ring_mul f x2 (ring_pow f (ring_inv f z2) 2)) [96];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [97];
              ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2))
              ==> F [98]
              proof
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [99];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,27,26,25,24,23,22,21,20,19,18,17,96,95,99;
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
              ==> F [100]
              proof
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [101];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,27,26,25,24,23,22,21,20,19,18,17,96,95,101;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,27,26,25,24,23,22,21,20,19,18,17,97,96,95,98,100;
            F [102]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,27,26,25,24,23,22,21,20,19,18,17,16,91,93,94;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,27,26,25,24,23,22,21,20,19,18,17,16,91,93,102;
          ~(ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
            (ring_mul f z1 z2) =
            ring_0 f)
          ==> SOME
              (ring_div f
               (ring_add f
                (ring_sub f
                 (ring_neg f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                2))))
               (ring_pow f
                (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                (ring_mul f y1 (ring_pow f z2 3)))
               2))
               (ring_pow f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                (ring_mul f z1 z2))
               2),
               ring_div f
               (ring_add f
                (ring_mul f
                 (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                3))
               (ring_mul f
                (ring_sub f
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))
                (ring_add f
                 (ring_sub f
                  (ring_neg f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))))
                (ring_pow f
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))
                2)))
               (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
               (ring_mul f y1 (ring_pow f z2 3)))))
               (ring_pow f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f z2 2)))
                (ring_mul f z1 z2))
               3)) =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                (ring_inv f
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
               2)
               (ring_add f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_sub f
                  (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                (ring_inv f
                (ring_sub f
                 (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
               (ring_sub f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                2)
               (ring_add f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
               (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [103]
          proof
            assume ~(ring_mul f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                     (ring_mul f z1 z2) =
                     ring_0 f) [104];
            ~(ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
              (ring_mul f z1 z2) =
              ring_0 f)
            ==> ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                  ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            ==> ~(ring_mul f x1 (ring_pow f z2 2) =
                  ring_mul f x2 (ring_pow f z1 2)) \/
                ~(ring_mul f y1 (ring_pow f z2 3) =
                  ring_mul f y2 (ring_pow f z1 3))
            ==> ring_div f
                (ring_add f
                 (ring_sub f
                  (ring_neg f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 2))))
                (ring_pow f
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))
                2))
                (ring_pow f
                 (ring_mul f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 (ring_mul f z1 z2))
                2) =
                ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                2)
                (ring_add f
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                ring_div f
                (ring_add f
                 (ring_mul f
                  (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 3))
                (ring_mul f
                 (ring_sub f
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))
                 (ring_add f
                  (ring_sub f
                   (ring_neg f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))))
                 (ring_pow f
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))
                 2)))
                (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                (ring_mul f y1 (ring_pow f z2 3)))))
                (ring_pow f
                 (ring_mul f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f z2 2)))
                 (ring_mul f z1 z2))
                3) =
                ring_sub f
                (ring_mul f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                 (ring_inv f
                 (ring_sub f
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                (ring_sub f
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                (ring_sub f
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                   (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                  (ring_inv f
                  (ring_sub f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                 2)
                (ring_add f
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) [105]
            proof
              assume ~(ring_mul f
                       (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                       (ring_mul f x1 (ring_pow f z2 2)))
                       (ring_mul f z1 z2) =
                       ring_0 f) [106];
              assume ~(ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
                       ring_mul f x2 (ring_pow f (ring_inv f z2) 2)) [107];
              assume ~(ring_mul f x1 (ring_pow f z2 2) =
                       ring_mul f x2 (ring_pow f z1 2)) \/
                     ~(ring_mul f y1 (ring_pow f z2 3) =
                       ring_mul f y2 (ring_pow f z1 3)) [108];
              ~(ring_mul f x1 (ring_pow f z2 2) =
                ring_mul f x2 (ring_pow f z1 2))
              ==> ring_div f
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  2) =
                  ring_sub f
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f
                     (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                    (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                   (ring_inv f
                   (ring_sub f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                  2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                  ring_div f
                  (ring_add f
                   (ring_mul f
                    (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))
                   (ring_add f
                    (ring_sub f
                     (ring_neg f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                      (ring_mul f x1 (ring_pow f z2 2)))
                     3))
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))))
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                    (ring_mul f y1 (ring_pow f z2 3)))
                   2)))
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  3) =
                  ring_sub f
                  (ring_mul f
                   (ring_mul f
                    (ring_sub f
                     (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                    (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                   (ring_inv f
                   (ring_sub f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                  (ring_sub f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_sub f
                   (ring_pow f
                    (ring_mul f
                     (ring_sub f
                      (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                     (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                    (ring_inv f
                    (ring_sub f
                     (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                    (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                   2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) [109]
              proof
                assume ~(ring_mul f x1 (ring_pow f z2 2) =
                         ring_mul f x2 (ring_pow f z1 2)) [110];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,27,26,25,24,23,22,21,20,19,18,17,107,106,110;
              ~(ring_mul f y1 (ring_pow f z2 3) =
                ring_mul f y2 (ring_pow f z1 3))
              ==> ring_div f
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  2) =
                  ring_sub f
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f
                     (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                    (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                   (ring_inv f
                   (ring_sub f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                  2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
                  ring_div f
                  (ring_add f
                   (ring_mul f
                    (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))
                   (ring_add f
                    (ring_sub f
                     (ring_neg f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                      (ring_mul f x1 (ring_pow f z2 2)))
                     3))
                    (ring_mul f (ring_of_num f 2)
                    (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    2))))
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                    (ring_mul f y1 (ring_pow f z2 3)))
                   2)))
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))))
                  (ring_pow f
                   (ring_mul f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   (ring_mul f z1 z2))
                  3) =
                  ring_sub f
                  (ring_mul f
                   (ring_mul f
                    (ring_sub f
                     (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                    (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                   (ring_inv f
                   (ring_sub f
                    (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                  (ring_sub f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_sub f
                   (ring_pow f
                    (ring_mul f
                     (ring_sub f
                      (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                     (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                    (ring_inv f
                    (ring_sub f
                     (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                    (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
                   2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) [111]
              proof
                assume ~(ring_mul f y1 (ring_pow f z2 3) =
                         ring_mul f y2 (ring_pow f z1 3)) [112];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,27,26,25,24,23,22,21,20,19,18,17,107,106,112;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,27,26,25,24,23,22,21,20,19,18,17,108,107,106,109,111;
            ring_div f
            (ring_add f
             (ring_sub f
              (ring_neg f
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))))
            (ring_pow f
             (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
             (ring_mul f y1 (ring_pow f z2 3)))
            2))
            (ring_pow f
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             (ring_mul f z1 z2))
            2) =
            ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            2)
            (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
            (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) /\
            ring_div f
            (ring_add f
             (ring_mul f (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             3))
            (ring_mul f
             (ring_sub f
              (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              2))
             (ring_add f
              (ring_sub f
               (ring_neg f
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                (ring_mul f x1 (ring_pow f z2 2)))
               3))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              2))))
             (ring_pow f
              (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
              (ring_mul f y1 (ring_pow f z2 3)))
             2)))
            (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
            (ring_mul f y1 (ring_pow f z2 3)))))
            (ring_pow f
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             (ring_mul f z1 z2))
            3) =
            ring_sub f
            (ring_mul f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
            (ring_sub f
             (ring_pow f
              (ring_mul f
               (ring_sub f
                (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
               (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
              (ring_inv f
              (ring_sub f
               (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
              (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
             2)
            (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
            (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
            (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) [113]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,27,26,25,24,23,22,21,20,19,18,17,16,91,104,105;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,27,26,25,24,23,22,21,20,19,18,17,16,91,104,113;
          (if ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
              (ring_mul f z1 z2) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_add f
                  (ring_sub f
                   (ring_neg f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  2))))
                 (ring_pow f
                  (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                  (ring_mul f y1 (ring_pow f z2 3)))
                 2))
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  (ring_mul f z1 z2))
                 2),
                 ring_div f
                 (ring_add f
                  (ring_mul f
                   (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  3))
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))
                  (ring_add f
                   (ring_sub f
                    (ring_neg f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                     (ring_mul f x1 (ring_pow f z2 2)))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                    (ring_mul f x1 (ring_pow f z2 2)))
                   2))))
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                   (ring_mul f y1 (ring_pow f z2 3)))
                  2)))
                 (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                 (ring_mul f y1 (ring_pow f z2 3)))))
                 (ring_pow f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                   (ring_mul f x1 (ring_pow f z2 2)))
                  (ring_mul f z1 z2))
                 3))) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [114]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,27,26,25,24,23,22,21,20,19,18,17,16,91,92,103;
          weierstrass_of_jacobian f
          (ring_add f
           (ring_sub f
            (ring_neg f
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2)))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           2))))
           (ring_pow f
            (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
            (ring_mul f y1 (ring_pow f z2 3)))
           2),
           ring_add f
           (ring_mul f (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           3))
           (ring_mul f
            (ring_sub f
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))
            (ring_add f
             (ring_sub f
              (ring_neg f
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))))
            (ring_pow f
             (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
             (ring_mul f y1 (ring_pow f z2 3)))
            2)))
           (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
           (ring_mul f y1 (ring_pow f z2 3)))),
           ring_mul f
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x1 (ring_pow f z2 2)))
           (ring_mul f z1 z2)) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
            (ring_inv f
            (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
           (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
             (ring_inv f
             (ring_sub f (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
             (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))))
            2)
           (ring_add f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))))))
           (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [115]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),14,13,27,26,25,24,23,22,21,20,19,18,17,16,91,114;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,27,26,25,24,23,22,21,20,19,18,17,16,91,115;
        weierstrass_of_jacobian f
        (let r = ring_mul f x1 (ring_pow f z2 2)
         and s = ring_mul f x2 (ring_pow f z1 2)
         and t = ring_mul f y1 (ring_pow f z2 3)
         and u = ring_mul f y2 (ring_pow f z1 3) in
         let v = ring_sub f s r
         and w = ring_sub f u t in
         let x3 =
             ring_add f
             (ring_sub f (ring_neg f (ring_pow f v 3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f r (ring_pow f v 2))))
             (ring_pow f w 2) in
         x3,
         ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
         (ring_mul f (ring_sub f (ring_mul f r (ring_pow f v 2)) x3) w),
         ring_mul f v (ring_mul f z1 z2)) =
        (if ring_mul f x1 (ring_pow f (ring_inv f z1) 2) =
            ring_mul f x2 (ring_pow f (ring_inv f z2) 2)
         then if ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                 ring_mul f y2 (ring_pow f (ring_inv f z2) 3) /\
                 ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                   ring_0 f)
              then let m =
                       ring_mul f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f
                         (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                        2))
                       a)
                       (ring_inv f
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)))) in
                   let x3 =
                       ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) in
                   let y3 =
                       ring_sub f
                       (ring_mul f m
                       (ring_sub f
                        (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                       x3))
                       (ring_mul f y2 (ring_pow f (ring_inv f z2) 3)) in
                   SOME (x3,y3)
              else NONE
         else let m =
                  ring_mul f
                  (ring_sub f
                   (ring_mul f y2 (ring_pow f (ring_inv f z2) 3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))
                  (ring_inv f
                  (ring_sub f
                   (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2)))) in
              let x3 =
                  ring_sub f (ring_pow f m 2)
                  (ring_add f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  (ring_mul f x2 (ring_pow f (ring_inv f z2) 2))) in
              let y3 =
                  ring_sub f
                  (ring_mul f m
                  (ring_sub f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  x3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) in
              SOME (x3,y3)) [116]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,27,26,25,24,23,22,21,20,19,18,17,16,28,65,90;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ring_div; RING_INV_POW]),14,13,27,26,25,24,23,22,21,20,19,18,17,16,116;
      field f /\
      ~num_divides (ring_char f) 2 /\
      ~num_divides (ring_char f) 3 /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       z1 IN ring_carrier f) /\
      (x2 IN ring_carrier f /\
       y2 IN ring_carrier f /\
       z2 IN ring_carrier f) /\
      ~(ring_mul f x1 (ring_pow f z2 2) =
        ring_mul f x2 (ring_pow f z1 2) /\
        ring_mul f y1 (ring_pow f z2 3) =
        ring_mul f y2 (ring_pow f z1 3))
      ==> weierstrass_of_jacobian f
          (let r = ring_mul f x1 (ring_pow f z2 2)
           and s = ring_mul f x2 (ring_pow f z1 2)
           and t = ring_mul f y1 (ring_pow f z2 3)
           and u = ring_mul f y2 (ring_pow f z1 3) in
           let v = ring_sub f s r
           and w = ring_sub f u t in
           let x3 =
               ring_add f
               (ring_sub f (ring_neg f (ring_pow f v 3))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f r (ring_pow f v 2))))
               (ring_pow f w 2) in
           x3,
           ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
           (ring_mul f (ring_sub f (ring_mul f r (ring_pow f v 2)) x3)
           w),
           ring_mul f v (ring_mul f z1 z2)) =
          (if ring_div f x1 (ring_pow f z1 2) =
              ring_div f x2 (ring_pow f z2 2)
           then if ring_div f y1 (ring_pow f z1 3) =
                   ring_div f y2 (ring_pow f z2 3) /\
                   ~(ring_div f y1 (ring_pow f z1 3) = ring_0 f)
                then let m =
                         ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f (ring_div f x1 (ring_pow f z1 2))
                          2))
                         a)
                         (ring_mul f (ring_of_num f 2)
                         (ring_div f y1 (ring_pow f z1 3))) in
                     let x3 =
                         ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2)
                         (ring_div f x1 (ring_pow f z1 2))) in
                     let y3 =
                         ring_sub f
                         (ring_mul f m
                         (ring_sub f (ring_div f x1 (ring_pow f z1 2))
                         x3))
                         (ring_div f y1 (ring_pow f z1 3)) in
                     SOME (x3,y3)
                else NONE
           else let m =
                    ring_div f
                    (ring_sub f (ring_div f y2 (ring_pow f z2 3))
                    (ring_div f y1 (ring_pow f z1 3)))
                    (ring_sub f (ring_div f x2 (ring_pow f z2 2))
                    (ring_div f x1 (ring_pow f z1 2))) in
                let x3 =
                    ring_sub f (ring_pow f m 2)
                    (ring_add f (ring_div f x1 (ring_pow f z1 2))
                    (ring_div f x2 (ring_pow f z2 2))) in
                let y3 =
                    ring_sub f
                    (ring_mul f m
                    (ring_sub f (ring_div f x1 (ring_pow f z1 2)) x3))
                    (ring_div f y1 (ring_pow f z1 3)) in
                SOME (x3,y3)) [117]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),14,13,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [weierstrass_of_jacobian; weierstrass_add]),14,13,117;
    field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ z1 IN ring_carrier f) /\
    (x2 IN ring_carrier f /\ y2 IN ring_carrier f /\ z2 IN ring_carrier f) /\
    ~((z1 = ring_0 f) = z2 = ring_0 f /\
    ring_mul f x1 (ring_pow f z2 2) = ring_mul f x2 (ring_pow f z1 2) /\
    ring_mul f y1 (ring_pow f z2 3) = ring_mul f y2 (ring_pow f z1 3))
    ==> weierstrass_of_jacobian f
    (if z1 = ring_0 f
     then x2,y2,z2
     else if z2 = ring_0 f
     then x1,y1,z1
     else let r = ring_mul f x1 (ring_pow f z2 2)
         and s = ring_mul f x2 (ring_pow f z1 2)
         and t = ring_mul f y1 (ring_pow f z2 3)
         and u = ring_mul f y2 (ring_pow f z1 3) in
         let v = ring_sub f s r
         and w = ring_sub f u t in
         let x3 =
             ring_add f
             (ring_sub f (ring_neg f (ring_pow f v 3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f r (ring_pow f v 2))))
             (ring_pow f w 2) in
         x3,
         ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
         (ring_mul f (ring_sub f (ring_mul f r (ring_pow f v 2)) x3) w),
         ring_mul f v (ring_mul f z1 z2)) =
    weierstrass_add (f,a,b)
    (if z1 = ring_0 f
     then NONE
     else SOME
    (ring_div f x1 (ring_pow f z1 2),ring_div f y1 (ring_pow f z1 3)))
    (if z2 = ring_0 f
     then NONE
     else SOME
    (ring_div f x2 (ring_pow f z2 2),ring_div f y2 (ring_pow f z2 3))) [118] by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC
  [parse_term "z1:A = ring_0 f"; parse_term "z2:A = ring_0 f"]),3,6,9,12;
    field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ z1 IN ring_carrier f) /\
    (x2 IN ring_carrier f /\ y2 IN ring_carrier f /\ z2 IN ring_carrier f) /\
    ~jacobian_eq f (x1,y1,z1) (x2,y2,z2)
    ==> weierstrass_of_jacobian f
    (if z1 = ring_0 f
     then x2,y2,z2
     else if z2 = ring_0 f
     then x1,y1,z1
     else let r = ring_mul f x1 (ring_pow f z2 2)
         and s = ring_mul f x2 (ring_pow f z1 2)
         and t = ring_mul f y1 (ring_pow f z2 3)
         and u = ring_mul f y2 (ring_pow f z1 3) in
         let v = ring_sub f s r
         and w = ring_sub f u t in
         let x3 =
             ring_add f
             (ring_sub f (ring_neg f (ring_pow f v 3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f r (ring_pow f v 2))))
             (ring_pow f w 2) in
         x3,
         ring_add f (ring_mul f (ring_neg f t) (ring_pow f v 3))
         (ring_mul f (ring_sub f (ring_mul f r (ring_pow f v 2)) x3) w),
         ring_mul f v (ring_mul f z1 z2)) =
    weierstrass_add (f,a,b)
    (if z1 = ring_0 f
     then NONE
     else SOME
    (ring_div f x1 (ring_pow f z1 2),ring_div f y1 (ring_pow f z1 3)))
    (if z2 = ring_0 f
     then NONE
     else SOME
    (ring_div f x2 (ring_pow f z2 2),ring_div f y2 (ring_pow f z2 3))) [119]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [jacobian_eq]),118;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [weierstrass_of_jacobian; jacobian_add_unexceptional]),119;
  !(f :(A)ring) a b p1 p1' p2 p1'' p1''' p2'.
      field (f :(A)ring) /\
      ~num_divides (ring_char (f :(A)ring)) 2 /\
      ~num_divides (ring_char (f :(A)ring)) 3 /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      (p1 IN ring_carrier (f :(A)ring) /\
       p1' IN ring_carrier (f :(A)ring) /\
       p2 IN ring_carrier (f :(A)ring)) /\
      (p1'' IN ring_carrier (f :(A)ring) /\
       p1''' IN ring_carrier (f :(A)ring) /\
       p2' IN ring_carrier (f :(A)ring)) /\
      ~jacobian_eq (f :(A)ring) (p1,p1',p2) (p1'',p1''',p2')
      ==> weierstrass_of_jacobian (f :(A)ring)
          (jacobian_add_unexceptional ((f :(A)ring),a,b) (p1,p1',p2)
          (p1'',p1''',p2')) =
          weierstrass_add ((f :(A)ring),a,b)
          (weierstrass_of_jacobian (f :(A)ring) (p1,p1',p2))
          (weierstrass_of_jacobian (f :(A)ring) (p1'',p1''',p2')) [120] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "f:A ring";
  parse_term "a:A";
  parse_term "b:A";
  parse_term "x1:A";
  parse_term "y1:A";
  parse_term "z1:A";
  parse_term "x2:A";
  parse_term "y2:A";
  parse_term "z2:A"]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FIELD_CHAR_NOT23; FORALL_PAIR_THM; jacobian_point]),120;
|miz}));;

let jacobian_double_unexceptional = new_definition
 `jacobian_double_unexceptional (f:A ring,a:A,b:A) (x1,y1,z1) =
     let v = ring_mul f (ring_of_num f 4) (ring_mul f x1 (ring_pow f y1 2))
     and w =
       ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
       (ring_mul f a (ring_pow f z1 4)) in
     let x3 =
       ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
       (ring_pow f w 2) in
     x3,
     ring_add f (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
     (ring_mul f (ring_sub f v x3) w),
     ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)`;;

let WEIERSTRASS_OF_JACOBIAN_DOUBLE_UNEXCEPTIONAL = Miz3_inline.prove
 (`!(f:A ring) a b p.
      field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
      a IN ring_carrier f /\ b IN ring_carrier f /\
      jacobian_point f p
      ==> weierstrass_of_jacobian f (jacobian_double_unexceptional (f,a,b) p) =
          weierstrass_add (f,a,b)
           (weierstrass_of_jacobian f p)
           (weierstrass_of_jacobian f p)`,
  ("@binding:EC/jacobian.ml:414:4:WEIERSTRASS_OF_JACOBIAN_DOUBLE_UNEXCEPTIONAL:0", {miz|!(f :(A)ring) a b p.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    ~(ring_char (f :(A)ring) = 3) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    jacobian_point (f :(A)ring) p
    ==> weierstrass_of_jacobian (f :(A)ring)
        (jacobian_double_unexceptional ((f :(A)ring),a,b) p) =
        weierstrass_add ((f :(A)ring),a,b)
        (weierstrass_of_jacobian (f :(A)ring) p)
        (weierstrass_of_jacobian (f :(A)ring) p) [1]
proof
  !a b x1 y1 z1 (f :(A)ring).
      field (f :(A)ring) /\
      ~num_divides (ring_char (f :(A)ring)) 2 /\
      ~num_divides (ring_char (f :(A)ring)) 3 /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      x1 IN ring_carrier (f :(A)ring) /\
      y1 IN ring_carrier (f :(A)ring) /\
      z1 IN ring_carrier (f :(A)ring)
      ==> weierstrass_of_jacobian (f :(A)ring)
          (jacobian_double_unexceptional ((f :(A)ring),a,b) (x1,y1,z1)) =
          weierstrass_add ((f :(A)ring),a,b)
          (weierstrass_of_jacobian (f :(A)ring) (x1,y1,z1))
          (weierstrass_of_jacobian (f :(A)ring) (x1,y1,z1)) [2]
  proof
    let a b x1 y1 z1 be A;
    let f be (A)ring;
    z1 = ring_0 f
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    x1 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    z1 IN ring_carrier f
    ==> weierstrass_of_jacobian f
    (let v = ring_mul f (ring_of_num f 4) (ring_mul f x1 (ring_pow f y1 2))
    and w =
    ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
    (ring_mul f a (ring_pow f z1 4)) in
    let x3 =
    ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
    (ring_pow f w 2) in
    x3,
    ring_add f (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
    (ring_mul f (ring_sub f v x3) w),
    ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
    weierstrass_add (f,a,b)
    (if z1 = ring_0 f
     then NONE
     else SOME
    (ring_div f x1 (ring_pow f z1 2),ring_div f y1 (ring_pow f z1 3)))
    (if z1 = ring_0 f
     then NONE
     else SOME
    (ring_div f x1 (ring_pow f z1 2),ring_div f y1 (ring_pow f z1 3))) [3]
    proof
      assume z1 = ring_0 f [4];
      ring_0 f IN ring_carrier f
      ==> y1 IN ring_carrier f
      ==> x1 IN ring_carrier f
      ==> b IN ring_carrier f
      ==> a IN ring_carrier f
      ==> ~num_divides (ring_char f) 3
      ==> ~num_divides (ring_char f) 2
      ==> field f
      ==> weierstrass_of_jacobian f
          (let v =
               ring_mul f (ring_of_num f 4)
               (ring_mul f x1 (ring_pow f y1 2))
           and w =
               ring_add f
               (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f (ring_0 f) 4)) in
           let x3 =
               ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
               (ring_pow f w 2) in
           x3,
           ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 8))
           (ring_pow f y1 4))
           (ring_mul f (ring_sub f v x3) w),
           ring_mul f (ring_of_num f 2) (ring_mul f y1 (ring_0 f))) =
          NONE [5]
      proof
        assume ring_0 f IN ring_carrier f [6];
        assume y1 IN ring_carrier f [7];
        assume x1 IN ring_carrier f [8];
        assume b IN ring_carrier f [9];
        assume a IN ring_carrier f [10];
        assume ~num_divides (ring_char f) 3 [11];
        assume ~num_divides (ring_char f) 2 [12];
        assume field f [13];
        ~(ring_mul f (ring_of_num f 2) (ring_mul f y1 (ring_0 f)) =
          ring_0 f)
        ==> SOME
            (ring_div f
             (ring_add f
              (ring_mul f (ring_neg f (ring_of_num f 2))
              (ring_mul f (ring_of_num f 4)
              (ring_mul f x1 (ring_pow f y1 2))))
             (ring_pow f
              (ring_add f
               (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
              (ring_mul f a (ring_pow f (ring_0 f) 4)))
             2))
             (ring_pow f
              (ring_mul f (ring_of_num f 2) (ring_mul f y1 (ring_0 f)))
             2),
             ring_div f
             (ring_add f
              (ring_mul f (ring_neg f (ring_of_num f 8))
              (ring_pow f y1 4))
             (ring_mul f
              (ring_sub f
               (ring_mul f (ring_of_num f 4)
               (ring_mul f x1 (ring_pow f y1 2)))
              (ring_add f
               (ring_mul f (ring_neg f (ring_of_num f 2))
               (ring_mul f (ring_of_num f 4)
               (ring_mul f x1 (ring_pow f y1 2))))
              (ring_pow f
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f (ring_0 f) 4)))
              2)))
             (ring_add f
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f a (ring_pow f (ring_0 f) 4)))))
             (ring_pow f
              (ring_mul f (ring_of_num f 2) (ring_mul f y1 (ring_0 f)))
             3)) =
            NONE [14]
        proof
          assume ~(ring_mul f (ring_of_num f 2)
                   (ring_mul f y1 (ring_0 f)) =
                   ring_0 f) [15];
          F [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),4,13,12,11,10,9,8,7,6,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),4,13,12,11,10,9,8,7,6,15,16;
        (if ring_mul f (ring_of_num f 2) (ring_mul f y1 (ring_0 f)) =
            ring_0 f
         then NONE
         else SOME
              (ring_div f
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 2))
                (ring_mul f (ring_of_num f 4)
                (ring_mul f x1 (ring_pow f y1 2))))
               (ring_pow f
                (ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                (ring_mul f a (ring_pow f (ring_0 f) 4)))
               2))
               (ring_pow f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y1 (ring_0 f)))
               2),
               ring_div f
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 8))
                (ring_pow f y1 4))
               (ring_mul f
                (ring_sub f
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2)))
                (ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2))
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2))))
                (ring_pow f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f (ring_0 f) 4)))
                2)))
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f (ring_0 f) 4)))))
               (ring_pow f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y1 (ring_0 f)))
               3))) =
        NONE [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),4,13,12,11,10,9,8,7,6,14;
        weierstrass_of_jacobian f
        (ring_add f
         (ring_mul f (ring_neg f (ring_of_num f 2))
         (ring_mul f (ring_of_num f 4)
         (ring_mul f x1 (ring_pow f y1 2))))
         (ring_pow f
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
          (ring_mul f a (ring_pow f (ring_0 f) 4)))
         2),
         ring_add f
         (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
         (ring_mul f
          (ring_sub f
           (ring_mul f (ring_of_num f 4)
           (ring_mul f x1 (ring_pow f y1 2)))
          (ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 2))
           (ring_mul f (ring_of_num f 4)
           (ring_mul f x1 (ring_pow f y1 2))))
          (ring_pow f
           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_mul f a (ring_pow f (ring_0 f) 4)))
          2)))
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
         (ring_mul f a (ring_pow f (ring_0 f) 4)))),
         ring_mul f (ring_of_num f 2) (ring_mul f y1 (ring_0 f))) =
        NONE [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),4,13,12,11,10,9,8,7,6,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),4,13,12,11,10,9,8,7,6,18;
      field f /\
      ~num_divides (ring_char f) 2 /\
      ~num_divides (ring_char f) 3 /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      x1 IN ring_carrier f /\
      y1 IN ring_carrier f /\
      ring_0 f IN ring_carrier f
      ==> weierstrass_of_jacobian f
          (let v =
               ring_mul f (ring_of_num f 4)
               (ring_mul f x1 (ring_pow f y1 2))
           and w =
               ring_add f
               (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f (ring_0 f) 4)) in
           let x3 =
               ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
               (ring_pow f w 2) in
           x3,
           ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 8))
           (ring_pow f y1 4))
           (ring_mul f (ring_sub f v x3) w),
           ring_mul f (ring_of_num f 2) (ring_mul f y1 (ring_0 f))) =
          NONE [19] by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [weierstrass_of_jacobian; weierstrass_add]),4,19;
    ~(z1 = ring_0 f)
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    x1 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    z1 IN ring_carrier f
    ==> weierstrass_of_jacobian f
    (let v = ring_mul f (ring_of_num f 4) (ring_mul f x1 (ring_pow f y1 2))
    and w =
    ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
    (ring_mul f a (ring_pow f z1 4)) in
    let x3 =
    ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
    (ring_pow f w 2) in
    x3,
    ring_add f (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
    (ring_mul f (ring_sub f v x3) w),
    ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
    weierstrass_add (f,a,b)
    (if z1 = ring_0 f
     then NONE
     else SOME
    (ring_div f x1 (ring_pow f z1 2),ring_div f y1 (ring_pow f z1 3)))
    (if z1 = ring_0 f
     then NONE
     else SOME
    (ring_div f x1 (ring_pow f z1 2),ring_div f y1 (ring_pow f z1 3))) [20]
    proof
      assume ~(z1 = ring_0 f) [21];
      z1 IN ring_carrier f
      ==> y1 IN ring_carrier f
      ==> x1 IN ring_carrier f
      ==> b IN ring_carrier f
      ==> a IN ring_carrier f
      ==> ~num_divides (ring_char f) 3
      ==> ~num_divides (ring_char f) 2
      ==> field f
      ==> weierstrass_of_jacobian f
          (let v =
               ring_mul f (ring_of_num f 4)
               (ring_mul f x1 (ring_pow f y1 2))
           and w =
               ring_add f
               (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f z1 4)) in
           let x3 =
               ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
               (ring_pow f w 2) in
           x3,
           ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 8))
           (ring_pow f y1 4))
           (ring_mul f (ring_sub f v x3) w),
           ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
          (if ~(ring_div f y1 (ring_pow f z1 3) = ring_0 f)
           then let m =
                    ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_div f x1 (ring_pow f z1 2)) 2))
                    a)
                    (ring_mul f (ring_of_num f 2)
                    (ring_div f y1 (ring_pow f z1 3))) in
                let x3 =
                    ring_sub f (ring_pow f m 2)
                    (ring_mul f (ring_of_num f 2)
                    (ring_div f x1 (ring_pow f z1 2))) in
                let y3 =
                    ring_sub f
                    (ring_mul f m
                    (ring_sub f (ring_div f x1 (ring_pow f z1 2)) x3))
                    (ring_div f y1 (ring_pow f z1 3)) in
                SOME (x3,y3)
           else NONE) [22]
      proof
        assume z1 IN ring_carrier f [23];
        assume y1 IN ring_carrier f [24];
        assume x1 IN ring_carrier f [25];
        assume b IN ring_carrier f [26];
        assume a IN ring_carrier f [27];
        assume ~num_divides (ring_char f) 3 [28];
        assume ~num_divides (ring_char f) 2 [29];
        assume field f [30];
        ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f)
        ==> weierstrass_of_jacobian f
            (let v =
                 ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2))
             and w =
                 ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)) in
             let x3 =
                 ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2)) v)
                 (ring_pow f w 2) in
             x3,
             ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 8))
             (ring_pow f y1 4))
             (ring_mul f (ring_sub f v x3) w),
             ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
            (let m =
                 ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  2))
                 a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))) in
             let y3 =
                 ring_sub f
                 (ring_mul f m
                 (ring_sub f
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                 x3))
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) in
             SOME (x3,y3)) [31]
        proof
          assume ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                   ring_0 f) [32];
          ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) = ring_0 f
          ==> NONE =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
               2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
               (ring_sub f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
                2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))))))
               (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [33]
          proof
            assume ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
                   ring_0 f [34];
            F [35]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),21,30,29,28,27,26,25,24,23,32,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),21,30,29,28,27,26,25,24,23,32,34,35;
          ~(ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) = ring_0 f)
          ==> SOME
              (ring_div f
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 2))
                (ring_mul f (ring_of_num f 4)
                (ring_mul f x1 (ring_pow f y1 2))))
               (ring_pow f
                (ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                (ring_mul f a (ring_pow f z1 4)))
               2))
               (ring_pow f
                (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
               2),
               ring_div f
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 8))
                (ring_pow f y1 4))
               (ring_mul f
                (ring_sub f
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2)))
                (ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2))
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2))))
                (ring_pow f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)))
                2)))
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f z1 4)))))
               (ring_pow f
                (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
               3)) =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
               2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))),
               ring_sub f
               (ring_mul f
                (ring_mul f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  2))
                 a)
                (ring_inv f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
               (ring_sub f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               (ring_sub f
                (ring_pow f
                 (ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                   2))
                  a)
                 (ring_inv f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
                2)
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))))))
               (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [36]
          proof
            assume ~(ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
                     ring_0 f) [37];
            !z''''' z'''' z''' z'' z' z.
                z''''' IN ring_carrier f
                ==> z'''' IN ring_carrier f
                ==> z''' IN ring_carrier f
                ==> z'' IN ring_carrier f
                ==> z' IN ring_carrier f
                ==> z IN ring_carrier f
                ==> ~num_divides (ring_char f) 4 [38]
            proof
              let z''''' z'''' z''' z'' z' z be A;
              assume z''''' IN ring_carrier f [39];
              assume z'''' IN ring_carrier f [40];
              assume z''' IN ring_carrier f [41];
              assume z'' IN ring_carrier f [42];
              assume z' IN ring_carrier f [43];
              assume z IN ring_carrier f [44];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),30,29,28,27,26,25,24,23,44,43,42,41,40,39;
            !z'''''' z''''' z'''' z''' z'' z' z.
                z'''''' IN ring_carrier f
                ==> z''''' IN ring_carrier f
                ==> z'''' IN ring_carrier f
                ==> z''' IN ring_carrier f
                ==> z'' IN ring_carrier f
                ==> z' IN ring_carrier f
                ==> z IN ring_carrier f
                ==> ~num_divides (ring_char f) 288 [45]
            proof
              let z'''''' z''''' z'''' z''' z'' z' z be A;
              assume z'''''' IN ring_carrier f [46];
              assume z''''' IN ring_carrier f [47];
              assume z'''' IN ring_carrier f [48];
              assume z''' IN ring_carrier f [49];
              assume z'' IN ring_carrier f [50];
              assume z' IN ring_carrier f [51];
              assume z IN ring_carrier f [52];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),30,29,28,27,26,25,24,23,52,51,50,49,48,47,46;
            !z''''' z'''' z''' z'' z' z.
                z''''' IN ring_carrier f
                ==> z'''' IN ring_carrier f
                ==> z''' IN ring_carrier f
                ==> z'' IN ring_carrier f
                ==> z' IN ring_carrier f
                ==> z IN ring_carrier f
                ==> ~num_divides (ring_char f) 8 [53]
            proof
              let z''''' z'''' z''' z'' z' z be A;
              assume z''''' IN ring_carrier f [54];
              assume z'''' IN ring_carrier f [55];
              assume z''' IN ring_carrier f [56];
              assume z'' IN ring_carrier f [57];
              assume z' IN ring_carrier f [58];
              assume z IN ring_carrier f [59];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),30,29,28,27,26,25,24,23,59,58,57,56,55,54;
            !z'''''' z''''' z'''' z''' z'' z' z.
                z'''''' IN ring_carrier f
                ==> z''''' IN ring_carrier f
                ==> z'''' IN ring_carrier f
                ==> z''' IN ring_carrier f
                ==> z'' IN ring_carrier f
                ==> z' IN ring_carrier f
                ==> z IN ring_carrier f
                ==> ~num_divides (ring_char f) 864 [60]
            proof
              let z'''''' z''''' z'''' z''' z'' z' z be A;
              assume z'''''' IN ring_carrier f [61];
              assume z''''' IN ring_carrier f [62];
              assume z'''' IN ring_carrier f [63];
              assume z''' IN ring_carrier f [64];
              assume z'' IN ring_carrier f [65];
              assume z' IN ring_carrier f [66];
              assume z IN ring_carrier f [67];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),30,29,28,27,26,25,24,23,67,66,65,64,63,62,61;
            ring_div f
            (ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 2))
             (ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2))))
            (ring_pow f
             (ring_add f
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f a (ring_pow f z1 4)))
            2))
            (ring_pow f
             (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
            2) =
            ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
            2)
            (ring_mul f (ring_of_num f 2)
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))) /\
            ring_div f
            (ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 8))
             (ring_pow f y1 4))
            (ring_mul f
             (ring_sub f
              (ring_mul f (ring_of_num f 4)
              (ring_mul f x1 (ring_pow f y1 2)))
             (ring_add f
              (ring_mul f (ring_neg f (ring_of_num f 2))
              (ring_mul f (ring_of_num f 4)
              (ring_mul f x1 (ring_pow f y1 2))))
             (ring_pow f
              (ring_add f
               (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
              (ring_mul f a (ring_pow f z1 4)))
             2)))
            (ring_add f
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
            (ring_mul f a (ring_pow f z1 4)))))
            (ring_pow f
             (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
            3) =
            ring_sub f
            (ring_mul f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
            (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
            (ring_sub f
             (ring_pow f
              (ring_mul f
               (ring_add f
                (ring_mul f (ring_of_num f 3)
                (ring_pow f
                 (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                2))
               a)
              (ring_inv f
              (ring_mul f (ring_of_num f 2)
              (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
             2)
            (ring_mul f (ring_of_num f 2)
            (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))))))
            (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) [68]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (FIELD_TAC),21,30,29,28,27,26,25,24,23,32,37,38,45,53,60;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),21,30,29,28,27,26,25,24,23,32,37,68;
          (if ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 2))
                  (ring_mul f (ring_of_num f 4)
                  (ring_mul f x1 (ring_pow f y1 2))))
                 (ring_pow f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                  (ring_mul f a (ring_pow f z1 4)))
                 2))
                 (ring_pow f
                  (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                 2),
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 8))
                  (ring_pow f y1 4))
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f (ring_of_num f 4)
                   (ring_mul f x1 (ring_pow f y1 2)))
                  (ring_add f
                   (ring_mul f (ring_neg f (ring_of_num f 2))
                   (ring_mul f (ring_of_num f 4)
                   (ring_mul f x1 (ring_pow f y1 2))))
                  (ring_pow f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                   (ring_mul f a (ring_pow f z1 4)))
                  2)))
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)))))
                 (ring_pow f
                  (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                 3))) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
           2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
           (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
            2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))))))
           (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [69]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),21,30,29,28,27,26,25,24,23,32,33,36;
          weierstrass_of_jacobian f
          (ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 2))
           (ring_mul f (ring_of_num f 4)
           (ring_mul f x1 (ring_pow f y1 2))))
           (ring_pow f
            (ring_add f
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
            (ring_mul f a (ring_pow f z1 4)))
           2),
           ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 8))
           (ring_pow f y1 4))
           (ring_mul f
            (ring_sub f
             (ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2)))
            (ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 2))
             (ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2))))
            (ring_pow f
             (ring_add f
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f a (ring_pow f z1 4)))
            2)))
           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_mul f a (ring_pow f z1 4)))),
           ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
           2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))),
           ring_sub f
           (ring_mul f
            (ring_mul f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
              2))
             a)
            (ring_inv f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
           (ring_sub f (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
           (ring_sub f
            (ring_pow f
             (ring_mul f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
               2))
              a)
             (ring_inv f
             (ring_mul f (ring_of_num f 2)
             (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))))
            2)
           (ring_mul f (ring_of_num f 2)
           (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))))))
           (ring_mul f y1 (ring_pow f (ring_inv f z1) 3))) [70]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),21,30,29,28,27,26,25,24,23,32,69;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),21,30,29,28,27,26,25,24,23,32,70;
        ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f
        ==> weierstrass_of_jacobian f
            (let v =
                 ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2))
             and w =
                 ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)) in
             let x3 =
                 ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2)) v)
                 (ring_pow f w 2) in
             x3,
             ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 8))
             (ring_pow f y1 4))
             (ring_mul f (ring_sub f v x3) w),
             ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
            NONE [71]
        proof
          assume ring_mul f y1 (ring_pow f (ring_inv f z1) 3) =
                 ring_0 f [72];
          ~(ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) = ring_0 f)
          ==> SOME
              (ring_div f
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 2))
                (ring_mul f (ring_of_num f 4)
                (ring_mul f x1 (ring_pow f y1 2))))
               (ring_pow f
                (ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                (ring_mul f a (ring_pow f z1 4)))
               2))
               (ring_pow f
                (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
               2),
               ring_div f
               (ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 8))
                (ring_pow f y1 4))
               (ring_mul f
                (ring_sub f
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2)))
                (ring_add f
                 (ring_mul f (ring_neg f (ring_of_num f 2))
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f x1 (ring_pow f y1 2))))
                (ring_pow f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)))
                2)))
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f z1 4)))))
               (ring_pow f
                (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
               3)) =
              NONE [73]
          proof
            assume ~(ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
                     ring_0 f) [74];
            F [75]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),21,30,29,28,27,26,25,24,23,72,74;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),21,30,29,28,27,26,25,24,23,72,74,75;
          (if ring_mul f (ring_of_num f 2) (ring_mul f y1 z1) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 2))
                  (ring_mul f (ring_of_num f 4)
                  (ring_mul f x1 (ring_pow f y1 2))))
                 (ring_pow f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                  (ring_mul f a (ring_pow f z1 4)))
                 2))
                 (ring_pow f
                  (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                 2),
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_neg f (ring_of_num f 8))
                  (ring_pow f y1 4))
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f (ring_of_num f 4)
                   (ring_mul f x1 (ring_pow f y1 2)))
                  (ring_add f
                   (ring_mul f (ring_neg f (ring_of_num f 2))
                   (ring_mul f (ring_of_num f 4)
                   (ring_mul f x1 (ring_pow f y1 2))))
                  (ring_pow f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                   (ring_mul f a (ring_pow f z1 4)))
                  2)))
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_mul f a (ring_pow f z1 4)))))
                 (ring_pow f
                  (ring_mul f (ring_of_num f 2) (ring_mul f y1 z1))
                 3))) =
          NONE [76]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),21,30,29,28,27,26,25,24,23,72,73;
          weierstrass_of_jacobian f
          (ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 2))
           (ring_mul f (ring_of_num f 4)
           (ring_mul f x1 (ring_pow f y1 2))))
           (ring_pow f
            (ring_add f
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
            (ring_mul f a (ring_pow f z1 4)))
           2),
           ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 8))
           (ring_pow f y1 4))
           (ring_mul f
            (ring_sub f
             (ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2)))
            (ring_add f
             (ring_mul f (ring_neg f (ring_of_num f 2))
             (ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2))))
            (ring_pow f
             (ring_add f
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f a (ring_pow f z1 4)))
            2)))
           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_mul f a (ring_pow f z1 4)))),
           ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
          NONE [77]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_jacobian]),21,30,29,28,27,26,25,24,23,72,76;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),21,30,29,28,27,26,25,24,23,72,77;
        weierstrass_of_jacobian f
        (let v =
             ring_mul f (ring_of_num f 4)
             (ring_mul f x1 (ring_pow f y1 2))
         and w =
             ring_add f
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f a (ring_pow f z1 4)) in
         let x3 =
             ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
             (ring_pow f w 2) in
         x3,
         ring_add f
         (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
         (ring_mul f (ring_sub f v x3) w),
         ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
        (if ~(ring_mul f y1 (ring_pow f (ring_inv f z1) 3) = ring_0 f)
         then let m =
                  ring_mul f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f
                    (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                   2))
                  a)
                  (ring_inv f
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)))) in
              let x3 =
                  ring_sub f (ring_pow f m 2)
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))) in
              let y3 =
                  ring_sub f
                  (ring_mul f m
                  (ring_sub f
                   (ring_mul f x1 (ring_pow f (ring_inv f z1) 2))
                  x3))
                  (ring_mul f y1 (ring_pow f (ring_inv f z1) 3)) in
              SOME (x3,y3)
         else NONE) [78]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),21,30,29,28,27,26,25,24,23,31,71;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ring_div; RING_INV_POW]),21,30,29,28,27,26,25,24,23,78;
      field f /\
      ~num_divides (ring_char f) 2 /\
      ~num_divides (ring_char f) 3 /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      x1 IN ring_carrier f /\
      y1 IN ring_carrier f /\
      z1 IN ring_carrier f
      ==> weierstrass_of_jacobian f
          (let v =
               ring_mul f (ring_of_num f 4)
               (ring_mul f x1 (ring_pow f y1 2))
           and w =
               ring_add f
               (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f z1 4)) in
           let x3 =
               ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
               (ring_pow f w 2) in
           x3,
           ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 8))
           (ring_pow f y1 4))
           (ring_mul f (ring_sub f v x3) w),
           ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
          (if ~(ring_div f y1 (ring_pow f z1 3) = ring_0 f)
           then let m =
                    ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_div f x1 (ring_pow f z1 2)) 2))
                    a)
                    (ring_mul f (ring_of_num f 2)
                    (ring_div f y1 (ring_pow f z1 3))) in
                let x3 =
                    ring_sub f (ring_pow f m 2)
                    (ring_mul f (ring_of_num f 2)
                    (ring_div f x1 (ring_pow f z1 2))) in
                let y3 =
                    ring_sub f
                    (ring_mul f m
                    (ring_sub f (ring_div f x1 (ring_pow f z1 2)) x3))
                    (ring_div f y1 (ring_pow f z1 3)) in
                SOME (x3,y3)
           else NONE) [79] by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),21,22;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [weierstrass_of_jacobian; weierstrass_add]),21,79;
    field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    x1 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    z1 IN ring_carrier f
    ==> weierstrass_of_jacobian f
    (let v = ring_mul f (ring_of_num f 4) (ring_mul f x1 (ring_pow f y1 2))
    and w =
    ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
    (ring_mul f a (ring_pow f z1 4)) in
    let x3 =
    ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
    (ring_pow f w 2) in
    x3,
    ring_add f (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
    (ring_mul f (ring_sub f v x3) w),
    ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) =
    weierstrass_add (f,a,b)
    (if z1 = ring_0 f
     then NONE
     else SOME
    (ring_div f x1 (ring_pow f z1 2),ring_div f y1 (ring_pow f z1 3)))
    (if z1 = ring_0 f
     then NONE
     else SOME
    (ring_div f x1 (ring_pow f z1 2),ring_div f y1 (ring_pow f z1 3))) [80]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "z1:A = ring_0 f")),3,20;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [weierstrass_of_jacobian; jacobian_double_unexceptional]),80;
  !(f :(A)ring) a b p1 p1' p2.
      field (f :(A)ring) /\
      ~num_divides (ring_char (f :(A)ring)) 2 /\
      ~num_divides (ring_char (f :(A)ring)) 3 /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p1' IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring)
      ==> weierstrass_of_jacobian (f :(A)ring)
          (jacobian_double_unexceptional ((f :(A)ring),a,b)
          (p1,p1',p2)) =
          weierstrass_add ((f :(A)ring),a,b)
          (weierstrass_of_jacobian (f :(A)ring) (p1,p1',p2))
          (weierstrass_of_jacobian (f :(A)ring) (p1,p1',p2)) [81] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "f:A ring";
  parse_term "a:A";
  parse_term "b:A";
  parse_term "x1:A";
  parse_term "y1:A";
  parse_term "z1:A"]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FIELD_CHAR_NOT23; FORALL_PAIR_THM; jacobian_point]),81;
|miz}));;

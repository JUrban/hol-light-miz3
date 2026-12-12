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

let WEIERSTRASS_OF_JACOBIAN_ADD = prove
 (`!(f:A ring) a b p q.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_point f p /\ jacobian_point f q
        ==> weierstrass_of_jacobian f (jacobian_add (f,a,b) p q) =
            weierstrass_add (f,a,b)
             (weierstrass_of_jacobian f p)
             (weierstrass_of_jacobian f q)`,
  REWRITE_TAC[FIELD_CHAR_NOT23; FORALL_PAIR_THM; jacobian_point] THEN
  MAP_EVERY X_GEN_TAC
   [`f:A ring`; `a:A`; `b:A`; `x1:A`; `y1:A`; `z1:A`;
    `x2:A`; `y2:A`; `z2:A`] THEN
  STRIP_TAC THEN REWRITE_TAC[weierstrass_of_jacobian; jacobian_add] THEN
  MAP_EVERY ASM_CASES_TAC [`z1:A = ring_0 f`; `z2:A = ring_0 f`] THEN
  ASM_REWRITE_TAC[weierstrass_of_jacobian; weierstrass_add] THEN
  ASM_REWRITE_TAC[jacobian_eq; jacobian_neg; jacobian_0] THEN
  ASM_SIMP_TAC[ring_div; RING_INV_POW] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[weierstrass_of_jacobian] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM]) THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_TAC) ORELSE
         FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIELD_TAC THEN NOT_RING_CHAR_DIVIDES_TAC);;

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

(* ========================================================================= *)
(* Projective coordinates, (x,y,z) |-> (x/z,y/z) and (0,1,0) |-> infinity    *)
(* ========================================================================= *)

needs "EC/weierstrass.ml";;

let projective_point = define
 `projective_point f (x,y,z) <=>
        x IN ring_carrier f /\ y IN ring_carrier f /\ z IN ring_carrier f`;;

let projective_curve = define
 `projective_curve (f,a:A,b) (x,y,z) <=>
        x IN ring_carrier f /\
        y IN ring_carrier f /\
        z IN ring_carrier f /\
        ring_mul f (ring_pow f y 2) z =
        ring_add f (ring_pow f x 3)
                   (ring_add f (ring_mul f a (ring_mul f x (ring_pow f z 2)))
                               (ring_mul f b (ring_pow f z 3)))`;;

let weierstrass_of_projective = define
 `weierstrass_of_projective (f:A ring) (x,y,z) =
        if z = ring_0 f then NONE
        else SOME(ring_div f x z,ring_div f y z)`;;

let projective_of_weierstrass = define
 `projective_of_weierstrass (f:A ring) NONE = (ring_0 f,ring_1 f,ring_0 f) /\
  projective_of_weierstrass f (SOME(x,y)) = (x,y,ring_1 f)`;;

let projective_eq = define
 `projective_eq (f:A ring) (x,y,z) (x',y',z') <=>
        (z = ring_0 f <=> z' = ring_0 f) /\
        ring_mul f x z' = ring_mul f x' z /\
        ring_mul f y z' = ring_mul f y' z`;;

let projective_0 = new_definition
 `projective_0 (f:A ring,a:A,b:A) = (ring_0 f,ring_1 f,ring_0 f)`;;

let projective_neg = new_definition
 `projective_neg (f,a:A,b:A) (x,y,z) = (x:A,ring_neg f y:A,z:A)`;;

let projective_add = new_definition
 `projective_add (f,a,b) (x1,y1,z1) (x2,y2,z2) =
    if z1 = ring_0 f then (x2,y2,z2)
    else if z2 = ring_0 f then (x1,y1,z1)
    else if projective_eq f (x1,y1,z1) (x2,y2,z2) then
      let t =
          ring_add f (ring_mul f a (ring_pow f z1 2))
          (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
      and u = ring_mul f y1 z1 in
      let v = ring_mul f u (ring_mul f x1 y1) in
      let w = ring_sub f (ring_pow f t 2) (ring_mul f (ring_of_num f 8) v) in
      (ring_mul f (ring_of_num f 2) (ring_mul f u w),
       ring_sub f (ring_mul f t (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
       (ring_mul f (ring_of_num f 8)
       (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
       ring_mul f (ring_of_num f 8) (ring_pow f u 3))
    else if projective_eq f (projective_neg (f,a,b) (x1,y1,z1)) (x2,y2,z2) then
      projective_0 (f,a,b)
    else
      let u = ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2)
      and v = ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2) in
      let w =
          ring_sub f
          (ring_sub f (ring_mul f (ring_pow f u 2) (ring_mul f z1 z2))
          (ring_pow f v 3))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f (ring_pow f v 2) (ring_mul f x1 z2))) in
      (ring_mul f v w,
       ring_sub f
       (ring_mul f u
       (ring_sub f (ring_mul f (ring_pow f v 2) (ring_mul f x1 z2)) w))
       (ring_mul f (ring_pow f v 3) (ring_mul f y1 z2)),
       ring_mul f (ring_pow f v 3) (ring_mul f z1 z2))`;;

let PROJECTIVE_CURVE_IMP_POINT = Miz3_inline.prove
 (`!f a b p. projective_curve(f,a,b) p ==> projective_point f p`,
  ("@binding:EC/projective.ml:76:4:PROJECTIVE_CURVE_IMP_POINT:0", {miz|!(f:(?510347)ring) a b p. (projective_curve (f,a,b) p ==> projective_point f p) by (REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM] THEN SIMP_TAC [projective_curve; projective_point]);
|miz}));;

let PROJECTIVE_OF_WEIERSTRASS_POINT_EQ = Miz3_inline.prove
 (`!(f:A ring) p.
        projective_point f (projective_of_weierstrass f p) <=>
        weierstrass_point f p`,
  ("@binding:EC/projective.ml:81:4:PROJECTIVE_OF_WEIERSTRASS_POINT_EQ:0", {miz|!(f:(A)ring) p. (projective_point f (projective_of_weierstrass f p) <=>
weierstrass_point f p)
proof
  forall (f :(A)ring).
      (projective_point (f :(A)ring)
       (projective_of_weierstrass (f :(A)ring) NONE) <=>
       weierstrass_point (f :(A)ring) NONE) /\
      (forall p1 p2.
           projective_point (f :(A)ring)
           (projective_of_weierstrass (f :(A)ring) (SOME (p1,p2))) <=>
           weierstrass_point (f :(A)ring) (SOME (p1,p2))) [sufficient] by (REWRITE_TAC [weierstrass_point; projective_of_weierstrass] THEN SIMP_TAC [projective_point; RING_0; RING_1]);
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM], sufficient;
|miz}));;

let PROJECTIVE_OF_WEIERSTRASS_POINT = Miz3_inline.prove
 (`!(f:A ring) p.
        weierstrass_point f p
        ==> projective_point f (projective_of_weierstrass f p)`,
  ("@binding:EC/projective.ml:89:4:PROJECTIVE_OF_WEIERSTRASS_POINT:0", {miz|!(f:(A)ring) p. (weierstrass_point f p
==> projective_point f (projective_of_weierstrass f p)) by REWRITE_TAC [PROJECTIVE_OF_WEIERSTRASS_POINT_EQ];
|miz}));;

let WEIERSTRASS_OF_PROJECTIVE_POINT = Miz3_inline.prove
 (`!(f:A ring) p.
        projective_point f p
        ==> weierstrass_point f (weierstrass_of_projective f p)`,
  ("@binding:EC/projective.ml:95:4:WEIERSTRASS_OF_PROJECTIVE_POINT:0", {miz|!(f:(A)ring) p. (projective_point f p
==> weierstrass_point f (weierstrass_of_projective f p))
proof
  forall f (p1 :A) p1' p2.
      (p1 :A) IN ring_carrier f /\
      p1' IN ring_carrier f /\
      p2 IN ring_carrier f
      ==> weierstrass_point f
          (if p2 = ring_0 f
           then NONE
           else SOME (ring_div f (p1 :A) p2,ring_div f p1' p2)) [sufficient]
  proof
    let f be (A)ring;
    let p1 p1' p2 be A;
    cases;
    suppose p2 = ring_0 f [case_hyp];
    qed by ASM_SIMP_TAC [weierstrass_point; RING_DIV], case_hyp;
    suppose ~(p2 = ring_0 f) [case_hyp2];
    qed by ASM_SIMP_TAC [weierstrass_point; RING_DIV], case_hyp2;
  end;
qed by SIMP_TAC [FORALL_PAIR_THM; weierstrass_of_projective; projective_point], sufficient;
|miz}));;

let PROJECTIVE_OF_WEIERSTRASS_EQ = Miz3_inline.prove
 (`!(f:A ring) p q.
        field f
        ==> (projective_of_weierstrass f p = projective_of_weierstrass f q <=>
             p = q)`,
  ("@binding:EC/projective.ml:103:4:PROJECTIVE_OF_WEIERSTRASS_EQ:0", {miz|!(f:(A)ring) p q. (field f
==> (projective_of_weierstrass f p = projective_of_weierstrass f q <=>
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
           ==> (projective_of_weierstrass (f :(A)ring) NONE =
                projective_of_weierstrass (f :(A)ring) (SOME (p1,p2)) <=>
                NONE = SOME (p1,p2))) /\
      (forall p1 p2.
           (~(ring_1 (f :(A)ring) = ring_0 (f :(A)ring)) /\
            (forall x.
                 x IN ring_carrier (f :(A)ring) /\
                 ~(x = ring_0 (f :(A)ring))
                 ==> (exists y.
                          y IN ring_carrier (f :(A)ring) /\
                          ring_mul (f :(A)ring) x y = ring_1 (f :(A)ring)))
            ==> (projective_of_weierstrass (f :(A)ring) (SOME (p1,p2)) =
                 projective_of_weierstrass (f :(A)ring) NONE <=>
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
                ==> (projective_of_weierstrass (f :(A)ring)
                     (SOME (p1,p2)) =
                     projective_of_weierstrass (f :(A)ring)
                     (SOME (p1',p2')) <=>
                     SOME (p1,p2) = SOME (p1',p2')))) [sufficient] by (REWRITE_TAC [projective_of_weierstrass; option_DISTINCT; option_INJ] THEN SIMP_TAC [PAIR_EQ]);
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM; field], sufficient;
|miz}));;

let WEIERSTRASS_OF_PROJECTIVE_EQ = Miz3_inline.prove
 (`!(f:A ring) p q.
        field f /\ projective_point f p /\ projective_point f q
        ==> (weierstrass_of_projective f p = weierstrass_of_projective f q <=>
             projective_eq f p q)`,
  ("@binding:EC/projective.ml:112:4:WEIERSTRASS_OF_PROJECTIVE_EQ:0", {miz|!(f:(A)ring) p q. (field f /\ projective_point f p /\ projective_point f q
==> (weierstrass_of_projective f p = weierstrass_of_projective f q <=>
     projective_eq f p q))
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
                 (ring_div (f :(A)ring) p1 p2,
                  ring_div (f :(A)ring) p1' p2)) =
           (if p2' = ring_0 (f :(A)ring)
            then NONE
            else SOME
                 (ring_div (f :(A)ring) p1'' p2',
                  ring_div (f :(A)ring) p1''' p2')) <=>
           (p2 = ring_0 (f :(A)ring) <=> p2' = ring_0 (f :(A)ring)) /\
           ring_mul (f :(A)ring) p1 p2' = ring_mul (f :(A)ring) p1'' p2 /\
           ring_mul (f :(A)ring) p1' p2' = ring_mul (f :(A)ring) p1''' p2) [sufficient2]
  proof
    let f be (A)ring;
    let p1 p1' p2 p1'' p1''' p2' be A;
    assume field f /\
    (p1 IN ring_carrier f /\ p1' IN ring_carrier f /\ p2 IN ring_carrier f) /\
    p1'' IN ring_carrier f /\
    p1''' IN ring_carrier f /\
    p2' IN ring_carrier f [hyp];
    now [first]
      assume p2 = ring_0 f [hyp2];
      assume p2' = ring_0 f [hyp3];
      thus ring_mul f p1 (ring_0 f) = ring_mul f p1'' (ring_0 f) /\
      ring_mul f p1' (ring_0 f) = ring_mul f p1''' (ring_0 f) by ASM_SIMP_TAC [RING_MUL_RZERO; PAIR_EQ], hyp, hyp2, hyp3;
    end;
    now [second]
      assume ~(p2 = ring_0 f) [hyp4];
      assume ~(p2' = ring_0 f) [hyp5];
      thus ring_div f p1 p2,ring_div f p1' p2 =
      ring_div f p1'' p2',ring_div f p1''' p2' <=>
      ring_mul f p1 p2' = ring_mul f p1'' p2 /\
      ring_mul f p1' p2' = ring_mul f p1''' p2
      proof
        ring_mul f (ring_inv f p2) p2 = ring_1 f
        ==> ring_mul f (ring_inv f p2') p2' = ring_1 f
        ==> (ring_mul f p1 (ring_inv f p2) = ring_mul f p1'' (ring_inv f p2') /\
             ring_mul f p1' (ring_inv f p2) = ring_mul f p1''' (ring_inv f p2') <=>
             ring_mul f p1 p2' = ring_mul f p1'' p2 /\
             ring_mul f p1' p2' = ring_mul f p1''' p2) [sufficient5] by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [RING_INV; FIELD_IMP_INTEGRAL_DOMAIN]), hyp;
        (field f /\ p2 IN ring_carrier f
         ==> ring_mul f (ring_inv f p2) p2 = ring_1 f)
        ==> (field f /\ p2' IN ring_carrier f
             ==> ring_mul f (ring_inv f p2') p2' = ring_1 f)
        ==> (ring_div f p1 p2 = ring_div f p1'' p2' /\
             ring_div f p1' p2 = ring_div f p1''' p2' <=>
             ring_mul f p1 p2' = ring_mul f p1'' p2 /\
             ring_mul f p1' p2' = ring_mul f p1''' p2) [sufficient4] by ASM_REWRITE_TAC [ring_div], hyp, sufficient5;
        ring_div f p1 p2 = ring_div f p1'' p2' /\
        ring_div f p1' p2 = ring_div f p1''' p2' <=>
        ring_mul f p1 p2' = ring_mul f p1'' p2 /\
        ring_mul f p1' p2' = ring_mul f p1''' p2 [sufficient3] by REPEAT
          (FIRST_X_ASSUM
             ((o) MP_TAC
                (MATCH_MP
                   (ONCE_REWRITE_RULE [IMP_CONJ_ALT]
                      (REWRITE_RULE [CONJ_ASSOC] FIELD_MUL_LINV))))), hyp, hyp4, hyp5, sufficient4;
      qed by ASM_SIMP_TAC [RING_MUL_RZERO; PAIR_EQ], hyp, hyp4, hyp5, sufficient3;
    end;
  qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [option_INJ; option_DISTINCT])), hyp, first, second;
  forall (f :(A)ring) p1 p1' p2 p1'' p1''' p2'.
      field (f :(A)ring) /\
      (p1 IN ring_carrier (f :(A)ring) /\
       p1' IN ring_carrier (f :(A)ring) /\
       p2 IN ring_carrier (f :(A)ring)) /\
      p1'' IN ring_carrier (f :(A)ring) /\
      p1''' IN ring_carrier (f :(A)ring) /\
      p2' IN ring_carrier (f :(A)ring)
      ==> (weierstrass_of_projective (f :(A)ring) (p1,p1',p2) =
           weierstrass_of_projective (f :(A)ring) (p1'',p1''',p2') <=>
           projective_eq (f :(A)ring) (p1,p1',p2) (p1'',p1''',p2')) [sufficient] by REWRITE_TAC [weierstrass_of_projective; projective_eq], sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; projective_point], sufficient;
|miz}));;

let WEIERSTRASS_OF_PROJECTIVE_OF_WEIERSTRASS = Miz3_inline.prove
 (`!(f:A ring) p.
        field f /\ weierstrass_point f p
        ==> weierstrass_of_projective f (projective_of_weierstrass f p) = p`,
  ("@binding:EC/projective.ml:128:4:WEIERSTRASS_OF_PROJECTIVE_OF_WEIERSTRASS:0", {miz|!(f:(A)ring) p. (field f /\ weierstrass_point f p
==> weierstrass_of_projective f (projective_of_weierstrass f p) = p)
proof
  forall (f :(A)ring).
      ((~(ring_1 (f :(A)ring) = ring_0 (f :(A)ring)) /\
        (forall x.
             x IN ring_carrier (f :(A)ring) /\ ~(x = ring_0 (f :(A)ring))
             ==> (exists y.
                      y IN ring_carrier (f :(A)ring) /\
                      ring_mul (f :(A)ring) x y = ring_1 (f :(A)ring)))) /\
       weierstrass_point (f :(A)ring) NONE
       ==> weierstrass_of_projective (f :(A)ring)
           (projective_of_weierstrass (f :(A)ring) NONE) =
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
           ==> weierstrass_of_projective (f :(A)ring)
               (projective_of_weierstrass (f :(A)ring) (SOME (p1,p2))) =
               SOME (p1,p2)) [sufficient] by SIMP_TAC
    [weierstrass_of_projective;
    projective_of_weierstrass;
    weierstrass_point;
    RING_DIV_1];
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM; field], sufficient;
|miz}));;

let PROJECTIVE_OF_WEIERSTRASS_OF_PROJECTIVE = Miz3_inline.prove
 (`!(f:A ring) p.
        field f /\ projective_point f p
        ==> projective_eq f
             (projective_of_weierstrass f (weierstrass_of_projective f p)) p`,
  ("@binding:EC/projective.ml:136:4:PROJECTIVE_OF_WEIERSTRASS_OF_PROJECTIVE:0", {miz|!(f:(A)ring) p. (field f /\ projective_point f p
==> projective_eq f
    (projective_of_weierstrass f (weierstrass_of_projective f p))
    p) by SIMP_TAC
  [GSYM WEIERSTRASS_OF_PROJECTIVE_EQ;
  WEIERSTRASS_OF_PROJECTIVE_OF_WEIERSTRASS;
  PROJECTIVE_OF_WEIERSTRASS_POINT_EQ;
  WEIERSTRASS_OF_PROJECTIVE_POINT];
|miz}));;

let PROJECTIVE_OF_WEIERSTRASS_CURVE_EQ = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_point f p
        ==> (projective_curve (f,a,b) (projective_of_weierstrass f p) <=>
             weierstrass_curve (f,a,b) p)`,
  ("@binding:EC/projective.ml:146:4:PROJECTIVE_OF_WEIERSTRASS_CURVE_EQ:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_point f p
==> (projective_curve (f,a,b) (projective_of_weierstrass f p) <=>
     weierstrass_curve (f,a,b) p))
proof
  now [first]
    let a b be A;
    let f be (A)ring;
    assume field f [hyp];
    assume a IN ring_carrier f [hyp2];
    assume b IN ring_carrier f [hyp3];
    thus ring_mul f (ring_pow f (ring_1 f) 2) (ring_0 f) =
    ring_add f (ring_pow f (ring_0 f) 3)
    (ring_add f
     (ring_mul f a (ring_mul f (ring_0 f) (ring_pow f (ring_0 f) 2)))
    (ring_mul f b (ring_pow f (ring_0 f) 3))) by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]), hyp, hyp2, hyp3;
  end;
  now [second]
    let p2 a p1 b be A;
    let f be (A)ring;
    assume field f [hyp4];
    assume a IN ring_carrier f [hyp5];
    assume b IN ring_carrier f [hyp6];
    assume p1 IN ring_carrier f [hyp7];
    assume p2 IN ring_carrier f [hyp8];
    thus ring_mul f (ring_pow f p2 2) (ring_1 f) =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f (ring_1 f) 2)))
    (ring_mul f b (ring_pow f (ring_1 f) 3))) <=>
    ring_pow f p2 2 =
    ring_add f (ring_pow f p1 3) (ring_add f (ring_mul f a p1) b) by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]), hyp4, hyp5, hyp6, hyp7, hyp8;
  end;
  forall (f :(A)ring) a b.
      (field (f :(A)ring) /\
       a IN ring_carrier (f :(A)ring) /\
       b IN ring_carrier (f :(A)ring)
       ==> ring_mul (f :(A)ring)
           (ring_pow (f :(A)ring) (ring_1 (f :(A)ring)) 2)
           (ring_0 (f :(A)ring)) =
           ring_add (f :(A)ring)
           (ring_pow (f :(A)ring) (ring_0 (f :(A)ring)) 3)
           (ring_add (f :(A)ring)
            (ring_mul (f :(A)ring) a
            (ring_mul (f :(A)ring) (ring_0 (f :(A)ring))
            (ring_pow (f :(A)ring) (ring_0 (f :(A)ring)) 2)))
           (ring_mul (f :(A)ring) b
           (ring_pow (f :(A)ring) (ring_0 (f :(A)ring)) 3)))) /\
      (forall p1 p2.
           field (f :(A)ring) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           p1 IN ring_carrier (f :(A)ring) /\
           p2 IN ring_carrier (f :(A)ring)
           ==> (ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p2 2)
                (ring_1 (f :(A)ring)) =
                ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
                (ring_add (f :(A)ring)
                 (ring_mul (f :(A)ring) a
                 (ring_mul (f :(A)ring) p1
                 (ring_pow (f :(A)ring) (ring_1 (f :(A)ring)) 2)))
                (ring_mul (f :(A)ring) b
                (ring_pow (f :(A)ring) (ring_1 (f :(A)ring)) 3))) <=>
                ring_pow (f :(A)ring) p2 2 =
                ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
                (ring_add (f :(A)ring) (ring_mul (f :(A)ring) a p1) b))) [sufficient3] by REPEAT STRIP_TAC, first, second;
  forall (f :(A)ring) a b.
      (field (f :(A)ring) /\
       a IN ring_carrier (f :(A)ring) /\
       b IN ring_carrier (f :(A)ring)
       ==> projective_curve ((f :(A)ring),a,b)
           (ring_0 (f :(A)ring),ring_1 (f :(A)ring),ring_0 (f :(A)ring))) /\
      (forall p1 p2.
           field (f :(A)ring) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           p1 IN ring_carrier (f :(A)ring) /\
           p2 IN ring_carrier (f :(A)ring)
           ==> (projective_curve ((f :(A)ring),a,b)
                (p1,p2,ring_1 (f :(A)ring)) <=>
                p1 IN ring_carrier (f :(A)ring) /\
                p2 IN ring_carrier (f :(A)ring) /\
                ring_pow (f :(A)ring) p2 2 =
                ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
                (ring_add (f :(A)ring) (ring_mul (f :(A)ring) a p1) b))) [sufficient2] by SIMP_TAC [projective_curve; RING_0; RING_1], sufficient3;
  forall (f :(A)ring) a b.
      (field (f :(A)ring) /\
       a IN ring_carrier (f :(A)ring) /\
       b IN ring_carrier (f :(A)ring)
       ==> (projective_curve ((f :(A)ring),a,b)
            (projective_of_weierstrass (f :(A)ring) NONE) <=>
            weierstrass_curve ((f :(A)ring),a,b) NONE)) /\
      (forall p1 p2.
           field (f :(A)ring) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           p1 IN ring_carrier (f :(A)ring) /\
           p2 IN ring_carrier (f :(A)ring)
           ==> (projective_curve ((f :(A)ring),a,b)
                (projective_of_weierstrass (f :(A)ring) (SOME (p1,p2))) <=>
                weierstrass_curve ((f :(A)ring),a,b) (SOME (p1,p2)))) [sufficient] by REWRITE_TAC [weierstrass_curve; projective_of_weierstrass], sufficient2;
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM; weierstrass_point], sufficient;
|miz}));;

let PROJECTIVE_OF_WEIERSTRASS_CURVE = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_curve (f,a,b) p
        ==> projective_curve (f,a,b) (projective_of_weierstrass f p)`,
  ("@binding:EC/projective.ml:159:4:PROJECTIVE_OF_WEIERSTRASS_CURVE:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_curve (f,a,b) p
==> projective_curve (f,a,b) (projective_of_weierstrass f p)) by MESON_TAC [PROJECTIVE_OF_WEIERSTRASS_CURVE_EQ; WEIERSTRASS_CURVE_IMP_POINT];
|miz}));;

let WEIERSTRASS_OF_PROJECTIVE_CURVE = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        projective_curve (f,a,b) p
        ==> weierstrass_curve (f,a,b) (weierstrass_of_projective f p)`,
  ("@binding:EC/projective.ml:167:4:WEIERSTRASS_OF_PROJECTIVE_CURVE:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
projective_curve (f,a,b) p
==> weierstrass_curve (f,a,b) (weierstrass_of_projective f p))
proof
  forall (f :(A)ring) a b p1 p1' p2.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p1' IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1' 2) p2 =
      ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
      (ring_add (f :(A)ring)
       (ring_mul (f :(A)ring) a
       (ring_mul (f :(A)ring) p1 (ring_pow (f :(A)ring) p2 2)))
      (ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 3)))
      ==> weierstrass_curve ((f :(A)ring),a,b)
          (if p2 = ring_0 (f :(A)ring)
           then NONE
           else SOME
                (ring_div (f :(A)ring) p1 p2,
                 ring_div (f :(A)ring) p1' p2)) [sufficient]
  proof
    let f be (A)ring;
    let a b p1 p1' p2 be A;
    assume field f /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    p1 IN ring_carrier f /\
    p1' IN ring_carrier f /\
    p2 IN ring_carrier f /\
    ring_mul f (ring_pow f p1' 2) p2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
    (ring_mul f b (ring_pow f p2 3))) [hyp];
    field f [part] by MESON_TAC, hyp;
    a IN ring_carrier f [part2] by MESON_TAC, hyp;
    b IN ring_carrier f [part3] by MESON_TAC, hyp;
    p1 IN ring_carrier f [part4] by MESON_TAC, hyp;
    p1' IN ring_carrier f [part5] by MESON_TAC, hyp;
    p2 IN ring_carrier f [part6] by MESON_TAC, hyp;
    ring_mul f (ring_pow f p1' 2) p2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
    (ring_mul f b (ring_pow f p2 3))) [part7] by MESON_TAC, hyp;
    cases;
    suppose p2 = ring_0 f [case_hyp];
    qed by ASM_SIMP_TAC [weierstrass_curve; RING_DIV], part, part2, part3, part4, part5, part6, part7, case_hyp;
    suppose ~(p2 = ring_0 f) [case_hyp2];
      ring_mul f (ring_inv f p2) p2 = ring_1 f
      ==> ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
          (ring_mul f b (ring_pow f p2 3))) =
          ring_mul f (ring_pow f p1' 2) p2
      ==> ring_pow f (ring_mul f p1' (ring_inv f p2)) 2 =
          ring_add f (ring_pow f (ring_mul f p1 (ring_inv f p2)) 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_inv f p2))) b) [sufficient5] by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [RING_INV; FIELD_IMP_INTEGRAL_DOMAIN]), part, part2, part3, part4, part5, part6;
      (field f /\ p2 IN ring_carrier f
       ==> ring_mul f (ring_inv f p2) p2 = ring_1 f)
      ==> ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
          (ring_mul f b (ring_pow f p2 3))) =
          ring_mul f (ring_pow f p1' 2) p2
      ==> ring_pow f (ring_div f p1' p2) 2 =
          ring_add f (ring_pow f (ring_div f p1 p2) 3)
          (ring_add f (ring_mul f a (ring_div f p1 p2)) b) [sufficient4] by ASM_REWRITE_TAC [ring_div], part, part2, part3, part4, part5, part6, sufficient5;
      ring_add f (ring_pow f p1 3)
      (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
      (ring_mul f b (ring_pow f p2 3))) =
      ring_mul f (ring_pow f p1' 2) p2
      ==> ring_pow f (ring_div f p1' p2) 2 =
          ring_add f (ring_pow f (ring_div f p1 p2) 3)
          (ring_add f (ring_mul f a (ring_div f p1 p2)) b) [sufficient3] by REPEAT
        (FIRST_X_ASSUM
           ((o) MP_TAC
              (MATCH_MP
                 (ONCE_REWRITE_RULE [IMP_CONJ_ALT]
                    (REWRITE_RULE [CONJ_ASSOC] FIELD_MUL_LINV))))), part, part2, part3, part4, part5, part6, case_hyp2, sufficient4;
      ring_pow f (ring_div f p1' p2) 2 =
      ring_add f (ring_pow f (ring_div f p1 p2) 3)
      (ring_add f (ring_mul f a (ring_div f p1 p2)) b) [sufficient2] by REPEAT (FIRST_X_ASSUM ((o) MP_TAC SYM)), part, part2, part3, part4, part5, part6, part7, case_hyp2, sufficient3;
      weierstrass_curve (f,a,b) (SOME (ring_div f p1 p2,ring_div f p1' p2)) [reduced] by ASM_SIMP_TAC [weierstrass_curve; RING_DIV], part, part2, part3, part4, part5, part6, part7, case_hyp2, sufficient2;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
qed by SIMP_TAC [FORALL_PAIR_THM; weierstrass_of_projective; projective_curve], sufficient;
|miz}));;

let PROJECTIVE_POINT_NEG = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        projective_point f p
        ==> projective_point f (projective_neg (f,a,b) p)`,
  ("@binding:EC/projective.ml:182:4:PROJECTIVE_POINT_NEG:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
projective_point f p
==> projective_point f (projective_neg (f,a,b) p))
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
qed by REWRITE_TAC [FORALL_PAIR_THM; projective_neg; projective_point], sufficient;
|miz}));;

let PROJECTIVE_CURVE_NEG = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        projective_curve (f,a,b) p
        ==> projective_curve (f,a,b) (projective_neg (f,a,b) p)`,
  ("@binding:EC/projective.ml:193:4:PROJECTIVE_CURVE_NEG:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
projective_curve (f,a,b) p
==> projective_curve (f,a,b) (projective_neg (f,a,b) p))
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
    assume ring_mul f (ring_pow f p1' 2) p2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
    (ring_mul f b (ring_pow f p2 3))) [hyp7];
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
    assume ring_mul f (ring_pow f p1' 2) p2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
    (ring_mul f b (ring_pow f p2 3))) [hyp14];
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
    assume ring_mul f (ring_pow f p1' 2) p2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
    (ring_mul f b (ring_pow f p2 3))) [hyp21];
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
    assume ring_mul f (ring_pow f p1' 2) p2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
    (ring_mul f b (ring_pow f p2 3))) [hyp28];
    thus ring_mul f (ring_pow f (ring_neg f p1') 2) p2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
    (ring_mul f b (ring_pow f p2 3)))
    proof
      ring_add f (ring_pow f p1 3)
      (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
      (ring_mul f b (ring_pow f p2 3))) =
      ring_mul f (ring_pow f p1' 2) p2
      ==> ring_mul f (ring_pow f (ring_neg f p1') 2) p2 =
          ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
          (ring_mul f b (ring_pow f p2 3))) [sufficient2] by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27;
    qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC SYM)), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, hyp28, sufficient2;
  end;
  forall (f :(A)ring) a b p1 p1' p2.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p1' IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1' 2) p2 =
      ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
      (ring_add (f :(A)ring)
       (ring_mul (f :(A)ring) a
       (ring_mul (f :(A)ring) p1 (ring_pow (f :(A)ring) p2 2)))
      (ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 3)))
      ==> p1 IN ring_carrier (f :(A)ring) /\
          ring_neg (f :(A)ring) p1' IN ring_carrier (f :(A)ring) /\
          p2 IN ring_carrier (f :(A)ring) /\
          ring_mul (f :(A)ring)
          (ring_pow (f :(A)ring) (ring_neg (f :(A)ring) p1') 2)
          p2 =
          ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
          (ring_add (f :(A)ring)
           (ring_mul (f :(A)ring) a
           (ring_mul (f :(A)ring) p1 (ring_pow (f :(A)ring) p2 2)))
          (ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 3))) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
qed by REWRITE_TAC [FORALL_PAIR_THM; projective_neg; projective_curve], sufficient;
|miz}));;

let WEIERSTRASS_OF_PROJECTIVE_NEG = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        projective_point f p
        ==> weierstrass_of_projective f (projective_neg (f,a,b) p) =
            weierstrass_neg (f,a,b) (weierstrass_of_projective f p)`,
  ("@binding:EC/projective.ml:204:4:WEIERSTRASS_OF_PROJECTIVE_NEG:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
projective_point f p
==> weierstrass_of_projective f (projective_neg (f,a,b) p) =
    weierstrass_neg (f,a,b) (weierstrass_of_projective f p))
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
                (ring_div (f :(A)ring) p1 p2,
                 ring_div (f :(A)ring) (ring_neg (f :(A)ring) p1') p2)) =
          weierstrass_neg ((f :(A)ring),a,b)
          (if p2 = ring_0 (f :(A)ring)
           then NONE
           else SOME
                (ring_div (f :(A)ring) p1 p2,
                 ring_div (f :(A)ring) p1' p2)) [sufficient]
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
      SOME (ring_div f p1 p2,ring_div f (ring_neg f p1') p2) =
      weierstrass_neg (f,a,b)
      (if false then NONE else SOME (ring_div f p1 p2,ring_div f p1' p2)) [reduced] by (ASM_REWRITE_TAC [weierstrass_neg; option_INJ; PAIR_EQ] THEN FIELD_TAC), hyp, case_hyp2;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
qed by REWRITE_TAC
  [FORALL_PAIR_THM;
  projective_neg;
  weierstrass_of_projective;
  projective_point], sufficient;
|miz}));;

let PROJECTIVE_EQ_NEG = Miz3_inline.prove
 (`!(f:A ring) a b p p'.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        projective_point f p /\ projective_point f p' /\ projective_eq f p p'
        ==> projective_eq f
              (projective_neg (f,a,b) p) (projective_neg (f,a,b) p')`,
  ("@binding:EC/projective.ml:216:4:PROJECTIVE_EQ_NEG:0", {miz|!(f:(A)ring) a b p p'. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
projective_point f p /\
projective_point f p' /\
projective_eq f p p'
==> projective_eq f (projective_neg (f,a,b) p)
    (projective_neg (f,a,b) p'))
proof
  let f be (A)ring;
  let a b be A;
  let p p' be A#A#A;
  now [sufficient]
    assume field f [hyp];
    assume a IN ring_carrier f [hyp2];
    assume b IN ring_carrier f [hyp3];
    assume projective_point f p [hyp4];
    assume projective_point f p' [hyp5];
    thus projective_eq f p p'
    ==> projective_eq f (projective_neg (f,a,b) p)
        (projective_neg (f,a,b) p') by ASM_SIMP_TAC [GSYM WEIERSTRASS_OF_PROJECTIVE_EQ; PROJECTIVE_POINT_NEG; WEIERSTRASS_OF_PROJECTIVE_NEG], hyp, hyp2, hyp3, hyp4, hyp5;
  end;
qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), sufficient;
|miz}));;

let WEIERSTRASS_OF_PROJECTIVE_NEG_OF_WEIERSTRASS = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_point f p
        ==> weierstrass_of_projective f
             (projective_neg (f,a,b) (projective_of_weierstrass f p)) =
            weierstrass_neg (f,a,b) p`,
  ("@binding:EC/projective.ml:227:4:WEIERSTRASS_OF_PROJECTIVE_NEG_OF_WEIERSTRASS:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_point f p
==> weierstrass_of_projective f
    (projective_neg (f,a,b) (projective_of_weierstrass f p)) =
    weierstrass_neg (f,a,b) p) by SIMP_TAC
  [WEIERSTRASS_OF_PROJECTIVE_NEG;
  PROJECTIVE_OF_WEIERSTRASS_POINT;
  WEIERSTRASS_OF_PROJECTIVE_OF_WEIERSTRASS];
|miz}));;

let PROJECTIVE_OF_WEIERSTRASS_NEG = Miz3_inline.prove
 (`!(f:A ring) a b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_point f p
        ==> projective_eq f
             (projective_of_weierstrass f (weierstrass_neg (f,a,b) p))
             (projective_neg (f,a,b) (projective_of_weierstrass f p))`,
  ("@binding:EC/projective.ml:238:4:PROJECTIVE_OF_WEIERSTRASS_NEG:0", {miz|!(f:(A)ring) a b p. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_point f p
==> projective_eq f
    (projective_of_weierstrass f (weierstrass_neg (f,a,b) p))
    (projective_neg (f,a,b) (projective_of_weierstrass f p))) by SIMP_TAC
  [GSYM WEIERSTRASS_OF_PROJECTIVE_EQ;
  PROJECTIVE_OF_WEIERSTRASS_POINT;
  PROJECTIVE_POINT_NEG;
  WEIERSTRASS_POINT_NEG;
  WEIERSTRASS_OF_PROJECTIVE_NEG;
  WEIERSTRASS_OF_PROJECTIVE_OF_WEIERSTRASS];
|miz}));;

let PROJECTIVE_POINT_ADD = Miz3_inline.prove
 (`!(f:A ring) a b p q.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        projective_point f p /\ projective_point f q
        ==> projective_point f (projective_add (f,a,b) p q)`,
  ("@binding:EC/projective.ml:251:4:PROJECTIVE_POINT_ADD:0", {miz|!(f:(A)ring) a b p q. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
projective_point f p /\
projective_point f q
==> projective_point f (projective_add (f,a,b) p q))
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
      ==> projective_point (f :(A)ring)
          (if p2 = ring_0 (f :(A)ring)
           then p1'',p1''',p2'
           else if p2' = ring_0 (f :(A)ring)
                then p1,p1',p2
                else if (p2 = ring_0 (f :(A)ring) <=>
                         p2' = ring_0 (f :(A)ring)) /\
                        ring_mul (f :(A)ring) p1 p2' =
                        ring_mul (f :(A)ring) p1'' p2 /\
                        ring_mul (f :(A)ring) p1' p2' =
                        ring_mul (f :(A)ring) p1''' p2
                     then ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                          (ring_mul (f :(A)ring)
                           (ring_mul (f :(A)ring) p1' p2)
                          (ring_sub (f :(A)ring)
                           (ring_pow (f :(A)ring)
                            (ring_add (f :(A)ring)
                             (ring_mul (f :(A)ring) a
                             (ring_pow (f :(A)ring) p2 2))
                            (ring_mul (f :(A)ring)
                             (ring_of_num (f :(A)ring) 3)
                            (ring_pow (f :(A)ring) p1 2)))
                           2)
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 8)
                          (ring_mul (f :(A)ring)
                           (ring_mul (f :(A)ring) p1' p2)
                          (ring_mul (f :(A)ring) p1 p1'))))),
                          ring_sub (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_add (f :(A)ring)
                            (ring_mul (f :(A)ring) a
                            (ring_pow (f :(A)ring) p2 2))
                           (ring_mul (f :(A)ring)
                            (ring_of_num (f :(A)ring) 3)
                           (ring_pow (f :(A)ring) p1 2)))
                          (ring_sub (f :(A)ring)
                           (ring_mul (f :(A)ring)
                            (ring_of_num (f :(A)ring) 4)
                           (ring_mul (f :(A)ring)
                            (ring_mul (f :(A)ring) p1' p2)
                           (ring_mul (f :(A)ring) p1 p1')))
                          (ring_sub (f :(A)ring)
                           (ring_pow (f :(A)ring)
                            (ring_add (f :(A)ring)
                             (ring_mul (f :(A)ring) a
                             (ring_pow (f :(A)ring) p2 2))
                            (ring_mul (f :(A)ring)
                             (ring_of_num (f :(A)ring) 3)
                            (ring_pow (f :(A)ring) p1 2)))
                           2)
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 8)
                          (ring_mul (f :(A)ring)
                           (ring_mul (f :(A)ring) p1' p2)
                          (ring_mul (f :(A)ring) p1 p1'))))))
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 8)
                          (ring_mul (f :(A)ring)
                           (ring_pow (f :(A)ring) p1' 2)
                          (ring_pow (f :(A)ring)
                           (ring_mul (f :(A)ring) p1' p2)
                          2))),
                          ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 8)
                          (ring_pow (f :(A)ring)
                           (ring_mul (f :(A)ring) p1' p2)
                          3)
                     else if projective_eq (f :(A)ring)
                             (projective_neg ((f :(A)ring),a,b)
                             (p1,p1',p2))
                             (p1'',p1''',p2')
                          then ring_0 (f :(A)ring),
                               ring_1 (f :(A)ring),
                               ring_0 (f :(A)ring)
                          else ring_mul (f :(A)ring)
                               (ring_sub (f :(A)ring)
                                (ring_mul (f :(A)ring) p1'' p2)
                               (ring_mul (f :(A)ring) p1 p2'))
                               (ring_sub (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring)
                                  (ring_pow (f :(A)ring)
                                   (ring_sub (f :(A)ring)
                                    (ring_mul (f :(A)ring) p1''' p2)
                                   (ring_mul (f :(A)ring) p1' p2'))
                                  2)
                                 (ring_mul (f :(A)ring) p2 p2'))
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1'' p2)
                                 (ring_mul (f :(A)ring) p1 p2'))
                                3))
                               (ring_mul (f :(A)ring)
                                (ring_of_num (f :(A)ring) 2)
                               (ring_mul (f :(A)ring)
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1'' p2)
                                 (ring_mul (f :(A)ring) p1 p2'))
                                2)
                               (ring_mul (f :(A)ring) p1 p2')))),
                               ring_sub (f :(A)ring)
                               (ring_mul (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring) p1''' p2)
                                (ring_mul (f :(A)ring) p1' p2'))
                               (ring_sub (f :(A)ring)
                                (ring_mul (f :(A)ring)
                                 (ring_pow (f :(A)ring)
                                  (ring_sub (f :(A)ring)
                                   (ring_mul (f :(A)ring) p1'' p2)
                                  (ring_mul (f :(A)ring) p1 p2'))
                                 2)
                                (ring_mul (f :(A)ring) p1 p2'))
                               (ring_sub (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring)
                                  (ring_pow (f :(A)ring)
                                   (ring_sub (f :(A)ring)
                                    (ring_mul (f :(A)ring) p1''' p2)
                                   (ring_mul (f :(A)ring) p1' p2'))
                                  2)
                                 (ring_mul (f :(A)ring) p2 p2'))
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1'' p2)
                                 (ring_mul (f :(A)ring) p1 p2'))
                                3))
                               (ring_mul (f :(A)ring)
                                (ring_of_num (f :(A)ring) 2)
                               (ring_mul (f :(A)ring)
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1'' p2)
                                 (ring_mul (f :(A)ring) p1 p2'))
                                2)
                               (ring_mul (f :(A)ring) p1 p2'))))))
                               (ring_mul (f :(A)ring)
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1'' p2)
                                 (ring_mul (f :(A)ring) p1 p2'))
                                3)
                               (ring_mul (f :(A)ring) p1' p2')),
                               ring_mul (f :(A)ring)
                               (ring_pow (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring) p1'' p2)
                                (ring_mul (f :(A)ring) p1 p2'))
                               3)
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
      assume ring_mul f p1 p2' = ring_mul f p1'' p2 /\
      ring_mul f p1' p2' = ring_mul f p1''' p2 [hyp4];
      thus ring_mul f (ring_of_num f 2)
      (ring_mul f (ring_mul f p1' p2)
      (ring_sub f
       (ring_pow f
        (ring_add f (ring_mul f a (ring_pow f p2 2))
        (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
       2)
      (ring_mul f (ring_of_num f 8)
      (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))) IN
      ring_carrier f /\
      ring_sub f
      (ring_mul f
       (ring_add f (ring_mul f a (ring_pow f p2 2))
       (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
      (ring_sub f
       (ring_mul f (ring_of_num f 4)
       (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1')))
      (ring_sub f
       (ring_pow f
        (ring_add f (ring_mul f a (ring_pow f p2 2))
        (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
       2)
      (ring_mul f (ring_of_num f 8)
      (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))))
      (ring_mul f (ring_of_num f 8)
      (ring_mul f (ring_pow f p1' 2) (ring_pow f (ring_mul f p1' p2) 2))) IN
      ring_carrier f /\
      ring_mul f (ring_of_num f 8) (ring_pow f (ring_mul f p1' p2) 3) IN
      ring_carrier f
      proof
        ring_mul f (ring_of_num f 2)
        (ring_mul f (ring_mul f p1' p2)
        (ring_sub f
         (ring_pow f
          (ring_add f (ring_mul f a (ring_pow f p2 2))
          (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
         2)
        (ring_mul f (ring_of_num f 8)
        (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))) IN
        ring_carrier f [branch2] by RING_CARRIER_TAC, hyp, hyp2, hyp3, hyp4;
        ring_sub f
        (ring_mul f
         (ring_add f (ring_mul f a (ring_pow f p2 2))
         (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
        (ring_sub f
         (ring_mul f (ring_of_num f 4)
         (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1')))
        (ring_sub f
         (ring_pow f
          (ring_add f (ring_mul f a (ring_pow f p2 2))
          (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
         2)
        (ring_mul f (ring_of_num f 8)
        (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))))
        (ring_mul f (ring_of_num f 8)
        (ring_mul f (ring_pow f p1' 2) (ring_pow f (ring_mul f p1' p2) 2))) IN
        ring_carrier f [branch3] by RING_CARRIER_TAC, hyp, hyp2, hyp3, hyp4;
        ring_mul f (ring_of_num f 8) (ring_pow f (ring_mul f p1' p2) 3) IN
        ring_carrier f [branch4] by RING_CARRIER_TAC, hyp, hyp2, hyp3, hyp4;
      qed by REPEAT STRIP_TAC, hyp, hyp2, hyp3, hyp4, branch2, branch3, branch4;
    end;
    now [branch5]
      assume ~(p2 = ring_0 f) [hyp5];
      assume ~(p2' = ring_0 f) [hyp6];
      assume ~(ring_mul f p1 p2' = ring_mul f p1'' p2 /\
        ring_mul f p1' p2' = ring_mul f p1''' p2) [hyp7];
      assume projective_eq f (projective_neg (f,a,b) (p1,p1',p2)) (p1'',p1''',p2') [hyp8];
      thus ring_0 f IN ring_carrier f /\
      ring_1 f IN ring_carrier f /\
      ring_0 f IN ring_carrier f
      proof
        ring_0 f IN ring_carrier f [branch6] by RING_CARRIER_TAC, hyp, hyp5, hyp6, hyp7, hyp8;
        ring_1 f IN ring_carrier f [branch7] by RING_CARRIER_TAC, hyp, hyp5, hyp6, hyp7, hyp8;
        ring_0 f IN ring_carrier f [branch8] by RING_CARRIER_TAC, hyp, hyp5, hyp6, hyp7, hyp8;
      qed by REPEAT STRIP_TAC, hyp, hyp5, hyp6, hyp7, hyp8, branch6, branch7, branch8;
    end;
    now [branch9]
      assume ~(p2 = ring_0 f) [hyp9];
      assume ~(p2' = ring_0 f) [hyp10];
      assume ~(ring_mul f p1 p2' = ring_mul f p1'' p2 /\
        ring_mul f p1' p2' = ring_mul f p1''' p2) [hyp11];
      assume ~projective_eq f (projective_neg (f,a,b) (p1,p1',p2)) (p1'',p1''',p2') [hyp12];
      thus ring_mul f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
      (ring_sub f
       (ring_sub f
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
         2)
        (ring_mul f p2 p2'))
       (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
      (ring_mul f (ring_of_num f 2)
      (ring_mul f
       (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
      (ring_mul f p1 p2')))) IN
      ring_carrier f /\
      ring_sub f
      (ring_mul f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
      (ring_sub f
       (ring_mul f
        (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
       (ring_mul f p1 p2'))
      (ring_sub f
       (ring_sub f
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
         2)
        (ring_mul f p2 p2'))
       (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
      (ring_mul f (ring_of_num f 2)
      (ring_mul f
       (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
      (ring_mul f p1 p2'))))))
      (ring_mul f
       (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
      (ring_mul f p1' p2')) IN
      ring_carrier f /\
      ring_mul f
      (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
      (ring_mul f p2 p2') IN
      ring_carrier f
      proof
        ring_mul f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
        (ring_sub f
         (ring_sub f
          (ring_mul f
           (ring_pow f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
           2)
          (ring_mul f p2 p2'))
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
        (ring_mul f (ring_of_num f 2)
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
        (ring_mul f p1 p2')))) IN
        ring_carrier f [branch10] by RING_CARRIER_TAC, hyp, hyp9, hyp10, hyp11, hyp12;
        ring_sub f
        (ring_mul f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
        (ring_sub f
         (ring_mul f
          (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
         (ring_mul f p1 p2'))
        (ring_sub f
         (ring_sub f
          (ring_mul f
           (ring_pow f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
           2)
          (ring_mul f p2 p2'))
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
        (ring_mul f (ring_of_num f 2)
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
        (ring_mul f p1 p2'))))))
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
        (ring_mul f p1' p2')) IN
        ring_carrier f [branch11] by RING_CARRIER_TAC, hyp, hyp9, hyp10, hyp11, hyp12;
        ring_mul f
        (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
        (ring_mul f p2 p2') IN
        ring_carrier f [branch12] by RING_CARRIER_TAC, hyp, hyp9, hyp10, hyp11, hyp12;
      qed by REPEAT STRIP_TAC, hyp, hyp9, hyp10, hyp11, hyp12, branch10, branch11, branch12;
    end;
  qed by REPEAT
    (then_ COND_CASES_TAC
       (ASM_REWRITE_TAC
          [projective_add;
          projective_point;
          projective_eq;
          LET_DEF;
          LET_END_DEF])), hyp, branch, branch5, branch9;
qed by REWRITE_TAC
  [FORALL_PAIR_THM;
  projective_add;
  projective_point;
  projective_0;
  projective_eq;
  LET_DEF;
  LET_END_DEF], sufficient;
|miz}));;

let PROJECTIVE_CURVE_ADD = Miz3_inline.prove
 (`!(f:A ring) a b p q.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        projective_curve (f,a,b) p /\ projective_curve (f,a,b) q
        ==> projective_curve (f,a,b) (projective_add (f,a,b) p q)`,
  ("@binding:EC/projective.ml:264:4:PROJECTIVE_CURVE_ADD:0", {miz|!(f:(A)ring) a b p q. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
projective_curve (f,a,b) p /\
projective_curve (f,a,b) q
==> projective_curve (f,a,b) (projective_add (f,a,b) p q))
proof
  forall (f :(A)ring) a b p1 p1' p2 p1'' p1''' p2'.
      field (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      (p1 IN ring_carrier (f :(A)ring) /\
       p1' IN ring_carrier (f :(A)ring) /\
       p2 IN ring_carrier (f :(A)ring) /\
       ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1' 2) p2 =
       ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
       (ring_add (f :(A)ring)
        (ring_mul (f :(A)ring) a
        (ring_mul (f :(A)ring) p1 (ring_pow (f :(A)ring) p2 2)))
       (ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 3)))) /\
      p1'' IN ring_carrier (f :(A)ring) /\
      p1''' IN ring_carrier (f :(A)ring) /\
      p2' IN ring_carrier (f :(A)ring) /\
      ring_mul (f :(A)ring) (ring_pow (f :(A)ring) p1''' 2) p2' =
      ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1'' 3)
      (ring_add (f :(A)ring)
       (ring_mul (f :(A)ring) a
       (ring_mul (f :(A)ring) p1'' (ring_pow (f :(A)ring) p2' 2)))
      (ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2' 3)))
      ==> projective_curve ((f :(A)ring),a,b)
          (if p2 = ring_0 (f :(A)ring)
           then p1'',p1''',p2'
           else if p2' = ring_0 (f :(A)ring)
                then p1,p1',p2
                else if (p2 = ring_0 (f :(A)ring) <=>
                         p2' = ring_0 (f :(A)ring)) /\
                        ring_mul (f :(A)ring) p1 p2' =
                        ring_mul (f :(A)ring) p1'' p2 /\
                        ring_mul (f :(A)ring) p1' p2' =
                        ring_mul (f :(A)ring) p1''' p2
                     then ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                          (ring_mul (f :(A)ring)
                           (ring_mul (f :(A)ring) p1' p2)
                          (ring_sub (f :(A)ring)
                           (ring_pow (f :(A)ring)
                            (ring_add (f :(A)ring)
                             (ring_mul (f :(A)ring) a
                             (ring_pow (f :(A)ring) p2 2))
                            (ring_mul (f :(A)ring)
                             (ring_of_num (f :(A)ring) 3)
                            (ring_pow (f :(A)ring) p1 2)))
                           2)
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 8)
                          (ring_mul (f :(A)ring)
                           (ring_mul (f :(A)ring) p1' p2)
                          (ring_mul (f :(A)ring) p1 p1'))))),
                          ring_sub (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_add (f :(A)ring)
                            (ring_mul (f :(A)ring) a
                            (ring_pow (f :(A)ring) p2 2))
                           (ring_mul (f :(A)ring)
                            (ring_of_num (f :(A)ring) 3)
                           (ring_pow (f :(A)ring) p1 2)))
                          (ring_sub (f :(A)ring)
                           (ring_mul (f :(A)ring)
                            (ring_of_num (f :(A)ring) 4)
                           (ring_mul (f :(A)ring)
                            (ring_mul (f :(A)ring) p1' p2)
                           (ring_mul (f :(A)ring) p1 p1')))
                          (ring_sub (f :(A)ring)
                           (ring_pow (f :(A)ring)
                            (ring_add (f :(A)ring)
                             (ring_mul (f :(A)ring) a
                             (ring_pow (f :(A)ring) p2 2))
                            (ring_mul (f :(A)ring)
                             (ring_of_num (f :(A)ring) 3)
                            (ring_pow (f :(A)ring) p1 2)))
                           2)
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 8)
                          (ring_mul (f :(A)ring)
                           (ring_mul (f :(A)ring) p1' p2)
                          (ring_mul (f :(A)ring) p1 p1'))))))
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 8)
                          (ring_mul (f :(A)ring)
                           (ring_pow (f :(A)ring) p1' 2)
                          (ring_pow (f :(A)ring)
                           (ring_mul (f :(A)ring) p1' p2)
                          2))),
                          ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 8)
                          (ring_pow (f :(A)ring)
                           (ring_mul (f :(A)ring) p1' p2)
                          3)
                     else if projective_eq (f :(A)ring)
                             (projective_neg ((f :(A)ring),a,b)
                             (p1,p1',p2))
                             (p1'',p1''',p2')
                          then ring_0 (f :(A)ring),
                               ring_1 (f :(A)ring),
                               ring_0 (f :(A)ring)
                          else ring_mul (f :(A)ring)
                               (ring_sub (f :(A)ring)
                                (ring_mul (f :(A)ring) p1'' p2)
                               (ring_mul (f :(A)ring) p1 p2'))
                               (ring_sub (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring)
                                  (ring_pow (f :(A)ring)
                                   (ring_sub (f :(A)ring)
                                    (ring_mul (f :(A)ring) p1''' p2)
                                   (ring_mul (f :(A)ring) p1' p2'))
                                  2)
                                 (ring_mul (f :(A)ring) p2 p2'))
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1'' p2)
                                 (ring_mul (f :(A)ring) p1 p2'))
                                3))
                               (ring_mul (f :(A)ring)
                                (ring_of_num (f :(A)ring) 2)
                               (ring_mul (f :(A)ring)
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1'' p2)
                                 (ring_mul (f :(A)ring) p1 p2'))
                                2)
                               (ring_mul (f :(A)ring) p1 p2')))),
                               ring_sub (f :(A)ring)
                               (ring_mul (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring) p1''' p2)
                                (ring_mul (f :(A)ring) p1' p2'))
                               (ring_sub (f :(A)ring)
                                (ring_mul (f :(A)ring)
                                 (ring_pow (f :(A)ring)
                                  (ring_sub (f :(A)ring)
                                   (ring_mul (f :(A)ring) p1'' p2)
                                  (ring_mul (f :(A)ring) p1 p2'))
                                 2)
                                (ring_mul (f :(A)ring) p1 p2'))
                               (ring_sub (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring)
                                  (ring_pow (f :(A)ring)
                                   (ring_sub (f :(A)ring)
                                    (ring_mul (f :(A)ring) p1''' p2)
                                   (ring_mul (f :(A)ring) p1' p2'))
                                  2)
                                 (ring_mul (f :(A)ring) p2 p2'))
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1'' p2)
                                 (ring_mul (f :(A)ring) p1 p2'))
                                3))
                               (ring_mul (f :(A)ring)
                                (ring_of_num (f :(A)ring) 2)
                               (ring_mul (f :(A)ring)
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1'' p2)
                                 (ring_mul (f :(A)ring) p1 p2'))
                                2)
                               (ring_mul (f :(A)ring) p1 p2'))))))
                               (ring_mul (f :(A)ring)
                                (ring_pow (f :(A)ring)
                                 (ring_sub (f :(A)ring)
                                  (ring_mul (f :(A)ring) p1'' p2)
                                 (ring_mul (f :(A)ring) p1 p2'))
                                3)
                               (ring_mul (f :(A)ring) p1' p2')),
                               ring_mul (f :(A)ring)
                               (ring_pow (f :(A)ring)
                                (ring_sub (f :(A)ring)
                                 (ring_mul (f :(A)ring) p1'' p2)
                                (ring_mul (f :(A)ring) p1 p2'))
                               3)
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
     ring_mul f (ring_pow f p1' 2) p2 =
     ring_add f (ring_pow f p1 3)
     (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
     (ring_mul f b (ring_pow f p2 3)))) /\
    p1'' IN ring_carrier f /\
    p1''' IN ring_carrier f /\
    p2' IN ring_carrier f /\
    ring_mul f (ring_pow f p1''' 2) p2' =
    ring_add f (ring_pow f p1'' 3)
    (ring_add f (ring_mul f a (ring_mul f p1'' (ring_pow f p2' 2)))
    (ring_mul f b (ring_pow f p2' 3))) [hyp];
    field f [part] by MESON_TAC, hyp;
    a IN ring_carrier f [part2] by MESON_TAC, hyp;
    b IN ring_carrier f [part3] by MESON_TAC, hyp;
    p1 IN ring_carrier f [part4] by MESON_TAC, hyp;
    p1' IN ring_carrier f [part5] by MESON_TAC, hyp;
    p2 IN ring_carrier f [part6] by MESON_TAC, hyp;
    ring_mul f (ring_pow f p1' 2) p2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
    (ring_mul f b (ring_pow f p2 3))) [part7] by MESON_TAC, hyp;
    p1'' IN ring_carrier f [part8] by MESON_TAC, hyp;
    p1''' IN ring_carrier f [part9] by MESON_TAC, hyp;
    p2' IN ring_carrier f [part10] by MESON_TAC, hyp;
    ring_mul f (ring_pow f p1''' 2) p2' =
    ring_add f (ring_pow f p1'' 3)
    (ring_add f (ring_mul f a (ring_mul f p1'' (ring_pow f p2' 2)))
    (ring_mul f b (ring_pow f p2' 3))) [part11] by MESON_TAC, hyp;
    now [branch]
      assume ~(p2 = ring_0 f) [hyp2];
      assume ~(p2' = ring_0 f) [hyp3];
      assume ring_mul f p1 p2' = ring_mul f p1'' p2 /\
      ring_mul f p1' p2' = ring_mul f p1''' p2 [hyp4];
      thus ring_mul f (ring_of_num f 2)
      (ring_mul f (ring_mul f p1' p2)
      (ring_sub f
       (ring_pow f
        (ring_add f (ring_mul f a (ring_pow f p2 2))
        (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
       2)
      (ring_mul f (ring_of_num f 8)
      (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))) IN
      ring_carrier f /\
      ring_sub f
      (ring_mul f
       (ring_add f (ring_mul f a (ring_pow f p2 2))
       (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
      (ring_sub f
       (ring_mul f (ring_of_num f 4)
       (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1')))
      (ring_sub f
       (ring_pow f
        (ring_add f (ring_mul f a (ring_pow f p2 2))
        (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
       2)
      (ring_mul f (ring_of_num f 8)
      (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))))
      (ring_mul f (ring_of_num f 8)
      (ring_mul f (ring_pow f p1' 2) (ring_pow f (ring_mul f p1' p2) 2))) IN
      ring_carrier f /\
      ring_mul f (ring_of_num f 8) (ring_pow f (ring_mul f p1' p2) 3) IN
      ring_carrier f /\
      ring_mul f
      (ring_pow f
       (ring_sub f
        (ring_mul f
         (ring_add f (ring_mul f a (ring_pow f p2 2))
         (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
        (ring_sub f
         (ring_mul f (ring_of_num f 4)
         (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1')))
        (ring_sub f
         (ring_pow f
          (ring_add f (ring_mul f a (ring_pow f p2 2))
          (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
         2)
        (ring_mul f (ring_of_num f 8)
        (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))))
       (ring_mul f (ring_of_num f 8)
       (ring_mul f (ring_pow f p1' 2) (ring_pow f (ring_mul f p1' p2) 2))))
      2)
      (ring_mul f (ring_of_num f 8) (ring_pow f (ring_mul f p1' p2) 3)) =
      ring_add f
      (ring_pow f
       (ring_mul f (ring_of_num f 2)
       (ring_mul f (ring_mul f p1' p2)
       (ring_sub f
        (ring_pow f
         (ring_add f (ring_mul f a (ring_pow f p2 2))
         (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
        2)
       (ring_mul f (ring_of_num f 8)
       (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))))
      3)
      (ring_add f
       (ring_mul f a
       (ring_mul f
        (ring_mul f (ring_of_num f 2)
        (ring_mul f (ring_mul f p1' p2)
        (ring_sub f
         (ring_pow f
          (ring_add f (ring_mul f a (ring_pow f p2 2))
          (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
         2)
        (ring_mul f (ring_of_num f 8)
        (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))))
       (ring_pow f
        (ring_mul f (ring_of_num f 8) (ring_pow f (ring_mul f p1' p2) 3))
       2)))
      (ring_mul f b
      (ring_pow f
       (ring_mul f (ring_of_num f 8) (ring_pow f (ring_mul f p1' p2) 3))
      3)))
      proof
        ring_mul f (ring_of_num f 2)
        (ring_mul f (ring_mul f p1' p2)
        (ring_sub f
         (ring_pow f
          (ring_add f (ring_mul f a (ring_pow f p2 2))
          (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
         2)
        (ring_mul f (ring_of_num f 8)
        (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))) IN
        ring_carrier f [branch2] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp2, hyp3, hyp4;
        ring_sub f
        (ring_mul f
         (ring_add f (ring_mul f a (ring_pow f p2 2))
         (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
        (ring_sub f
         (ring_mul f (ring_of_num f 4)
         (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1')))
        (ring_sub f
         (ring_pow f
          (ring_add f (ring_mul f a (ring_pow f p2 2))
          (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
         2)
        (ring_mul f (ring_of_num f 8)
        (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))))
        (ring_mul f (ring_of_num f 8)
        (ring_mul f (ring_pow f p1' 2) (ring_pow f (ring_mul f p1' p2) 2))) IN
        ring_carrier f [branch3] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp2, hyp3, hyp4;
        ring_mul f (ring_of_num f 8) (ring_pow f (ring_mul f p1' p2) 3) IN
        ring_carrier f [branch4] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp2, hyp3, hyp4;
        ring_mul f
        (ring_pow f
         (ring_sub f
          (ring_mul f
           (ring_add f (ring_mul f a (ring_pow f p2 2))
           (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
          (ring_sub f
           (ring_mul f (ring_of_num f 4)
           (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1')))
          (ring_sub f
           (ring_pow f
            (ring_add f (ring_mul f a (ring_pow f p2 2))
            (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
           2)
          (ring_mul f (ring_of_num f 8)
          (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))))
         (ring_mul f (ring_of_num f 8)
         (ring_mul f (ring_pow f p1' 2) (ring_pow f (ring_mul f p1' p2) 2))))
        2)
        (ring_mul f (ring_of_num f 8) (ring_pow f (ring_mul f p1' p2) 3)) =
        ring_add f
        (ring_pow f
         (ring_mul f (ring_of_num f 2)
         (ring_mul f (ring_mul f p1' p2)
         (ring_sub f
          (ring_pow f
           (ring_add f (ring_mul f a (ring_pow f p2 2))
           (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
          2)
         (ring_mul f (ring_of_num f 8)
         (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))))
        3)
        (ring_add f
         (ring_mul f a
         (ring_mul f
          (ring_mul f (ring_of_num f 2)
          (ring_mul f (ring_mul f p1' p2)
          (ring_sub f
           (ring_pow f
            (ring_add f (ring_mul f a (ring_pow f p2 2))
            (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
           2)
          (ring_mul f (ring_of_num f 8)
          (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))))
         (ring_pow f
          (ring_mul f (ring_of_num f 8) (ring_pow f (ring_mul f p1' p2) 3))
         2)))
        (ring_mul f b
        (ring_pow f
         (ring_mul f (ring_of_num f 8) (ring_pow f (ring_mul f p1' p2) 3))
        3))) [branch5]
        proof
          ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
          (ring_mul f b (ring_pow f p2 3))) =
          ring_mul f (ring_pow f p1' 2) p2
          ==> ring_add f (ring_pow f p1'' 3)
              (ring_add f (ring_mul f a (ring_mul f p1'' (ring_pow f p2' 2)))
              (ring_mul f b (ring_pow f p2' 3))) =
              ring_mul f (ring_pow f p1''' 2) p2'
          ==> ring_mul f
              (ring_pow f
               (ring_sub f
                (ring_mul f
                 (ring_add f (ring_mul f a (ring_pow f p2 2))
                 (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
                (ring_sub f
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1')))
                (ring_sub f
                 (ring_pow f
                  (ring_add f (ring_mul f a (ring_pow f p2 2))
                  (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
                 2)
                (ring_mul f (ring_of_num f 8)
                (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))))
               (ring_mul f (ring_of_num f 8)
               (ring_mul f (ring_pow f p1' 2) (ring_pow f (ring_mul f p1' p2) 2))))
              2)
              (ring_mul f (ring_of_num f 8) (ring_pow f (ring_mul f p1' p2) 3)) =
              ring_add f
              (ring_pow f
               (ring_mul f (ring_of_num f 2)
               (ring_mul f (ring_mul f p1' p2)
               (ring_sub f
                (ring_pow f
                 (ring_add f (ring_mul f a (ring_pow f p2 2))
                 (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
                2)
               (ring_mul f (ring_of_num f 8)
               (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))))
              3)
              (ring_add f
               (ring_mul f a
               (ring_mul f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f (ring_mul f p1' p2)
                (ring_sub f
                 (ring_pow f
                  (ring_add f (ring_mul f a (ring_pow f p2 2))
                  (ring_mul f (ring_of_num f 3) (ring_pow f p1 2)))
                 2)
                (ring_mul f (ring_of_num f 8)
                (ring_mul f (ring_mul f p1' p2) (ring_mul f p1 p1'))))))
               (ring_pow f
                (ring_mul f (ring_of_num f 8) (ring_pow f (ring_mul f p1' p2) 3))
               2)))
              (ring_mul f b
              (ring_pow f
               (ring_mul f (ring_of_num f 8) (ring_pow f (ring_mul f p1' p2) 3))
              3))) [sufficient2] by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]), part, part2, part3, part4, part5, part6, part8, part9, part10, hyp2, hyp3, hyp4;
        qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC SYM)), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp2, hyp3, hyp4, sufficient2;
      qed by REPEAT STRIP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp2, hyp3, hyp4, branch2, branch3, branch4, branch5;
    end;
    now [branch6]
      assume ~(p2 = ring_0 f) [hyp5];
      assume ~(p2' = ring_0 f) [hyp6];
      assume ~(ring_mul f p1 p2' = ring_mul f p1'' p2 /\
        ring_mul f p1' p2' = ring_mul f p1''' p2) [hyp7];
      assume projective_eq f (projective_neg (f,a,b) (p1,p1',p2)) (p1'',p1''',p2') [hyp8];
      thus ring_0 f IN ring_carrier f /\
      ring_1 f IN ring_carrier f /\
      ring_0 f IN ring_carrier f /\
      ring_mul f (ring_pow f (ring_1 f) 2) (ring_0 f) =
      ring_add f (ring_pow f (ring_0 f) 3)
      (ring_add f
       (ring_mul f a (ring_mul f (ring_0 f) (ring_pow f (ring_0 f) 2)))
      (ring_mul f b (ring_pow f (ring_0 f) 3)))
      proof
        ring_0 f IN ring_carrier f [branch7] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp5, hyp6, hyp7, hyp8;
        ring_1 f IN ring_carrier f [branch8] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp5, hyp6, hyp7, hyp8;
        ring_0 f IN ring_carrier f [branch9] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp5, hyp6, hyp7, hyp8;
        ring_mul f (ring_pow f (ring_1 f) 2) (ring_0 f) =
        ring_add f (ring_pow f (ring_0 f) 3)
        (ring_add f
         (ring_mul f a (ring_mul f (ring_0 f) (ring_pow f (ring_0 f) 2)))
        (ring_mul f b (ring_pow f (ring_0 f) 3))) [branch10]
        proof
          ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
          (ring_mul f b (ring_pow f p2 3))) =
          ring_mul f (ring_pow f p1' 2) p2
          ==> ring_add f (ring_pow f p1'' 3)
              (ring_add f (ring_mul f a (ring_mul f p1'' (ring_pow f p2' 2)))
              (ring_mul f b (ring_pow f p2' 3))) =
              ring_mul f (ring_pow f p1''' 2) p2'
          ==> ring_mul f (ring_pow f (ring_1 f) 2) (ring_0 f) =
              ring_add f (ring_pow f (ring_0 f) 3)
              (ring_add f
               (ring_mul f a (ring_mul f (ring_0 f) (ring_pow f (ring_0 f) 2)))
              (ring_mul f b (ring_pow f (ring_0 f) 3))) [sufficient3] by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]), part, part2, part3, part4, part5, part6, part8, part9, part10, hyp5, hyp6, hyp7, hyp8;
        qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC SYM)), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp5, hyp6, hyp7, hyp8, sufficient3;
      qed by REPEAT STRIP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp5, hyp6, hyp7, hyp8, branch7, branch8, branch9, branch10;
    end;
    now [branch11]
      assume ~(p2 = ring_0 f) [hyp9];
      assume ~(p2' = ring_0 f) [hyp10];
      assume ~(ring_mul f p1 p2' = ring_mul f p1'' p2 /\
        ring_mul f p1' p2' = ring_mul f p1''' p2) [hyp11];
      assume ~projective_eq f (projective_neg (f,a,b) (p1,p1',p2)) (p1'',p1''',p2') [hyp12];
      thus ring_mul f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
      (ring_sub f
       (ring_sub f
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
         2)
        (ring_mul f p2 p2'))
       (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
      (ring_mul f (ring_of_num f 2)
      (ring_mul f
       (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
      (ring_mul f p1 p2')))) IN
      ring_carrier f /\
      ring_sub f
      (ring_mul f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
      (ring_sub f
       (ring_mul f
        (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
       (ring_mul f p1 p2'))
      (ring_sub f
       (ring_sub f
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
         2)
        (ring_mul f p2 p2'))
       (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
      (ring_mul f (ring_of_num f 2)
      (ring_mul f
       (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
      (ring_mul f p1 p2'))))))
      (ring_mul f
       (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
      (ring_mul f p1' p2')) IN
      ring_carrier f /\
      ring_mul f
      (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
      (ring_mul f p2 p2') IN
      ring_carrier f /\
      ring_mul f
      (ring_pow f
       (ring_sub f
        (ring_mul f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
        (ring_sub f
         (ring_mul f
          (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
          2)
         (ring_mul f p1 p2'))
        (ring_sub f
         (ring_sub f
          (ring_mul f
           (ring_pow f
            (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
           2)
          (ring_mul f p2 p2'))
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
        (ring_mul f (ring_of_num f 2)
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
        (ring_mul f p1 p2'))))))
       (ring_mul f
        (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
       (ring_mul f p1' p2')))
      2)
      (ring_mul f
       (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
      (ring_mul f p2 p2')) =
      ring_add f
      (ring_pow f
       (ring_mul f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
       (ring_sub f
        (ring_sub f
         (ring_mul f
          (ring_pow f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
          2)
         (ring_mul f p2 p2'))
        (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
       (ring_mul f (ring_of_num f 2)
       (ring_mul f
        (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
       (ring_mul f p1 p2')))))
      3)
      (ring_add f
       (ring_mul f a
       (ring_mul f
        (ring_mul f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
        (ring_sub f
         (ring_sub f
          (ring_mul f
           (ring_pow f
            (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
           2)
          (ring_mul f p2 p2'))
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
        (ring_mul f (ring_of_num f 2)
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
        (ring_mul f p1 p2')))))
       (ring_pow f
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
        (ring_mul f p2 p2'))
       2)))
      (ring_mul f b
      (ring_pow f
       (ring_mul f
        (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
       (ring_mul f p2 p2'))
      3)))
      proof
        ring_mul f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
        (ring_sub f
         (ring_sub f
          (ring_mul f
           (ring_pow f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
           2)
          (ring_mul f p2 p2'))
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
        (ring_mul f (ring_of_num f 2)
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
        (ring_mul f p1 p2')))) IN
        ring_carrier f [branch12] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp9, hyp10, hyp11, hyp12;
        ring_sub f
        (ring_mul f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
        (ring_sub f
         (ring_mul f
          (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
         (ring_mul f p1 p2'))
        (ring_sub f
         (ring_sub f
          (ring_mul f
           (ring_pow f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
           2)
          (ring_mul f p2 p2'))
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
        (ring_mul f (ring_of_num f 2)
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
        (ring_mul f p1 p2'))))))
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
        (ring_mul f p1' p2')) IN
        ring_carrier f [branch13] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp9, hyp10, hyp11, hyp12;
        ring_mul f
        (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
        (ring_mul f p2 p2') IN
        ring_carrier f [branch14] by TRY RING_CARRIER_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp9, hyp10, hyp11, hyp12;
        ring_mul f
        (ring_pow f
         (ring_sub f
          (ring_mul f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
          (ring_sub f
           (ring_mul f
            (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
            2)
           (ring_mul f p1 p2'))
          (ring_sub f
           (ring_sub f
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
             2)
            (ring_mul f p2 p2'))
           (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f
           (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
          (ring_mul f p1 p2'))))))
         (ring_mul f
          (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
         (ring_mul f p1' p2')))
        2)
        (ring_mul f
         (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
        (ring_mul f p2 p2')) =
        ring_add f
        (ring_pow f
         (ring_mul f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
         (ring_sub f
          (ring_sub f
           (ring_mul f
            (ring_pow f (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
            2)
           (ring_mul f p2 p2'))
          (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
         (ring_mul f (ring_of_num f 2)
         (ring_mul f
          (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
         (ring_mul f p1 p2')))))
        3)
        (ring_add f
         (ring_mul f a
         (ring_mul f
          (ring_mul f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
          (ring_sub f
           (ring_sub f
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
             2)
            (ring_mul f p2 p2'))
           (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f
           (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 2)
          (ring_mul f p1 p2')))))
         (ring_pow f
          (ring_mul f
           (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
          (ring_mul f p2 p2'))
         2)))
        (ring_mul f b
        (ring_pow f
         (ring_mul f
          (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2')) 3)
         (ring_mul f p2 p2'))
        3))) [branch15]
        proof
          ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a (ring_mul f p1 (ring_pow f p2 2)))
          (ring_mul f b (ring_pow f p2 3))) =
          ring_mul f (ring_pow f p1' 2) p2
          ==> ring_add f (ring_pow f p1'' 3)
              (ring_add f (ring_mul f a (ring_mul f p1'' (ring_pow f p2' 2)))
              (ring_mul f b (ring_pow f p2' 3))) =
              ring_mul f (ring_pow f p1''' 2) p2'
          ==> ring_mul f
              (ring_pow f
               (ring_sub f
                (ring_mul f
                 (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
                (ring_sub f
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
                  2)
                 (ring_mul f p1 p2'))
                (ring_sub f
                 (ring_sub f
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
                   2)
                  (ring_mul f p2 p2'))
                 (ring_pow f
                  (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
                 2)
                (ring_mul f p1 p2'))))))
               (ring_mul f
                (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
                3)
               (ring_mul f p1' p2')))
              2)
              (ring_mul f
               (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
               3)
              (ring_mul f p2 p2')) =
              ring_add f
              (ring_pow f
               (ring_mul f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
               (ring_sub f
                (ring_sub f
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
                  2)
                 (ring_mul f p2 p2'))
                (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
                3))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f
                (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
                2)
               (ring_mul f p1 p2')))))
              3)
              (ring_add f
               (ring_mul f a
               (ring_mul f
                (ring_mul f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
                (ring_sub f
                 (ring_sub f
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f p1''' p2) (ring_mul f p1' p2'))
                   2)
                  (ring_mul f p2 p2'))
                 (ring_pow f
                  (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
                 2)
                (ring_mul f p1 p2')))))
               (ring_pow f
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
                 3)
                (ring_mul f p2 p2'))
               2)))
              (ring_mul f b
              (ring_pow f
               (ring_mul f
                (ring_pow f (ring_sub f (ring_mul f p1'' p2) (ring_mul f p1 p2'))
                3)
               (ring_mul f p2 p2'))
              3))) [sufficient4] by (W ((o) ((o) MATCH_MP_TAC INTEGRAL_DOMAIN_RULE) snd) THEN ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]), part, part2, part3, part4, part5, part6, part8, part9, part10, hyp9, hyp10, hyp11, hyp12;
        qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC SYM)), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp9, hyp10, hyp11, hyp12, sufficient4;
      qed by REPEAT STRIP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, hyp9, hyp10, hyp11, hyp12, branch12, branch13, branch14, branch15;
    end;
  qed by REPEAT
    (then_ COND_CASES_TAC
       (ASM_REWRITE_TAC
          [projective_add;
          projective_curve;
          projective_eq;
          LET_DEF;
          LET_END_DEF])), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, branch, branch6, branch11;
qed by REWRITE_TAC
  [FORALL_PAIR_THM;
  projective_add;
  projective_curve;
  projective_0;
  projective_eq;
  LET_DEF;
  LET_END_DEF], sufficient;
|miz}));;

let WEIERSTRASS_OF_PROJECTIVE_ADD = Miz3_inline.prove
 (`!(f:A ring) a b p q.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        projective_point f p /\ projective_point f q
        ==> weierstrass_of_projective f (projective_add (f,a,b) p q) =
            weierstrass_add (f,a,b)
             (weierstrass_of_projective f p)
             (weierstrass_of_projective f q)`,
  ("@binding:EC/projective.ml:280:4:WEIERSTRASS_OF_PROJECTIVE_ADD:0", {miz|!(f :(A)ring) a b p q.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    ~(ring_char (f :(A)ring) = 3) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    projective_point (f :(A)ring) p /\
    projective_point (f :(A)ring) q
    ==> weierstrass_of_projective (f :(A)ring)
        (projective_add ((f :(A)ring),a,b) p q) =
        weierstrass_add ((f :(A)ring),a,b)
        (weierstrass_of_projective (f :(A)ring) p)
        (weierstrass_of_projective (f :(A)ring) q) [1]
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
      ==> weierstrass_of_projective (f :(A)ring)
          (projective_add ((f :(A)ring),a,b) (x1,y1,z1) (x2,y2,z2)) =
          weierstrass_add ((f :(A)ring),a,b)
          (weierstrass_of_projective (f :(A)ring) (x1,y1,z1))
          (weierstrass_of_projective (f :(A)ring) (x2,y2,z2)) [2]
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
    ==> weierstrass_of_projective f
    (projective_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) =
    weierstrass_add (f,a,b) (weierstrass_of_projective f (x1,y1,z1))
    (weierstrass_of_projective f (x2,y2,z2)) [3]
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
      ==> weierstrass_of_projective f
          (if z1 = ring_0 f
           then x2,y2,z2
           else if z2 = ring_0 f
                then x1,y1,z1
                else if projective_eq f (x1,y1,z1) (x2,y2,z2)
                     then let t =
                              ring_add f
                              (ring_mul f a (ring_pow f z1 2))
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x1 2))
                          and u = ring_mul f y1 z1 in
                          let v = ring_mul f u (ring_mul f x1 y1) in
                          let w =
                              ring_sub f (ring_pow f t 2)
                              (ring_mul f (ring_of_num f 8) v) in
                          ring_mul f (ring_of_num f 2) (ring_mul f u w),
                          ring_sub f
                          (ring_mul f t
                          (ring_sub f (ring_mul f (ring_of_num f 4) v)
                          w))
                          (ring_mul f (ring_of_num f 8)
                          (ring_mul f (ring_pow f y1 2)
                          (ring_pow f u 2))),
                          ring_mul f (ring_of_num f 8) (ring_pow f u 3)
                     else if projective_eq f
                             (projective_neg (f,a,b) (x1,y1,z1))
                             (x2,y2,z2)
                          then projective_0 (f,a,b)
                          else let u =
                                   ring_sub f (ring_mul f y2 z1)
                                   (ring_mul f y1 z2)
                               and v =
                                   ring_sub f (ring_mul f x2 z1)
                                   (ring_mul f x1 z2) in
                               let w =
                                   ring_sub f
                                   (ring_sub f
                                    (ring_mul f (ring_pow f u 2)
                                    (ring_mul f z1 z2))
                                   (ring_pow f v 3))
                                   (ring_mul f (ring_of_num f 2)
                                   (ring_mul f (ring_pow f v 2)
                                   (ring_mul f x1 z2))) in
                               ring_mul f v w,
                               ring_sub f
                               (ring_mul f u
                               (ring_sub f
                                (ring_mul f (ring_pow f v 2)
                                (ring_mul f x1 z2))
                               w))
                               (ring_mul f (ring_pow f v 3)
                               (ring_mul f y1 z2)),
                               ring_mul f (ring_pow f v 3)
                               (ring_mul f z1 z2)) =
          weierstrass_add (f,a,b)
          (if z1 = ring_0 f
           then NONE
           else SOME (ring_div f x1 z1,ring_div f y1 z1))
          (if z2 = ring_0 f
           then NONE
           else SOME (ring_div f x2 z2,ring_div f y2 z2)) [15]
      proof
        assume z2 = ring_0 f [16];
        assume z1 = ring_0 f [17];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [weierstrass_of_projective; weierstrass_add]),14,13,12,11,10,9,8,7,6,5,4,17,16;
      ~(z2 = ring_0 f)
      ==> z1 = ring_0 f
      ==> weierstrass_of_projective f
          (if z1 = ring_0 f
           then x2,y2,z2
           else if z2 = ring_0 f
                then x1,y1,z1
                else if projective_eq f (x1,y1,z1) (x2,y2,z2)
                     then let t =
                              ring_add f
                              (ring_mul f a (ring_pow f z1 2))
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x1 2))
                          and u = ring_mul f y1 z1 in
                          let v = ring_mul f u (ring_mul f x1 y1) in
                          let w =
                              ring_sub f (ring_pow f t 2)
                              (ring_mul f (ring_of_num f 8) v) in
                          ring_mul f (ring_of_num f 2) (ring_mul f u w),
                          ring_sub f
                          (ring_mul f t
                          (ring_sub f (ring_mul f (ring_of_num f 4) v)
                          w))
                          (ring_mul f (ring_of_num f 8)
                          (ring_mul f (ring_pow f y1 2)
                          (ring_pow f u 2))),
                          ring_mul f (ring_of_num f 8) (ring_pow f u 3)
                     else if projective_eq f
                             (projective_neg (f,a,b) (x1,y1,z1))
                             (x2,y2,z2)
                          then projective_0 (f,a,b)
                          else let u =
                                   ring_sub f (ring_mul f y2 z1)
                                   (ring_mul f y1 z2)
                               and v =
                                   ring_sub f (ring_mul f x2 z1)
                                   (ring_mul f x1 z2) in
                               let w =
                                   ring_sub f
                                   (ring_sub f
                                    (ring_mul f (ring_pow f u 2)
                                    (ring_mul f z1 z2))
                                   (ring_pow f v 3))
                                   (ring_mul f (ring_of_num f 2)
                                   (ring_mul f (ring_pow f v 2)
                                   (ring_mul f x1 z2))) in
                               ring_mul f v w,
                               ring_sub f
                               (ring_mul f u
                               (ring_sub f
                                (ring_mul f (ring_pow f v 2)
                                (ring_mul f x1 z2))
                               w))
                               (ring_mul f (ring_pow f v 3)
                               (ring_mul f y1 z2)),
                               ring_mul f (ring_pow f v 3)
                               (ring_mul f z1 z2)) =
          weierstrass_add (f,a,b)
          (if z1 = ring_0 f
           then NONE
           else SOME (ring_div f x1 z1,ring_div f y1 z1))
          (if z2 = ring_0 f
           then NONE
           else SOME (ring_div f x2 z2,ring_div f y2 z2)) [18]
      proof
        assume ~(z2 = ring_0 f) [19];
        assume z1 = ring_0 f [20];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [weierstrass_of_projective; weierstrass_add]),14,13,12,11,10,9,8,7,6,5,4,20,19;
      z2 = ring_0 f
      ==> ~(z1 = ring_0 f)
      ==> weierstrass_of_projective f
          (if z1 = ring_0 f
           then x2,y2,z2
           else if z2 = ring_0 f
                then x1,y1,z1
                else if projective_eq f (x1,y1,z1) (x2,y2,z2)
                     then let t =
                              ring_add f
                              (ring_mul f a (ring_pow f z1 2))
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x1 2))
                          and u = ring_mul f y1 z1 in
                          let v = ring_mul f u (ring_mul f x1 y1) in
                          let w =
                              ring_sub f (ring_pow f t 2)
                              (ring_mul f (ring_of_num f 8) v) in
                          ring_mul f (ring_of_num f 2) (ring_mul f u w),
                          ring_sub f
                          (ring_mul f t
                          (ring_sub f (ring_mul f (ring_of_num f 4) v)
                          w))
                          (ring_mul f (ring_of_num f 8)
                          (ring_mul f (ring_pow f y1 2)
                          (ring_pow f u 2))),
                          ring_mul f (ring_of_num f 8) (ring_pow f u 3)
                     else if projective_eq f
                             (projective_neg (f,a,b) (x1,y1,z1))
                             (x2,y2,z2)
                          then projective_0 (f,a,b)
                          else let u =
                                   ring_sub f (ring_mul f y2 z1)
                                   (ring_mul f y1 z2)
                               and v =
                                   ring_sub f (ring_mul f x2 z1)
                                   (ring_mul f x1 z2) in
                               let w =
                                   ring_sub f
                                   (ring_sub f
                                    (ring_mul f (ring_pow f u 2)
                                    (ring_mul f z1 z2))
                                   (ring_pow f v 3))
                                   (ring_mul f (ring_of_num f 2)
                                   (ring_mul f (ring_pow f v 2)
                                   (ring_mul f x1 z2))) in
                               ring_mul f v w,
                               ring_sub f
                               (ring_mul f u
                               (ring_sub f
                                (ring_mul f (ring_pow f v 2)
                                (ring_mul f x1 z2))
                               w))
                               (ring_mul f (ring_pow f v 3)
                               (ring_mul f y1 z2)),
                               ring_mul f (ring_pow f v 3)
                               (ring_mul f z1 z2)) =
          weierstrass_add (f,a,b)
          (if z1 = ring_0 f
           then NONE
           else SOME (ring_div f x1 z1,ring_div f y1 z1))
          (if z2 = ring_0 f
           then NONE
           else SOME (ring_div f x2 z2,ring_div f y2 z2)) [21]
      proof
        assume z2 = ring_0 f [22];
        assume ~(z1 = ring_0 f) [23];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [weierstrass_of_projective; weierstrass_add]),14,13,12,11,10,9,8,7,6,5,4,23,22;
      ~(z2 = ring_0 f)
      ==> ~(z1 = ring_0 f)
      ==> weierstrass_of_projective f
          (if z1 = ring_0 f
           then x2,y2,z2
           else if z2 = ring_0 f
                then x1,y1,z1
                else if projective_eq f (x1,y1,z1) (x2,y2,z2)
                     then let t =
                              ring_add f
                              (ring_mul f a (ring_pow f z1 2))
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x1 2))
                          and u = ring_mul f y1 z1 in
                          let v = ring_mul f u (ring_mul f x1 y1) in
                          let w =
                              ring_sub f (ring_pow f t 2)
                              (ring_mul f (ring_of_num f 8) v) in
                          ring_mul f (ring_of_num f 2) (ring_mul f u w),
                          ring_sub f
                          (ring_mul f t
                          (ring_sub f (ring_mul f (ring_of_num f 4) v)
                          w))
                          (ring_mul f (ring_of_num f 8)
                          (ring_mul f (ring_pow f y1 2)
                          (ring_pow f u 2))),
                          ring_mul f (ring_of_num f 8) (ring_pow f u 3)
                     else if projective_eq f
                             (projective_neg (f,a,b) (x1,y1,z1))
                             (x2,y2,z2)
                          then projective_0 (f,a,b)
                          else let u =
                                   ring_sub f (ring_mul f y2 z1)
                                   (ring_mul f y1 z2)
                               and v =
                                   ring_sub f (ring_mul f x2 z1)
                                   (ring_mul f x1 z2) in
                               let w =
                                   ring_sub f
                                   (ring_sub f
                                    (ring_mul f (ring_pow f u 2)
                                    (ring_mul f z1 z2))
                                   (ring_pow f v 3))
                                   (ring_mul f (ring_of_num f 2)
                                   (ring_mul f (ring_pow f v 2)
                                   (ring_mul f x1 z2))) in
                               ring_mul f v w,
                               ring_sub f
                               (ring_mul f u
                               (ring_sub f
                                (ring_mul f (ring_pow f v 2)
                                (ring_mul f x1 z2))
                               w))
                               (ring_mul f (ring_pow f v 3)
                               (ring_mul f y1 z2)),
                               ring_mul f (ring_pow f v 3)
                               (ring_mul f z1 z2)) =
          weierstrass_add (f,a,b)
          (if z1 = ring_0 f
           then NONE
           else SOME (ring_div f x1 z1,ring_div f y1 z1))
          (if z2 = ring_0 f
           then NONE
           else SOME (ring_div f x2 z2,ring_div f y2 z2)) [24]
      proof
        assume ~(z2 = ring_0 f) [25];
        assume ~(z1 = ring_0 f) [26];
        ring_div f y1 z1 = ring_div f y2 z2 /\
        ~(ring_div f y1 z1 = ring_0 f)
        ==> ring_div f x1 z1 = ring_div f x2 z2
        ==> ring_mul f x1 z2 = ring_mul f x2 z1 /\
            ring_mul f y1 z2 = ring_mul f y2 z1
        ==> weierstrass_of_projective f
            (let t =
                 ring_add f (ring_mul f a (ring_pow f z1 2))
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             and u = ring_mul f y1 z1 in
             let v = ring_mul f u (ring_mul f x1 y1) in
             let w =
                 ring_sub f (ring_pow f t 2)
                 (ring_mul f (ring_of_num f 8) v) in
             ring_mul f (ring_of_num f 2) (ring_mul f u w),
             ring_sub f
             (ring_mul f t
             (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
             (ring_mul f (ring_of_num f 8)
             (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
             ring_mul f (ring_of_num f 8) (ring_pow f u 3)) =
            (let m =
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f (ring_div f x2 z2) 2))
                 a)
                 (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)) in
             let y3 =
                 ring_sub f
                 (ring_mul f m (ring_sub f (ring_div f x2 z2) x3))
                 (ring_div f y2 z2) in
             SOME (x3,y3)) [27]
        proof
          assume ring_div f y1 z1 = ring_div f y2 z2 /\
                 ~(ring_div f y1 z1 = ring_0 f) [28];
          assume ring_div f x1 z1 = ring_div f x2 z2 [29];
          assume ring_mul f x1 z2 = ring_mul f x2 z1 /\
                 ring_mul f y1 z2 = ring_mul f y2 z1 [30];
          ring_mul f (ring_of_num f 8)
          (ring_pow f (ring_mul f y1 z1) 3) =
          ring_0 f
          ==> NONE =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f (ring_div f x2 z2) 2))
                 a)
                (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
               2)
               (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)),
               ring_sub f
               (ring_mul f
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f (ring_div f x2 z2) 2))
                 a)
                (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
               (ring_sub f (ring_div f x2 z2)
               (ring_sub f
                (ring_pow f
                 (ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_div f x2 z2) 2))
                  a)
                 (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                2)
               (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
               (ring_div f y2 z2)) [31]
          proof
            assume ring_mul f (ring_of_num f 8)
                   (ring_pow f (ring_mul f y1 z1) 3) =
                   ring_0 f [32];
            ring_mul f y1 z2 = ring_mul f y2 z1
            ==> ring_mul f x1 z2 = ring_mul f x2 z1
            ==> ~(ring_div f y1 z1 = ring_0 f)
            ==> ring_div f y1 z1 = ring_div f y2 z2
            ==> F [33]
            proof
              assume ring_mul f y1 z2 = ring_mul f y2 z1 [34];
              assume ring_mul f x1 z2 = ring_mul f x2 z1 [35];
              assume ~(ring_div f y1 z1 = ring_0 f) [36];
              assume ring_div f y1 z1 = ring_div f y2 z2 [37];
              !z'''' z''' z'' z' z.
                  z'''' IN ring_carrier f
                  ==> z''' IN ring_carrier f
                  ==> z'' IN ring_carrier f
                  ==> z' IN ring_carrier f
                  ==> z IN ring_carrier f
                  ==> ~num_divides (ring_char f) 8 [38]
              proof
                let z'''' z''' z'' z' z be A;
                assume z'''' IN ring_carrier f [39];
                assume z''' IN ring_carrier f [40];
                assume z'' IN ring_carrier f [41];
                assume z' IN ring_carrier f [42];
                assume z IN ring_carrier f [43];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,43,42,41,40,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,29,32,37,36,35,34,38;
            F [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,32,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,32,44;
          ~(ring_mul f (ring_of_num f 8)
            (ring_pow f (ring_mul f y1 z1) 3) =
            ring_0 f)
          ==> SOME
              (ring_div f
               (ring_mul f (ring_of_num f 2)
               (ring_mul f (ring_mul f y1 z1)
               (ring_sub f
                (ring_pow f
                 (ring_add f (ring_mul f a (ring_pow f z1 2))
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                2)
               (ring_mul f (ring_of_num f 8)
               (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
               (ring_mul f (ring_of_num f 8)
               (ring_pow f (ring_mul f y1 z1) 3)),
               ring_div f
               (ring_sub f
                (ring_mul f
                 (ring_add f (ring_mul f a (ring_pow f z1 2))
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                (ring_sub f
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1)))
                (ring_sub f
                 (ring_pow f
                  (ring_add f (ring_mul f a (ring_pow f z1 2))
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                 2)
                (ring_mul f (ring_of_num f 8)
                (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
               (ring_mul f (ring_of_num f 8)
               (ring_mul f (ring_pow f y1 2)
               (ring_pow f (ring_mul f y1 z1) 2))))
               (ring_mul f (ring_of_num f 8)
               (ring_pow f (ring_mul f y1 z1) 3))) =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f (ring_div f x2 z2) 2))
                 a)
                (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
               2)
               (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)),
               ring_sub f
               (ring_mul f
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f (ring_div f x2 z2) 2))
                 a)
                (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
               (ring_sub f (ring_div f x2 z2)
               (ring_sub f
                (ring_pow f
                 (ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_div f x2 z2) 2))
                  a)
                 (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                2)
               (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
               (ring_div f y2 z2)) [45]
          proof
            assume ~(ring_mul f (ring_of_num f 8)
                     (ring_pow f (ring_mul f y1 z1) 3) =
                     ring_0 f) [46];
            ring_mul f y1 z2 = ring_mul f y2 z1
            ==> ring_mul f x1 z2 = ring_mul f x2 z1
            ==> ~(ring_div f y1 z1 = ring_0 f)
            ==> ring_div f y1 z1 = ring_div f y2 z2
            ==> ring_div f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f (ring_mul f y1 z1)
                (ring_sub f
                 (ring_pow f
                  (ring_add f (ring_mul f a (ring_pow f z1 2))
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                 2)
                (ring_mul f (ring_of_num f 8)
                (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
                (ring_mul f (ring_of_num f 8)
                (ring_pow f (ring_mul f y1 z1) 3)) =
                ring_sub f
                (ring_pow f
                 (ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_div f x2 z2) 2))
                  a)
                 (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                2)
                (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)) /\
                ring_div f
                (ring_sub f
                 (ring_mul f
                  (ring_add f (ring_mul f a (ring_pow f z1 2))
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                 (ring_sub f
                  (ring_mul f (ring_of_num f 4)
                  (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1)))
                 (ring_sub f
                  (ring_pow f
                   (ring_add f (ring_mul f a (ring_pow f z1 2))
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                  2)
                 (ring_mul f (ring_of_num f 8)
                 (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
                (ring_mul f (ring_of_num f 8)
                (ring_mul f (ring_pow f y1 2)
                (ring_pow f (ring_mul f y1 z1) 2))))
                (ring_mul f (ring_of_num f 8)
                (ring_pow f (ring_mul f y1 z1) 3)) =
                ring_sub f
                (ring_mul f
                 (ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_div f x2 z2) 2))
                  a)
                 (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                (ring_sub f (ring_div f x2 z2)
                (ring_sub f
                 (ring_pow f
                  (ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3)
                    (ring_pow f (ring_div f x2 z2) 2))
                   a)
                  (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                 2)
                (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
                (ring_div f y2 z2) [47]
            proof
              assume ring_mul f y1 z2 = ring_mul f y2 z1 [48];
              assume ring_mul f x1 z2 = ring_mul f x2 z1 [49];
              assume ~(ring_div f y1 z1 = ring_0 f) [50];
              assume ring_div f y1 z1 = ring_div f y2 z2 [51];
              !z''''''' z'''''' z''''' z'''' z''' z'' z' z.
                  z''''''' IN ring_carrier f
                  ==> z'''''' IN ring_carrier f
                  ==> z''''' IN ring_carrier f
                  ==> z'''' IN ring_carrier f
                  ==> z''' IN ring_carrier f
                  ==> z'' IN ring_carrier f
                  ==> z' IN ring_carrier f
                  ==> z IN ring_carrier f
                  ==> ~num_divides (ring_char f) 8 [52]
              proof
                let z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                assume z''''''' IN ring_carrier f [53];
                assume z'''''' IN ring_carrier f [54];
                assume z''''' IN ring_carrier f [55];
                assume z'''' IN ring_carrier f [56];
                assume z''' IN ring_carrier f [57];
                assume z'' IN ring_carrier f [58];
                assume z' IN ring_carrier f [59];
                assume z IN ring_carrier f [60];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,60,59,58,57,56,55,54,53;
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
                  ==> ~num_divides (ring_char f) 288 [61]
              proof
                let z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                assume z'''''''' IN ring_carrier f [62];
                assume z''''''' IN ring_carrier f [63];
                assume z'''''' IN ring_carrier f [64];
                assume z''''' IN ring_carrier f [65];
                assume z'''' IN ring_carrier f [66];
                assume z''' IN ring_carrier f [67];
                assume z'' IN ring_carrier f [68];
                assume z' IN ring_carrier f [69];
                assume z IN ring_carrier f [70];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,70,69,68,67,66,65,64,63,62;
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
                  ==> ~num_divides (ring_char f) 1728 [71]
              proof
                let z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                assume z'''''''' IN ring_carrier f [72];
                assume z''''''' IN ring_carrier f [73];
                assume z'''''' IN ring_carrier f [74];
                assume z''''' IN ring_carrier f [75];
                assume z'''' IN ring_carrier f [76];
                assume z''' IN ring_carrier f [77];
                assume z'' IN ring_carrier f [78];
                assume z' IN ring_carrier f [79];
                assume z IN ring_carrier f [80];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,80,79,78,77,76,75,74,73,72;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,29,46,51,50,49,48,52,61,52,71;
            ring_div f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f (ring_mul f y1 z1)
            (ring_sub f
             (ring_pow f
              (ring_add f (ring_mul f a (ring_pow f z1 2))
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
             2)
            (ring_mul f (ring_of_num f 8)
            (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
            (ring_mul f (ring_of_num f 8)
            (ring_pow f (ring_mul f y1 z1) 3)) =
            ring_sub f
            (ring_pow f
             (ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f (ring_div f x2 z2) 2))
              a)
             (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
            2)
            (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)) /\
            ring_div f
            (ring_sub f
             (ring_mul f
              (ring_add f (ring_mul f a (ring_pow f z1 2))
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
             (ring_sub f
              (ring_mul f (ring_of_num f 4)
              (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1)))
             (ring_sub f
              (ring_pow f
               (ring_add f (ring_mul f a (ring_pow f z1 2))
               (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
              2)
             (ring_mul f (ring_of_num f 8)
             (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
            (ring_mul f (ring_of_num f 8)
            (ring_mul f (ring_pow f y1 2)
            (ring_pow f (ring_mul f y1 z1) 2))))
            (ring_mul f (ring_of_num f 8)
            (ring_pow f (ring_mul f y1 z1) 3)) =
            ring_sub f
            (ring_mul f
             (ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f (ring_div f x2 z2) 2))
              a)
             (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
            (ring_sub f (ring_div f x2 z2)
            (ring_sub f
             (ring_pow f
              (ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3)
                (ring_pow f (ring_div f x2 z2) 2))
               a)
              (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
             2)
            (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
            (ring_div f y2 z2) [81]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,46,47;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,46,81;
          (if ring_mul f (ring_of_num f 8)
              (ring_pow f (ring_mul f y1 z1) 3) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f y1 z1)
                 (ring_sub f
                  (ring_pow f
                   (ring_add f (ring_mul f a (ring_pow f z1 2))
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                  2)
                 (ring_mul f (ring_of_num f 8)
                 (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
                 (ring_mul f (ring_of_num f 8)
                 (ring_pow f (ring_mul f y1 z1) 3)),
                 ring_div f
                 (ring_sub f
                  (ring_mul f
                   (ring_add f (ring_mul f a (ring_pow f z1 2))
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                  (ring_sub f
                   (ring_mul f (ring_of_num f 4)
                   (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1)))
                  (ring_sub f
                   (ring_pow f
                    (ring_add f (ring_mul f a (ring_pow f z1 2))
                    (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                   2)
                  (ring_mul f (ring_of_num f 8)
                  (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
                 (ring_mul f (ring_of_num f 8)
                 (ring_mul f (ring_pow f y1 2)
                 (ring_pow f (ring_mul f y1 z1) 2))))
                 (ring_mul f (ring_of_num f 8)
                 (ring_pow f (ring_mul f y1 z1) 3)))) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f (ring_div f x2 z2) 2))
             a)
            (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
           2)
           (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)),
           ring_sub f
           (ring_mul f
            (ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f (ring_div f x2 z2) 2))
             a)
            (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
           (ring_sub f (ring_div f x2 z2)
           (ring_sub f
            (ring_pow f
             (ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f (ring_div f x2 z2) 2))
              a)
             (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
            2)
           (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
           (ring_div f y2 z2)) [82]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,31,45;
          weierstrass_of_projective f
          (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_mul f y1 z1)
           (ring_sub f
            (ring_pow f
             (ring_add f (ring_mul f a (ring_pow f z1 2))
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
            2)
           (ring_mul f (ring_of_num f 8)
           (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))),
           ring_sub f
           (ring_mul f
            (ring_add f (ring_mul f a (ring_pow f z1 2))
            (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
           (ring_sub f
            (ring_mul f (ring_of_num f 4)
            (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1)))
           (ring_sub f
            (ring_pow f
             (ring_add f (ring_mul f a (ring_pow f z1 2))
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
            2)
           (ring_mul f (ring_of_num f 8)
           (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
           (ring_mul f (ring_of_num f 8)
           (ring_mul f (ring_pow f y1 2)
           (ring_pow f (ring_mul f y1 z1) 2))),
           ring_mul f (ring_of_num f 8)
           (ring_pow f (ring_mul f y1 z1) 3)) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f (ring_div f x2 z2) 2))
             a)
            (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
           2)
           (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)),
           ring_sub f
           (ring_mul f
            (ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f (ring_div f x2 z2) 2))
             a)
            (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
           (ring_sub f (ring_div f x2 z2)
           (ring_sub f
            (ring_pow f
             (ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f (ring_div f x2 z2) 2))
              a)
             (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
            2)
           (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
           (ring_div f y2 z2)) [83]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_projective]),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,82;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,30,29,28,83;
        ~(ring_div f y1 z1 = ring_div f y2 z2 /\
          ~(ring_div f y1 z1 = ring_0 f))
        ==> ring_div f x1 z1 = ring_div f x2 z2
        ==> ring_mul f x1 z2 = ring_mul f x2 z1 /\
            ring_mul f y1 z2 = ring_mul f y2 z1
        ==> weierstrass_of_projective f
            (let t =
                 ring_add f (ring_mul f a (ring_pow f z1 2))
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             and u = ring_mul f y1 z1 in
             let v = ring_mul f u (ring_mul f x1 y1) in
             let w =
                 ring_sub f (ring_pow f t 2)
                 (ring_mul f (ring_of_num f 8) v) in
             ring_mul f (ring_of_num f 2) (ring_mul f u w),
             ring_sub f
             (ring_mul f t
             (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
             (ring_mul f (ring_of_num f 8)
             (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
             ring_mul f (ring_of_num f 8) (ring_pow f u 3)) =
            NONE [84]
        proof
          assume ~(ring_div f y1 z1 = ring_div f y2 z2 /\
                   ~(ring_div f y1 z1 = ring_0 f)) [85];
          assume ring_div f x1 z1 = ring_div f x2 z2 [86];
          assume ring_mul f x1 z2 = ring_mul f x2 z1 /\
                 ring_mul f y1 z2 = ring_mul f y2 z1 [87];
          ~(ring_mul f (ring_of_num f 8)
            (ring_pow f (ring_mul f y1 z1) 3) =
            ring_0 f)
          ==> SOME
              (ring_div f
               (ring_mul f (ring_of_num f 2)
               (ring_mul f (ring_mul f y1 z1)
               (ring_sub f
                (ring_pow f
                 (ring_add f (ring_mul f a (ring_pow f z1 2))
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                2)
               (ring_mul f (ring_of_num f 8)
               (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
               (ring_mul f (ring_of_num f 8)
               (ring_pow f (ring_mul f y1 z1) 3)),
               ring_div f
               (ring_sub f
                (ring_mul f
                 (ring_add f (ring_mul f a (ring_pow f z1 2))
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                (ring_sub f
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1)))
                (ring_sub f
                 (ring_pow f
                  (ring_add f (ring_mul f a (ring_pow f z1 2))
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                 2)
                (ring_mul f (ring_of_num f 8)
                (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
               (ring_mul f (ring_of_num f 8)
               (ring_mul f (ring_pow f y1 2)
               (ring_pow f (ring_mul f y1 z1) 2))))
               (ring_mul f (ring_of_num f 8)
               (ring_pow f (ring_mul f y1 z1) 3))) =
              NONE [88]
          proof
            assume ~(ring_mul f (ring_of_num f 8)
                     (ring_pow f (ring_mul f y1 z1) 3) =
                     ring_0 f) [89];
            ~(ring_mul f (ring_of_num f 8)
              (ring_pow f (ring_mul f y1 z1) 3) =
              ring_0 f)
            ==> ~(ring_div f y1 z1 = ring_div f y2 z2) \/
                ring_div f y1 z1 = ring_0 f
            ==> F [90]
            proof
              assume ~(ring_mul f (ring_of_num f 8)
                       (ring_pow f (ring_mul f y1 z1) 3) =
                       ring_0 f) [91];
              assume ~(ring_div f y1 z1 = ring_div f y2 z2) \/
                     ring_div f y1 z1 = ring_0 f [92];
              ring_mul f y1 z2 = ring_mul f y2 z1
              ==> ring_mul f x1 z2 = ring_mul f x2 z1
              ==> ~(ring_div f y1 z1 = ring_div f y2 z2)
              ==> F [93]
              proof
                assume ring_mul f y1 z2 = ring_mul f y2 z1 [94];
                assume ring_mul f x1 z2 = ring_mul f x2 z1 [95];
                assume ~(ring_div f y1 z1 = ring_div f y2 z2) [96];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,86,91,96,95,94;
              ring_mul f y1 z2 = ring_mul f y2 z1
              ==> ring_mul f x1 z2 = ring_mul f x2 z1
              ==> ring_div f y1 z1 = ring_0 f
              ==> F [97]
              proof
                assume ring_mul f y1 z2 = ring_mul f y2 z1 [98];
                assume ring_mul f x1 z2 = ring_mul f x2 z1 [99];
                assume ring_div f y1 z1 = ring_0 f [100];
                !z'''' z''' z'' z' z.
                    z'''' IN ring_carrier f
                    ==> z''' IN ring_carrier f
                    ==> z'' IN ring_carrier f
                    ==> z' IN ring_carrier f
                    ==> z IN ring_carrier f
                    ==> ~num_divides (ring_char f) 8 [101]
                proof
                  let z'''' z''' z'' z' z be A;
                  assume z'''' IN ring_carrier f [102];
                  assume z''' IN ring_carrier f [103];
                  assume z'' IN ring_carrier f [104];
                  assume z' IN ring_carrier f [105];
                  assume z IN ring_carrier f [106];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,106,105,104,103,102;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,86,91,100,99,98,101;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,87,86,92,91,93,97;
            F [107]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,87,86,85,89,90;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,87,86,85,89,107;
          (if ring_mul f (ring_of_num f 8)
              (ring_pow f (ring_mul f y1 z1) 3) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f y1 z1)
                 (ring_sub f
                  (ring_pow f
                   (ring_add f (ring_mul f a (ring_pow f z1 2))
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                  2)
                 (ring_mul f (ring_of_num f 8)
                 (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
                 (ring_mul f (ring_of_num f 8)
                 (ring_pow f (ring_mul f y1 z1) 3)),
                 ring_div f
                 (ring_sub f
                  (ring_mul f
                   (ring_add f (ring_mul f a (ring_pow f z1 2))
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                  (ring_sub f
                   (ring_mul f (ring_of_num f 4)
                   (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1)))
                  (ring_sub f
                   (ring_pow f
                    (ring_add f (ring_mul f a (ring_pow f z1 2))
                    (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                   2)
                  (ring_mul f (ring_of_num f 8)
                  (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
                 (ring_mul f (ring_of_num f 8)
                 (ring_mul f (ring_pow f y1 2)
                 (ring_pow f (ring_mul f y1 z1) 2))))
                 (ring_mul f (ring_of_num f 8)
                 (ring_pow f (ring_mul f y1 z1) 3)))) =
          NONE [108]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,87,86,85,88;
          weierstrass_of_projective f
          (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_mul f y1 z1)
           (ring_sub f
            (ring_pow f
             (ring_add f (ring_mul f a (ring_pow f z1 2))
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
            2)
           (ring_mul f (ring_of_num f 8)
           (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))),
           ring_sub f
           (ring_mul f
            (ring_add f (ring_mul f a (ring_pow f z1 2))
            (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
           (ring_sub f
            (ring_mul f (ring_of_num f 4)
            (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1)))
           (ring_sub f
            (ring_pow f
             (ring_add f (ring_mul f a (ring_pow f z1 2))
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
            2)
           (ring_mul f (ring_of_num f 8)
           (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
           (ring_mul f (ring_of_num f 8)
           (ring_mul f (ring_pow f y1 2)
           (ring_pow f (ring_mul f y1 z1) 2))),
           ring_mul f (ring_of_num f 8)
           (ring_pow f (ring_mul f y1 z1) 3)) =
          NONE [109]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_projective]),14,13,12,11,10,9,8,7,6,5,4,26,25,87,86,85,108;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,87,86,85,109;
        ~(ring_div f x1 z1 = ring_div f x2 z2)
        ==> ring_mul f x1 z2 = ring_mul f x2 z1 /\
            ring_mul f y1 z2 = ring_mul f y2 z1
        ==> weierstrass_of_projective f
            (let t =
                 ring_add f (ring_mul f a (ring_pow f z1 2))
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             and u = ring_mul f y1 z1 in
             let v = ring_mul f u (ring_mul f x1 y1) in
             let w =
                 ring_sub f (ring_pow f t 2)
                 (ring_mul f (ring_of_num f 8) v) in
             ring_mul f (ring_of_num f 2) (ring_mul f u w),
             ring_sub f
             (ring_mul f t
             (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
             (ring_mul f (ring_of_num f 8)
             (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
             ring_mul f (ring_of_num f 8) (ring_pow f u 3)) =
            (let m =
                 ring_div f
                 (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                 (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)) in
             let y3 =
                 ring_sub f
                 (ring_mul f m (ring_sub f (ring_div f x1 z1) x3))
                 (ring_div f y1 z1) in
             SOME (x3,y3)) [110]
        proof
          assume ~(ring_div f x1 z1 = ring_div f x2 z2) [111];
          assume ring_mul f x1 z2 = ring_mul f x2 z1 /\
                 ring_mul f y1 z2 = ring_mul f y2 z1 [112];
          ring_mul f (ring_of_num f 8)
          (ring_pow f (ring_mul f y1 z1) 3) =
          ring_0 f
          ==> NONE =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_div f
                 (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
               2)
               (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)),
               ring_sub f
               (ring_mul f
                (ring_div f
                 (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
               (ring_sub f (ring_div f x1 z1)
               (ring_sub f
                (ring_pow f
                 (ring_div f
                  (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                 (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                2)
               (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
               (ring_div f y1 z1)) [113]
          proof
            assume ring_mul f (ring_of_num f 8)
                   (ring_pow f (ring_mul f y1 z1) 3) =
                   ring_0 f [114];
            ring_mul f y1 z2 = ring_mul f y2 z1
            ==> ring_mul f x1 z2 = ring_mul f x2 z1
            ==> F [115]
            proof
              assume ring_mul f y1 z2 = ring_mul f y2 z1 [116];
              assume ring_mul f x1 z2 = ring_mul f x2 z1 [117];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,111,114,117,116;
            F [118]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,112,111,114,115;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,112,111,114,118;
          ~(ring_mul f (ring_of_num f 8)
            (ring_pow f (ring_mul f y1 z1) 3) =
            ring_0 f)
          ==> SOME
              (ring_div f
               (ring_mul f (ring_of_num f 2)
               (ring_mul f (ring_mul f y1 z1)
               (ring_sub f
                (ring_pow f
                 (ring_add f (ring_mul f a (ring_pow f z1 2))
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                2)
               (ring_mul f (ring_of_num f 8)
               (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
               (ring_mul f (ring_of_num f 8)
               (ring_pow f (ring_mul f y1 z1) 3)),
               ring_div f
               (ring_sub f
                (ring_mul f
                 (ring_add f (ring_mul f a (ring_pow f z1 2))
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                (ring_sub f
                 (ring_mul f (ring_of_num f 4)
                 (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1)))
                (ring_sub f
                 (ring_pow f
                  (ring_add f (ring_mul f a (ring_pow f z1 2))
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                 2)
                (ring_mul f (ring_of_num f 8)
                (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
               (ring_mul f (ring_of_num f 8)
               (ring_mul f (ring_pow f y1 2)
               (ring_pow f (ring_mul f y1 z1) 2))))
               (ring_mul f (ring_of_num f 8)
               (ring_pow f (ring_mul f y1 z1) 3))) =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_div f
                 (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
               2)
               (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)),
               ring_sub f
               (ring_mul f
                (ring_div f
                 (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
               (ring_sub f (ring_div f x1 z1)
               (ring_sub f
                (ring_pow f
                 (ring_div f
                  (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                 (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                2)
               (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
               (ring_div f y1 z1)) [119]
          proof
            assume ~(ring_mul f (ring_of_num f 8)
                     (ring_pow f (ring_mul f y1 z1) 3) =
                     ring_0 f) [120];
            ring_mul f y1 z2 = ring_mul f y2 z1
            ==> ring_mul f x1 z2 = ring_mul f x2 z1
            ==> ring_div f
                (ring_mul f (ring_of_num f 2)
                (ring_mul f (ring_mul f y1 z1)
                (ring_sub f
                 (ring_pow f
                  (ring_add f (ring_mul f a (ring_pow f z1 2))
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                 2)
                (ring_mul f (ring_of_num f 8)
                (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
                (ring_mul f (ring_of_num f 8)
                (ring_pow f (ring_mul f y1 z1) 3)) =
                ring_sub f
                (ring_pow f
                 (ring_div f
                  (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                 (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                2)
                (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)) /\
                ring_div f
                (ring_sub f
                 (ring_mul f
                  (ring_add f (ring_mul f a (ring_pow f z1 2))
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                 (ring_sub f
                  (ring_mul f (ring_of_num f 4)
                  (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1)))
                 (ring_sub f
                  (ring_pow f
                   (ring_add f (ring_mul f a (ring_pow f z1 2))
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                  2)
                 (ring_mul f (ring_of_num f 8)
                 (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
                (ring_mul f (ring_of_num f 8)
                (ring_mul f (ring_pow f y1 2)
                (ring_pow f (ring_mul f y1 z1) 2))))
                (ring_mul f (ring_of_num f 8)
                (ring_pow f (ring_mul f y1 z1) 3)) =
                ring_sub f
                (ring_mul f
                 (ring_div f
                  (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                 (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                (ring_sub f (ring_div f x1 z1)
                (ring_sub f
                 (ring_pow f
                  (ring_div f
                   (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                  (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                 2)
                (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
                (ring_div f y1 z1) [121]
            proof
              assume ring_mul f y1 z2 = ring_mul f y2 z1 [122];
              assume ring_mul f x1 z2 = ring_mul f x2 z1 [123];
              !z''''''' z'''''' z''''' z'''' z''' z'' z' z.
                  z''''''' IN ring_carrier f
                  ==> z'''''' IN ring_carrier f
                  ==> z''''' IN ring_carrier f
                  ==> z'''' IN ring_carrier f
                  ==> z''' IN ring_carrier f
                  ==> z'' IN ring_carrier f
                  ==> z' IN ring_carrier f
                  ==> z IN ring_carrier f
                  ==> ~num_divides (ring_char f) 8 [124]
              proof
                let z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                assume z''''''' IN ring_carrier f [125];
                assume z'''''' IN ring_carrier f [126];
                assume z''''' IN ring_carrier f [127];
                assume z'''' IN ring_carrier f [128];
                assume z''' IN ring_carrier f [129];
                assume z'' IN ring_carrier f [130];
                assume z' IN ring_carrier f [131];
                assume z IN ring_carrier f [132];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,132,131,130,129,128,127,126,125;
              !z'''''' z''''' z'''' z''' z'' z' z.
                  z'''''' IN ring_carrier f
                  ==> z''''' IN ring_carrier f
                  ==> z'''' IN ring_carrier f
                  ==> z''' IN ring_carrier f
                  ==> z'' IN ring_carrier f
                  ==> z' IN ring_carrier f
                  ==> z IN ring_carrier f
                  ==> ~num_divides (ring_char f) 8 [133]
              proof
                let z'''''' z''''' z'''' z''' z'' z' z be A;
                assume z'''''' IN ring_carrier f [134];
                assume z''''' IN ring_carrier f [135];
                assume z'''' IN ring_carrier f [136];
                assume z''' IN ring_carrier f [137];
                assume z'' IN ring_carrier f [138];
                assume z' IN ring_carrier f [139];
                assume z IN ring_carrier f [140];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,9,8,7,6,5,4,140,139,138,137,136,135,134;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 6 (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,111,120,123,122,124,133,124,124,133,124;
            ring_div f
            (ring_mul f (ring_of_num f 2)
            (ring_mul f (ring_mul f y1 z1)
            (ring_sub f
             (ring_pow f
              (ring_add f (ring_mul f a (ring_pow f z1 2))
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
             2)
            (ring_mul f (ring_of_num f 8)
            (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
            (ring_mul f (ring_of_num f 8)
            (ring_pow f (ring_mul f y1 z1) 3)) =
            ring_sub f
            (ring_pow f
             (ring_div f
              (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
             (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
            2)
            (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)) /\
            ring_div f
            (ring_sub f
             (ring_mul f
              (ring_add f (ring_mul f a (ring_pow f z1 2))
              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
             (ring_sub f
              (ring_mul f (ring_of_num f 4)
              (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1)))
             (ring_sub f
              (ring_pow f
               (ring_add f (ring_mul f a (ring_pow f z1 2))
               (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
              2)
             (ring_mul f (ring_of_num f 8)
             (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
            (ring_mul f (ring_of_num f 8)
            (ring_mul f (ring_pow f y1 2)
            (ring_pow f (ring_mul f y1 z1) 2))))
            (ring_mul f (ring_of_num f 8)
            (ring_pow f (ring_mul f y1 z1) 3)) =
            ring_sub f
            (ring_mul f
             (ring_div f
              (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
             (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
            (ring_sub f (ring_div f x1 z1)
            (ring_sub f
             (ring_pow f
              (ring_div f
               (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
              (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
             2)
            (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
            (ring_div f y1 z1) [141]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,112,111,120,121;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,112,111,120,141;
          (if ring_mul f (ring_of_num f 8)
              (ring_pow f (ring_mul f y1 z1) 3) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_mul f y1 z1)
                 (ring_sub f
                  (ring_pow f
                   (ring_add f (ring_mul f a (ring_pow f z1 2))
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                  2)
                 (ring_mul f (ring_of_num f 8)
                 (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
                 (ring_mul f (ring_of_num f 8)
                 (ring_pow f (ring_mul f y1 z1) 3)),
                 ring_div f
                 (ring_sub f
                  (ring_mul f
                   (ring_add f (ring_mul f a (ring_pow f z1 2))
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                  (ring_sub f
                   (ring_mul f (ring_of_num f 4)
                   (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1)))
                  (ring_sub f
                   (ring_pow f
                    (ring_add f (ring_mul f a (ring_pow f z1 2))
                    (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
                   2)
                  (ring_mul f (ring_of_num f 8)
                  (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
                 (ring_mul f (ring_of_num f 8)
                 (ring_mul f (ring_pow f y1 2)
                 (ring_pow f (ring_mul f y1 z1) 2))))
                 (ring_mul f (ring_of_num f 8)
                 (ring_pow f (ring_mul f y1 z1) 3)))) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_div f
             (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
            (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
           2)
           (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)),
           ring_sub f
           (ring_mul f
            (ring_div f
             (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
            (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
           (ring_sub f (ring_div f x1 z1)
           (ring_sub f
            (ring_pow f
             (ring_div f
              (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
             (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
            2)
           (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
           (ring_div f y1 z1)) [142]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,112,111,113,119;
          weierstrass_of_projective f
          (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_mul f y1 z1)
           (ring_sub f
            (ring_pow f
             (ring_add f (ring_mul f a (ring_pow f z1 2))
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
            2)
           (ring_mul f (ring_of_num f 8)
           (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))),
           ring_sub f
           (ring_mul f
            (ring_add f (ring_mul f a (ring_pow f z1 2))
            (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
           (ring_sub f
            (ring_mul f (ring_of_num f 4)
            (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1)))
           (ring_sub f
            (ring_pow f
             (ring_add f (ring_mul f a (ring_pow f z1 2))
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)))
            2)
           (ring_mul f (ring_of_num f 8)
           (ring_mul f (ring_mul f y1 z1) (ring_mul f x1 y1))))))
           (ring_mul f (ring_of_num f 8)
           (ring_mul f (ring_pow f y1 2)
           (ring_pow f (ring_mul f y1 z1) 2))),
           ring_mul f (ring_of_num f 8)
           (ring_pow f (ring_mul f y1 z1) 3)) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_div f
             (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
            (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
           2)
           (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)),
           ring_sub f
           (ring_mul f
            (ring_div f
             (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
            (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
           (ring_sub f (ring_div f x1 z1)
           (ring_sub f
            (ring_pow f
             (ring_div f
              (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
             (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
            2)
           (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
           (ring_div f y1 z1)) [143]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_projective]),14,13,12,11,10,9,8,7,6,5,4,26,25,112,111,142;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,112,111,143;
        ring_div f y1 z1 = ring_div f y2 z2 /\
        ~(ring_div f y1 z1 = ring_0 f)
        ==> ring_div f x1 z1 = ring_div f x2 z2
        ==> ring_mul f x1 z2 = ring_mul f x2 z1 /\
            ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1
        ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f y1 z2 = ring_mul f y2 z1)
        ==> weierstrass_of_projective f (ring_0 f,ring_1 f,ring_0 f) =
            (let m =
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f (ring_div f x2 z2) 2))
                 a)
                 (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)) in
             let y3 =
                 ring_sub f
                 (ring_mul f m (ring_sub f (ring_div f x2 z2) x3))
                 (ring_div f y2 z2) in
             SOME (x3,y3)) [144]
        proof
          assume ring_div f y1 z1 = ring_div f y2 z2 /\
                 ~(ring_div f y1 z1 = ring_0 f) [145];
          assume ring_div f x1 z1 = ring_div f x2 z2 [146];
          assume ring_mul f x1 z2 = ring_mul f x2 z1 /\
                 ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1 [147];
          assume ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
                   ring_mul f y1 z2 = ring_mul f y2 z1) [148];
          ring_div f y1 z1 = ring_div f y2 z2 /\
          ~(ring_div f y1 z1 = ring_0 f)
          ==> ring_div f x1 z1 = ring_div f x2 z2
          ==> ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1
          ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
              ~(ring_mul f y1 z2 = ring_mul f y2 z1)
          ==> F [149]
          proof
            assume ring_div f y1 z1 = ring_div f y2 z2 /\
                   ~(ring_div f y1 z1 = ring_0 f) [150];
            assume ring_div f x1 z1 = ring_div f x2 z2 [151];
            assume ring_mul f x1 z2 = ring_mul f x2 z1 /\
                   ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1 [152];
            assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                   ~(ring_mul f y1 z2 = ring_mul f y2 z1) [153];
            ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1
            ==> ring_mul f x1 z2 = ring_mul f x2 z1
            ==> ~(ring_div f y1 z1 = ring_0 f)
            ==> ring_div f y1 z1 = ring_div f y2 z2
            ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
            ==> F [154]
            proof
              assume ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1 [155];
              assume ring_mul f x1 z2 = ring_mul f x2 z1 [156];
              assume ~(ring_div f y1 z1 = ring_0 f) [157];
              assume ring_div f y1 z1 = ring_div f y2 z2 [158];
              assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [159];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,151,159,158,157,156,155;
            ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1
            ==> ring_mul f x1 z2 = ring_mul f x2 z1
            ==> ~(ring_div f y1 z1 = ring_0 f)
            ==> ring_div f y1 z1 = ring_div f y2 z2
            ==> ~(ring_mul f y1 z2 = ring_mul f y2 z1)
            ==> F [160]
            proof
              assume ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1 [161];
              assume ring_mul f x1 z2 = ring_mul f x2 z1 [162];
              assume ~(ring_div f y1 z1 = ring_0 f) [163];
              assume ring_div f y1 z1 = ring_div f y2 z2 [164];
              assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [165];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,151,165,164,163,162,161;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,153,152,151,150,154,160;
          F [166]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,148,147,146,145,149;
          NONE =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f (ring_div f x2 z2) 2))
             a)
            (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
           2)
           (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)),
           ring_sub f
           (ring_mul f
            (ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f (ring_div f x2 z2) 2))
             a)
            (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
           (ring_sub f (ring_div f x2 z2)
           (ring_sub f
            (ring_pow f
             (ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f (ring_div f x2 z2) 2))
              a)
             (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
            2)
           (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
           (ring_div f y2 z2)) [167]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,148,147,146,145,166;
          weierstrass_of_projective f (ring_0 f,ring_1 f,ring_0 f) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f (ring_div f x2 z2) 2))
             a)
            (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
           2)
           (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)),
           ring_sub f
           (ring_mul f
            (ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f (ring_div f x2 z2) 2))
             a)
            (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
           (ring_sub f (ring_div f x2 z2)
           (ring_sub f
            (ring_pow f
             (ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f (ring_div f x2 z2) 2))
              a)
             (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
            2)
           (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
           (ring_div f y2 z2)) [168]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_projective]),14,13,12,11,10,9,8,7,6,5,4,26,25,148,147,146,145,167;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,148,147,146,145,168;
        ~(ring_div f y1 z1 = ring_div f y2 z2 /\
          ~(ring_div f y1 z1 = ring_0 f))
        ==> ring_div f x1 z1 = ring_div f x2 z2
        ==> ring_mul f x1 z2 = ring_mul f x2 z1 /\
            ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1
        ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f y1 z2 = ring_mul f y2 z1)
        ==> weierstrass_of_projective f (ring_0 f,ring_1 f,ring_0 f) =
            NONE [169]
        proof
          assume ~(ring_div f y1 z1 = ring_div f y2 z2 /\
                   ~(ring_div f y1 z1 = ring_0 f)) [170];
          assume ring_div f x1 z1 = ring_div f x2 z2 [171];
          assume ring_mul f x1 z2 = ring_mul f x2 z1 /\
                 ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1 [172];
          assume ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
                   ring_mul f y1 z2 = ring_mul f y2 z1) [173];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [weierstrass_of_projective]),14,13,12,11,10,9,8,7,6,5,4,26,25,173,172,171,170;
        ~(ring_div f x1 z1 = ring_div f x2 z2)
        ==> ring_mul f x1 z2 = ring_mul f x2 z1 /\
            ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1
        ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f y1 z2 = ring_mul f y2 z1)
        ==> weierstrass_of_projective f (ring_0 f,ring_1 f,ring_0 f) =
            (let m =
                 ring_div f
                 (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                 (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)) in
             let y3 =
                 ring_sub f
                 (ring_mul f m (ring_sub f (ring_div f x1 z1) x3))
                 (ring_div f y1 z1) in
             SOME (x3,y3)) [174]
        proof
          assume ~(ring_div f x1 z1 = ring_div f x2 z2) [175];
          assume ring_mul f x1 z2 = ring_mul f x2 z1 /\
                 ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1 [176];
          assume ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
                   ring_mul f y1 z2 = ring_mul f y2 z1) [177];
          ~(ring_div f x1 z1 = ring_div f x2 z2)
          ==> ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1
          ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
              ~(ring_mul f y1 z2 = ring_mul f y2 z1)
          ==> F [178]
          proof
            assume ~(ring_div f x1 z1 = ring_div f x2 z2) [179];
            assume ring_mul f x1 z2 = ring_mul f x2 z1 /\
                   ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1 [180];
            assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                   ~(ring_mul f y1 z2 = ring_mul f y2 z1) [181];
            ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1
            ==> ring_mul f x1 z2 = ring_mul f x2 z1
            ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
            ==> F [182]
            proof
              assume ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1 [183];
              assume ring_mul f x1 z2 = ring_mul f x2 z1 [184];
              assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [185];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,179,185,184,183;
            ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1
            ==> ring_mul f x1 z2 = ring_mul f x2 z1
            ==> ~(ring_mul f y1 z2 = ring_mul f y2 z1)
            ==> F [186]
            proof
              assume ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1 [187];
              assume ring_mul f x1 z2 = ring_mul f x2 z1 [188];
              assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [189];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,179,189,188,187;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,181,180,179,182,186;
          F [190]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,177,176,175,178;
          NONE =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_div f
             (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
            (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
           2)
           (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)),
           ring_sub f
           (ring_mul f
            (ring_div f
             (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
            (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
           (ring_sub f (ring_div f x1 z1)
           (ring_sub f
            (ring_pow f
             (ring_div f
              (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
             (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
            2)
           (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
           (ring_div f y1 z1)) [191]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,177,176,175,190;
          weierstrass_of_projective f (ring_0 f,ring_1 f,ring_0 f) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_div f
             (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
            (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
           2)
           (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)),
           ring_sub f
           (ring_mul f
            (ring_div f
             (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
            (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
           (ring_sub f (ring_div f x1 z1)
           (ring_sub f
            (ring_pow f
             (ring_div f
              (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
             (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
            2)
           (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
           (ring_div f y1 z1)) [192]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_projective]),14,13,12,11,10,9,8,7,6,5,4,26,25,177,176,175,191;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,177,176,175,192;
        ring_div f y1 z1 = ring_div f y2 z2 /\
        ~(ring_div f y1 z1 = ring_0 f)
        ==> ring_div f x1 z1 = ring_div f x2 z2
        ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
        ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f y1 z2 = ring_mul f y2 z1)
        ==> weierstrass_of_projective f
            (let u = ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2)
             and v = ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2) in
             let w =
                 ring_sub f
                 (ring_sub f
                  (ring_mul f (ring_pow f u 2) (ring_mul f z1 z2))
                 (ring_pow f v 3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_pow f v 2) (ring_mul f x1 z2))) in
             ring_mul f v w,
             ring_sub f
             (ring_mul f u
             (ring_sub f
              (ring_mul f (ring_pow f v 2) (ring_mul f x1 z2))
             w))
             (ring_mul f (ring_pow f v 3) (ring_mul f y1 z2)),
             ring_mul f (ring_pow f v 3) (ring_mul f z1 z2)) =
            (let m =
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f (ring_div f x2 z2) 2))
                 a)
                 (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)) in
             let y3 =
                 ring_sub f
                 (ring_mul f m (ring_sub f (ring_div f x2 z2) x3))
                 (ring_div f y2 z2) in
             SOME (x3,y3)) [193]
        proof
          assume ring_div f y1 z1 = ring_div f y2 z2 /\
                 ~(ring_div f y1 z1 = ring_0 f) [194];
          assume ring_div f x1 z1 = ring_div f x2 z2 [195];
          assume ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
                   ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1) [196];
          assume ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
                   ring_mul f y1 z2 = ring_mul f y2 z1) [197];
          ring_mul f
          (ring_pow f
           (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
          3)
          (ring_mul f z1 z2) =
          ring_0 f
          ==> NONE =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f (ring_div f x2 z2) 2))
                 a)
                (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
               2)
               (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)),
               ring_sub f
               (ring_mul f
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f (ring_div f x2 z2) 2))
                 a)
                (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
               (ring_sub f (ring_div f x2 z2)
               (ring_sub f
                (ring_pow f
                 (ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_div f x2 z2) 2))
                  a)
                 (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                2)
               (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
               (ring_div f y2 z2)) [198]
          proof
            assume ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                   (ring_mul f z1 z2) =
                   ring_0 f [199];
            ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3)
            (ring_mul f z1 z2) =
            ring_0 f
            ==> ring_div f y1 z1 = ring_div f y2 z2 /\
                ~(ring_div f y1 z1 = ring_0 f)
            ==> ring_div f x1 z1 = ring_div f x2 z2
            ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
            ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                ~(ring_mul f y1 z2 = ring_mul f y2 z1)
            ==> F [200]
            proof
              assume ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 z1)
                      (ring_mul f x1 z2))
                     3)
                     (ring_mul f z1 z2) =
                     ring_0 f [201];
              assume ring_div f y1 z1 = ring_div f y2 z2 /\
                     ~(ring_div f y1 z1 = ring_0 f) [202];
              assume ring_div f x1 z1 = ring_div f x2 z2 [203];
              assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                     ~(ring_mul f (ring_neg f y1) z2 =
                       ring_mul f y2 z1) [204];
              assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                     ~(ring_mul f y1 z2 = ring_mul f y2 z1) [205];
              ~(ring_div f y1 z1 = ring_0 f)
              ==> ring_div f y1 z1 = ring_div f y2 z2
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> F [206]
              proof
                assume ~(ring_div f y1 z1 = ring_0 f) [207];
                assume ring_div f y1 z1 = ring_div f y2 z2 [208];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [209];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [210];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,203,201,210,210,208,207;
              ~(ring_div f y1 z1 = ring_0 f)
              ==> ring_div f y1 z1 = ring_div f y2 z2
              ==> ~(ring_mul f y1 z2 = ring_mul f y2 z1)
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> F [211]
              proof
                assume ~(ring_div f y1 z1 = ring_0 f) [212];
                assume ring_div f y1 z1 = ring_div f y2 z2 [213];
                assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [214];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [215];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,203,201,215,214,213,212;
              ~(ring_div f y1 z1 = ring_0 f)
              ==> ring_div f y1 z1 = ring_div f y2 z2
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
              ==> F [216]
              proof
                assume ~(ring_div f y1 z1 = ring_0 f) [217];
                assume ring_div f y1 z1 = ring_div f y2 z2 [218];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [219];
                assume ~(ring_mul f (ring_neg f y1) z2 =
                         ring_mul f y2 z1) [220];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,203,201,220,219,218,217;
              ~(ring_div f y1 z1 = ring_0 f)
              ==> ring_div f y1 z1 = ring_div f y2 z2
              ==> ~(ring_mul f y1 z2 = ring_mul f y2 z1)
              ==> ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
              ==> F [221]
              proof
                assume ~(ring_div f y1 z1 = ring_0 f) [222];
                assume ring_div f y1 z1 = ring_div f y2 z2 [223];
                assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [224];
                assume ~(ring_mul f (ring_neg f y1) z2 =
                         ring_mul f y2 z1) [225];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,203,201,225,224,223,222;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,205,204,203,202,201,206,211,216,221;
            F [226]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,197,196,195,194,199,200;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,197,196,195,194,199,226;
          ~(ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3)
            (ring_mul f z1 z2) =
            ring_0 f)
          ==> SOME
              (ring_div f
               (ring_mul f
                (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
               (ring_sub f
                (ring_sub f
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                  2)
                 (ring_mul f z1 z2))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                3))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                2)
               (ring_mul f x1 z2)))))
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                3)
               (ring_mul f z1 z2)),
               ring_div f
               (ring_sub f
                (ring_mul f
                 (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                (ring_sub f
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  2)
                 (ring_mul f x1 z2))
                (ring_sub f
                 (ring_sub f
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                   2)
                  (ring_mul f z1 z2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 2)
                (ring_mul f x1 z2))))))
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                3)
               (ring_mul f y1 z2)))
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                3)
               (ring_mul f z1 z2))) =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f (ring_div f x2 z2) 2))
                 a)
                (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
               2)
               (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)),
               ring_sub f
               (ring_mul f
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3)
                  (ring_pow f (ring_div f x2 z2) 2))
                 a)
                (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
               (ring_sub f (ring_div f x2 z2)
               (ring_sub f
                (ring_pow f
                 (ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_div f x2 z2) 2))
                  a)
                 (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                2)
               (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
               (ring_div f y2 z2)) [227]
          proof
            assume ~(ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 z1)
                      (ring_mul f x1 z2))
                     3)
                     (ring_mul f z1 z2) =
                     ring_0 f) [228];
            ~(ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              3)
              (ring_mul f z1 z2) =
              ring_0 f)
            ==> ring_div f y1 z1 = ring_div f y2 z2 /\
                ~(ring_div f y1 z1 = ring_0 f)
            ==> ring_div f x1 z1 = ring_div f x2 z2
            ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
            ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                ~(ring_mul f y1 z2 = ring_mul f y2 z1)
            ==> ring_div f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                (ring_sub f
                 (ring_sub f
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                   2)
                  (ring_mul f z1 z2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 2)
                (ring_mul f x1 z2)))))
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 3)
                (ring_mul f z1 z2)) =
                ring_sub f
                (ring_pow f
                 (ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_div f x2 z2) 2))
                  a)
                 (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                2)
                (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)) /\
                ring_div f
                (ring_sub f
                 (ring_mul f
                  (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                 (ring_sub f
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   2)
                  (ring_mul f x1 z2))
                 (ring_sub f
                  (ring_sub f
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                    2)
                   (ring_mul f z1 z2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  2)
                 (ring_mul f x1 z2))))))
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 3)
                (ring_mul f y1 z2)))
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 3)
                (ring_mul f z1 z2)) =
                ring_sub f
                (ring_mul f
                 (ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_div f x2 z2) 2))
                  a)
                 (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                (ring_sub f (ring_div f x2 z2)
                (ring_sub f
                 (ring_pow f
                  (ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3)
                    (ring_pow f (ring_div f x2 z2) 2))
                   a)
                  (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                 2)
                (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
                (ring_div f y2 z2) [229]
            proof
              assume ~(ring_mul f
                       (ring_pow f
                        (ring_sub f (ring_mul f x2 z1)
                        (ring_mul f x1 z2))
                       3)
                       (ring_mul f z1 z2) =
                       ring_0 f) [230];
              assume ring_div f y1 z1 = ring_div f y2 z2 /\
                     ~(ring_div f y1 z1 = ring_0 f) [231];
              assume ring_div f x1 z1 = ring_div f x2 z2 [232];
              assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                     ~(ring_mul f (ring_neg f y1) z2 =
                       ring_mul f y2 z1) [233];
              assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                     ~(ring_mul f y1 z2 = ring_mul f y2 z1) [234];
              ~(ring_div f y1 z1 = ring_0 f)
              ==> ring_div f y1 z1 = ring_div f y2 z2
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ring_div f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  (ring_sub f
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f y2 z1)
                      (ring_mul f y1 z2))
                     2)
                    (ring_mul f z1 z2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   2)
                  (ring_mul f x1 z2)))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_pow f
                   (ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_div f x2 z2) 2))
                    a)
                   (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                  2)
                  (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)) /\
                  ring_div f
                  (ring_sub f
                   (ring_mul f
                    (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 z1)
                      (ring_mul f x1 z2))
                     2)
                    (ring_mul f x1 z2))
                   (ring_sub f
                    (ring_sub f
                     (ring_mul f
                      (ring_pow f
                       (ring_sub f (ring_mul f y2 z1)
                       (ring_mul f y1 z2))
                      2)
                     (ring_mul f z1 z2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    2)
                   (ring_mul f x1 z2))))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f y1 z2)))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_mul f
                   (ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_div f x2 z2) 2))
                    a)
                   (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                  (ring_sub f (ring_div f x2 z2)
                  (ring_sub f
                   (ring_pow f
                    (ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f (ring_div f x2 z2) 2))
                     a)
                    (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                   2)
                  (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
                  (ring_div f y2 z2) [235]
              proof
                assume ~(ring_div f y1 z1 = ring_0 f) [236];
                assume ring_div f y1 z1 = ring_div f y2 z2 [237];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [238];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [239];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,232,230,239,239,237,236;
              ~(ring_div f y1 z1 = ring_0 f)
              ==> ring_div f y1 z1 = ring_div f y2 z2
              ==> ~(ring_mul f y1 z2 = ring_mul f y2 z1)
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ring_div f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  (ring_sub f
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f y2 z1)
                      (ring_mul f y1 z2))
                     2)
                    (ring_mul f z1 z2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   2)
                  (ring_mul f x1 z2)))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_pow f
                   (ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_div f x2 z2) 2))
                    a)
                   (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                  2)
                  (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)) /\
                  ring_div f
                  (ring_sub f
                   (ring_mul f
                    (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 z1)
                      (ring_mul f x1 z2))
                     2)
                    (ring_mul f x1 z2))
                   (ring_sub f
                    (ring_sub f
                     (ring_mul f
                      (ring_pow f
                       (ring_sub f (ring_mul f y2 z1)
                       (ring_mul f y1 z2))
                      2)
                     (ring_mul f z1 z2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    2)
                   (ring_mul f x1 z2))))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f y1 z2)))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_mul f
                   (ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_div f x2 z2) 2))
                    a)
                   (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                  (ring_sub f (ring_div f x2 z2)
                  (ring_sub f
                   (ring_pow f
                    (ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f (ring_div f x2 z2) 2))
                     a)
                    (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                   2)
                  (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
                  (ring_div f y2 z2) [240]
              proof
                assume ~(ring_div f y1 z1 = ring_0 f) [241];
                assume ring_div f y1 z1 = ring_div f y2 z2 [242];
                assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [243];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [244];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,232,230,244,243,242,241;
              ~(ring_div f y1 z1 = ring_0 f)
              ==> ring_div f y1 z1 = ring_div f y2 z2
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
              ==> ring_div f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  (ring_sub f
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f y2 z1)
                      (ring_mul f y1 z2))
                     2)
                    (ring_mul f z1 z2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   2)
                  (ring_mul f x1 z2)))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_pow f
                   (ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_div f x2 z2) 2))
                    a)
                   (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                  2)
                  (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)) /\
                  ring_div f
                  (ring_sub f
                   (ring_mul f
                    (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 z1)
                      (ring_mul f x1 z2))
                     2)
                    (ring_mul f x1 z2))
                   (ring_sub f
                    (ring_sub f
                     (ring_mul f
                      (ring_pow f
                       (ring_sub f (ring_mul f y2 z1)
                       (ring_mul f y1 z2))
                      2)
                     (ring_mul f z1 z2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    2)
                   (ring_mul f x1 z2))))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f y1 z2)))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_mul f
                   (ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_div f x2 z2) 2))
                    a)
                   (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                  (ring_sub f (ring_div f x2 z2)
                  (ring_sub f
                   (ring_pow f
                    (ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f (ring_div f x2 z2) 2))
                     a)
                    (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                   2)
                  (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
                  (ring_div f y2 z2) [245]
              proof
                assume ~(ring_div f y1 z1 = ring_0 f) [246];
                assume ring_div f y1 z1 = ring_div f y2 z2 [247];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [248];
                assume ~(ring_mul f (ring_neg f y1) z2 =
                         ring_mul f y2 z1) [249];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,232,230,249,248,247,246;
              ~(ring_div f y1 z1 = ring_0 f)
              ==> ring_div f y1 z1 = ring_div f y2 z2
              ==> ~(ring_mul f y1 z2 = ring_mul f y2 z1)
              ==> ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
              ==> ring_div f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  (ring_sub f
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f y2 z1)
                      (ring_mul f y1 z2))
                     2)
                    (ring_mul f z1 z2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   2)
                  (ring_mul f x1 z2)))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_pow f
                   (ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_div f x2 z2) 2))
                    a)
                   (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                  2)
                  (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)) /\
                  ring_div f
                  (ring_sub f
                   (ring_mul f
                    (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 z1)
                      (ring_mul f x1 z2))
                     2)
                    (ring_mul f x1 z2))
                   (ring_sub f
                    (ring_sub f
                     (ring_mul f
                      (ring_pow f
                       (ring_sub f (ring_mul f y2 z1)
                       (ring_mul f y1 z2))
                      2)
                     (ring_mul f z1 z2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    2)
                   (ring_mul f x1 z2))))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f y1 z2)))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_mul f
                   (ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_div f x2 z2) 2))
                    a)
                   (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                  (ring_sub f (ring_div f x2 z2)
                  (ring_sub f
                   (ring_pow f
                    (ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f (ring_div f x2 z2) 2))
                     a)
                    (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
                   2)
                  (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
                  (ring_div f y2 z2) [250]
              proof
                assume ~(ring_div f y1 z1 = ring_0 f) [251];
                assume ring_div f y1 z1 = ring_div f y2 z2 [252];
                assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [253];
                assume ~(ring_mul f (ring_neg f y1) z2 =
                         ring_mul f y2 z1) [254];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,232,230,254,253,252,251;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,234,233,232,231,230,235,240,245,250;
            ring_div f
            (ring_mul f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            (ring_sub f
             (ring_sub f
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
               2)
              (ring_mul f z1 z2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             3))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2)
            (ring_mul f x1 z2)))))
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             3)
            (ring_mul f z1 z2)) =
            ring_sub f
            (ring_pow f
             (ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f (ring_div f x2 z2) 2))
              a)
             (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
            2)
            (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)) /\
            ring_div f
            (ring_sub f
             (ring_mul f
              (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
             (ring_sub f
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
               2)
              (ring_mul f x1 z2))
             (ring_sub f
              (ring_sub f
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                2)
               (ring_mul f z1 z2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              2)
             (ring_mul f x1 z2))))))
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             3)
            (ring_mul f y1 z2)))
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             3)
            (ring_mul f z1 z2)) =
            ring_sub f
            (ring_mul f
             (ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f (ring_div f x2 z2) 2))
              a)
             (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
            (ring_sub f (ring_div f x2 z2)
            (ring_sub f
             (ring_pow f
              (ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3)
                (ring_pow f (ring_div f x2 z2) 2))
               a)
              (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
             2)
            (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
            (ring_div f y2 z2) [255]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,197,196,195,194,228,229;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,197,196,195,194,228,255;
          (if ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              3)
              (ring_mul f z1 z2) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_mul f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 (ring_sub f
                  (ring_sub f
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                    2)
                   (ring_mul f z1 z2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  2)
                 (ring_mul f x1 z2)))))
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3)
                 (ring_mul f z1 z2)),
                 ring_div f
                 (ring_sub f
                  (ring_mul f
                   (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                  (ring_sub f
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    2)
                   (ring_mul f x1 z2))
                  (ring_sub f
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f y2 z1)
                      (ring_mul f y1 z2))
                     2)
                    (ring_mul f z1 z2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   2)
                  (ring_mul f x1 z2))))))
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3)
                 (ring_mul f y1 z2)))
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3)
                 (ring_mul f z1 z2)))) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f (ring_div f x2 z2) 2))
             a)
            (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
           2)
           (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)),
           ring_sub f
           (ring_mul f
            (ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f (ring_div f x2 z2) 2))
             a)
            (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
           (ring_sub f (ring_div f x2 z2)
           (ring_sub f
            (ring_pow f
             (ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f (ring_div f x2 z2) 2))
              a)
             (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
            2)
           (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
           (ring_div f y2 z2)) [256]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,197,196,195,194,198,227;
          weierstrass_of_projective f
          (ring_mul f
           (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           (ring_sub f
            (ring_sub f
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
              2)
             (ring_mul f z1 z2))
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            2)
           (ring_mul f x1 z2)))),
           ring_sub f
           (ring_mul f
            (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
           (ring_sub f
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2)
            (ring_mul f x1 z2))
           (ring_sub f
            (ring_sub f
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
              2)
             (ring_mul f z1 z2))
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            2)
           (ring_mul f x1 z2))))))
           (ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3)
           (ring_mul f y1 z2)),
           ring_mul f
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           3)
           (ring_mul f z1 z2)) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f (ring_div f x2 z2) 2))
             a)
            (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
           2)
           (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)),
           ring_sub f
           (ring_mul f
            (ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f (ring_div f x2 z2) 2))
             a)
            (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
           (ring_sub f (ring_div f x2 z2)
           (ring_sub f
            (ring_pow f
             (ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f (ring_div f x2 z2) 2))
              a)
             (ring_mul f (ring_of_num f 2) (ring_div f y2 z2)))
            2)
           (ring_mul f (ring_of_num f 2) (ring_div f x2 z2)))))
           (ring_div f y2 z2)) [257]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_projective]),14,13,12,11,10,9,8,7,6,5,4,26,25,197,196,195,194,256;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,197,196,195,194,257;
        ~(ring_div f y1 z1 = ring_div f y2 z2 /\
          ~(ring_div f y1 z1 = ring_0 f))
        ==> ring_div f x1 z1 = ring_div f x2 z2
        ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
        ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f y1 z2 = ring_mul f y2 z1)
        ==> weierstrass_of_projective f
            (let u = ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2)
             and v = ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2) in
             let w =
                 ring_sub f
                 (ring_sub f
                  (ring_mul f (ring_pow f u 2) (ring_mul f z1 z2))
                 (ring_pow f v 3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_pow f v 2) (ring_mul f x1 z2))) in
             ring_mul f v w,
             ring_sub f
             (ring_mul f u
             (ring_sub f
              (ring_mul f (ring_pow f v 2) (ring_mul f x1 z2))
             w))
             (ring_mul f (ring_pow f v 3) (ring_mul f y1 z2)),
             ring_mul f (ring_pow f v 3) (ring_mul f z1 z2)) =
            NONE [258]
        proof
          assume ~(ring_div f y1 z1 = ring_div f y2 z2 /\
                   ~(ring_div f y1 z1 = ring_0 f)) [259];
          assume ring_div f x1 z1 = ring_div f x2 z2 [260];
          assume ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
                   ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1) [261];
          assume ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
                   ring_mul f y1 z2 = ring_mul f y2 z1) [262];
          ~(ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3)
            (ring_mul f z1 z2) =
            ring_0 f)
          ==> SOME
              (ring_div f
               (ring_mul f
                (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
               (ring_sub f
                (ring_sub f
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                  2)
                 (ring_mul f z1 z2))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                3))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                2)
               (ring_mul f x1 z2)))))
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                3)
               (ring_mul f z1 z2)),
               ring_div f
               (ring_sub f
                (ring_mul f
                 (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                (ring_sub f
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  2)
                 (ring_mul f x1 z2))
                (ring_sub f
                 (ring_sub f
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                   2)
                  (ring_mul f z1 z2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 2)
                (ring_mul f x1 z2))))))
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                3)
               (ring_mul f y1 z2)))
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                3)
               (ring_mul f z1 z2))) =
              NONE [263]
          proof
            assume ~(ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 z1)
                      (ring_mul f x1 z2))
                     3)
                     (ring_mul f z1 z2) =
                     ring_0 f) [264];
            ~(ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              3)
              (ring_mul f z1 z2) =
              ring_0 f)
            ==> ~(ring_div f y1 z1 = ring_div f y2 z2) \/
                ring_div f y1 z1 = ring_0 f
            ==> ring_div f x1 z1 = ring_div f x2 z2
            ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
            ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                ~(ring_mul f y1 z2 = ring_mul f y2 z1)
            ==> F [265]
            proof
              assume ~(ring_mul f
                       (ring_pow f
                        (ring_sub f (ring_mul f x2 z1)
                        (ring_mul f x1 z2))
                       3)
                       (ring_mul f z1 z2) =
                       ring_0 f) [266];
              assume ~(ring_div f y1 z1 = ring_div f y2 z2) \/
                     ring_div f y1 z1 = ring_0 f [267];
              assume ring_div f x1 z1 = ring_div f x2 z2 [268];
              assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                     ~(ring_mul f (ring_neg f y1) z2 =
                       ring_mul f y2 z1) [269];
              assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                     ~(ring_mul f y1 z2 = ring_mul f y2 z1) [270];
              ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_div f y1 z1 = ring_div f y2 z2)
              ==> F [271]
              proof
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [272];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [273];
                assume ~(ring_div f y1 z1 = ring_div f y2 z2) [274];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,268,266,274,273,273;
              ~(ring_mul f y1 z2 = ring_mul f y2 z1)
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_div f y1 z1 = ring_div f y2 z2)
              ==> F [275]
              proof
                assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [276];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [277];
                assume ~(ring_div f y1 z1 = ring_div f y2 z2) [278];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,268,266,278,277,276;
              ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
              ==> ~(ring_div f y1 z1 = ring_div f y2 z2)
              ==> F [279]
              proof
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [280];
                assume ~(ring_mul f (ring_neg f y1) z2 =
                         ring_mul f y2 z1) [281];
                assume ~(ring_div f y1 z1 = ring_div f y2 z2) [282];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,268,266,282,281,280;
              ~(ring_mul f y1 z2 = ring_mul f y2 z1)
              ==> ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
              ==> ~(ring_div f y1 z1 = ring_div f y2 z2)
              ==> F [283]
              proof
                assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [284];
                assume ~(ring_mul f (ring_neg f y1) z2 =
                         ring_mul f y2 z1) [285];
                assume ~(ring_div f y1 z1 = ring_div f y2 z2) [286];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,268,266,286,285,284;
              ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ring_div f y1 z1 = ring_0 f
              ==> F [287]
              proof
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [288];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [289];
                assume ring_div f y1 z1 = ring_0 f [290];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,268,266,290,289,289;
              ~(ring_mul f y1 z2 = ring_mul f y2 z1)
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ring_div f y1 z1 = ring_0 f
              ==> F [291]
              proof
                assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [292];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [293];
                assume ring_div f y1 z1 = ring_0 f [294];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,268,266,294,293,292;
              ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
              ==> ring_div f y1 z1 = ring_0 f
              ==> F [295]
              proof
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [296];
                assume ~(ring_mul f (ring_neg f y1) z2 =
                         ring_mul f y2 z1) [297];
                assume ring_div f y1 z1 = ring_0 f [298];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,268,266,298,297,296;
              ~(ring_mul f y1 z2 = ring_mul f y2 z1)
              ==> ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
              ==> ring_div f y1 z1 = ring_0 f
              ==> F [299]
              proof
                assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [300];
                assume ~(ring_mul f (ring_neg f y1) z2 =
                         ring_mul f y2 z1) [301];
                assume ring_div f y1 z1 = ring_0 f [302];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,268,266,302,301,300;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 8 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,270,269,268,267,266,271,275,279,283,287,291,295,299;
            F [303]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,262,261,260,259,264,265;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,262,261,260,259,264,303;
          (if ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              3)
              (ring_mul f z1 z2) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_mul f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 (ring_sub f
                  (ring_sub f
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                    2)
                   (ring_mul f z1 z2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  2)
                 (ring_mul f x1 z2)))))
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3)
                 (ring_mul f z1 z2)),
                 ring_div f
                 (ring_sub f
                  (ring_mul f
                   (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                  (ring_sub f
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    2)
                   (ring_mul f x1 z2))
                  (ring_sub f
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f y2 z1)
                      (ring_mul f y1 z2))
                     2)
                    (ring_mul f z1 z2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   2)
                  (ring_mul f x1 z2))))))
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3)
                 (ring_mul f y1 z2)))
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3)
                 (ring_mul f z1 z2)))) =
          NONE [304]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,262,261,260,259,263;
          weierstrass_of_projective f
          (ring_mul f
           (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           (ring_sub f
            (ring_sub f
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
              2)
             (ring_mul f z1 z2))
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            2)
           (ring_mul f x1 z2)))),
           ring_sub f
           (ring_mul f
            (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
           (ring_sub f
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2)
            (ring_mul f x1 z2))
           (ring_sub f
            (ring_sub f
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
              2)
             (ring_mul f z1 z2))
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            2)
           (ring_mul f x1 z2))))))
           (ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3)
           (ring_mul f y1 z2)),
           ring_mul f
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           3)
           (ring_mul f z1 z2)) =
          NONE [305]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_projective]),14,13,12,11,10,9,8,7,6,5,4,26,25,262,261,260,259,304;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,262,261,260,259,305;
        ~(ring_div f x1 z1 = ring_div f x2 z2)
        ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
        ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f y1 z2 = ring_mul f y2 z1)
        ==> weierstrass_of_projective f
            (let u = ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2)
             and v = ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2) in
             let w =
                 ring_sub f
                 (ring_sub f
                  (ring_mul f (ring_pow f u 2) (ring_mul f z1 z2))
                 (ring_pow f v 3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f (ring_pow f v 2) (ring_mul f x1 z2))) in
             ring_mul f v w,
             ring_sub f
             (ring_mul f u
             (ring_sub f
              (ring_mul f (ring_pow f v 2) (ring_mul f x1 z2))
             w))
             (ring_mul f (ring_pow f v 3) (ring_mul f y1 z2)),
             ring_mul f (ring_pow f v 3) (ring_mul f z1 z2)) =
            (let m =
                 ring_div f
                 (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                 (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)) in
             let y3 =
                 ring_sub f
                 (ring_mul f m (ring_sub f (ring_div f x1 z1) x3))
                 (ring_div f y1 z1) in
             SOME (x3,y3)) [306]
        proof
          assume ~(ring_div f x1 z1 = ring_div f x2 z2) [307];
          assume ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
                   ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1) [308];
          assume ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
                   ring_mul f y1 z2 = ring_mul f y2 z1) [309];
          ring_mul f
          (ring_pow f
           (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
          3)
          (ring_mul f z1 z2) =
          ring_0 f
          ==> NONE =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_div f
                 (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
               2)
               (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)),
               ring_sub f
               (ring_mul f
                (ring_div f
                 (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
               (ring_sub f (ring_div f x1 z1)
               (ring_sub f
                (ring_pow f
                 (ring_div f
                  (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                 (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                2)
               (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
               (ring_div f y1 z1)) [310]
          proof
            assume ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                   (ring_mul f z1 z2) =
                   ring_0 f [311];
            ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3)
            (ring_mul f z1 z2) =
            ring_0 f
            ==> ~(ring_div f x1 z1 = ring_div f x2 z2)
            ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
            ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                ~(ring_mul f y1 z2 = ring_mul f y2 z1)
            ==> F [312]
            proof
              assume ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 z1)
                      (ring_mul f x1 z2))
                     3)
                     (ring_mul f z1 z2) =
                     ring_0 f [313];
              assume ~(ring_div f x1 z1 = ring_div f x2 z2) [314];
              assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                     ~(ring_mul f (ring_neg f y1) z2 =
                       ring_mul f y2 z1) [315];
              assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                     ~(ring_mul f y1 z2 = ring_mul f y2 z1) [316];
              ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> F [317]
              proof
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [318];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [319];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,314,313,319,319;
              ~(ring_mul f y1 z2 = ring_mul f y2 z1)
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> F [320]
              proof
                assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [321];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [322];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,314,313,322,321;
              ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
              ==> F [323]
              proof
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [324];
                assume ~(ring_mul f (ring_neg f y1) z2 =
                         ring_mul f y2 z1) [325];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,314,313,325,324;
              ~(ring_mul f y1 z2 = ring_mul f y2 z1)
              ==> ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
              ==> F [326]
              proof
                assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [327];
                assume ~(ring_mul f (ring_neg f y1) z2 =
                         ring_mul f y2 z1) [328];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,314,313,328,327;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,316,315,314,313,317,320,323,326;
            F [329]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,309,308,307,311,312;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,309,308,307,311,329;
          ~(ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3)
            (ring_mul f z1 z2) =
            ring_0 f)
          ==> SOME
              (ring_div f
               (ring_mul f
                (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
               (ring_sub f
                (ring_sub f
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                  2)
                 (ring_mul f z1 z2))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                3))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                2)
               (ring_mul f x1 z2)))))
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                3)
               (ring_mul f z1 z2)),
               ring_div f
               (ring_sub f
                (ring_mul f
                 (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                (ring_sub f
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  2)
                 (ring_mul f x1 z2))
                (ring_sub f
                 (ring_sub f
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                   2)
                  (ring_mul f z1 z2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 2)
                (ring_mul f x1 z2))))))
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                3)
               (ring_mul f y1 z2)))
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                3)
               (ring_mul f z1 z2))) =
              SOME
              (ring_sub f
               (ring_pow f
                (ring_div f
                 (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
               2)
               (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)),
               ring_sub f
               (ring_mul f
                (ring_div f
                 (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
               (ring_sub f (ring_div f x1 z1)
               (ring_sub f
                (ring_pow f
                 (ring_div f
                  (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                 (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                2)
               (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
               (ring_div f y1 z1)) [330]
          proof
            assume ~(ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 z1)
                      (ring_mul f x1 z2))
                     3)
                     (ring_mul f z1 z2) =
                     ring_0 f) [331];
            ~(ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              3)
              (ring_mul f z1 z2) =
              ring_0 f)
            ==> ~(ring_div f x1 z1 = ring_div f x2 z2)
            ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
            ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                ~(ring_mul f y1 z2 = ring_mul f y2 z1)
            ==> ring_div f
                (ring_mul f
                 (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                (ring_sub f
                 (ring_sub f
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                   2)
                  (ring_mul f z1 z2))
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 2)
                (ring_mul f x1 z2)))))
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 3)
                (ring_mul f z1 z2)) =
                ring_sub f
                (ring_pow f
                 (ring_div f
                  (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                 (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                2)
                (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)) /\
                ring_div f
                (ring_sub f
                 (ring_mul f
                  (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                 (ring_sub f
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   2)
                  (ring_mul f x1 z2))
                 (ring_sub f
                  (ring_sub f
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                    2)
                   (ring_mul f z1 z2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  2)
                 (ring_mul f x1 z2))))))
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 3)
                (ring_mul f y1 z2)))
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 3)
                (ring_mul f z1 z2)) =
                ring_sub f
                (ring_mul f
                 (ring_div f
                  (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                 (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                (ring_sub f (ring_div f x1 z1)
                (ring_sub f
                 (ring_pow f
                  (ring_div f
                   (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                  (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                 2)
                (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
                (ring_div f y1 z1) [332]
            proof
              assume ~(ring_mul f
                       (ring_pow f
                        (ring_sub f (ring_mul f x2 z1)
                        (ring_mul f x1 z2))
                       3)
                       (ring_mul f z1 z2) =
                       ring_0 f) [333];
              assume ~(ring_div f x1 z1 = ring_div f x2 z2) [334];
              assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                     ~(ring_mul f (ring_neg f y1) z2 =
                       ring_mul f y2 z1) [335];
              assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) \/
                     ~(ring_mul f y1 z2 = ring_mul f y2 z1) [336];
              ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ring_div f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  (ring_sub f
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f y2 z1)
                      (ring_mul f y1 z2))
                     2)
                    (ring_mul f z1 z2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   2)
                  (ring_mul f x1 z2)))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_pow f
                   (ring_div f
                    (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                   (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                  2)
                  (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)) /\
                  ring_div f
                  (ring_sub f
                   (ring_mul f
                    (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 z1)
                      (ring_mul f x1 z2))
                     2)
                    (ring_mul f x1 z2))
                   (ring_sub f
                    (ring_sub f
                     (ring_mul f
                      (ring_pow f
                       (ring_sub f (ring_mul f y2 z1)
                       (ring_mul f y1 z2))
                      2)
                     (ring_mul f z1 z2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    2)
                   (ring_mul f x1 z2))))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f y1 z2)))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_mul f
                   (ring_div f
                    (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                   (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                  (ring_sub f (ring_div f x1 z1)
                  (ring_sub f
                   (ring_pow f
                    (ring_div f
                     (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                    (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                   2)
                  (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
                  (ring_div f y1 z1) [337]
              proof
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [338];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [339];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,334,333,339,339;
              ~(ring_mul f y1 z2 = ring_mul f y2 z1)
              ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ring_div f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  (ring_sub f
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f y2 z1)
                      (ring_mul f y1 z2))
                     2)
                    (ring_mul f z1 z2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   2)
                  (ring_mul f x1 z2)))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_pow f
                   (ring_div f
                    (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                   (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                  2)
                  (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)) /\
                  ring_div f
                  (ring_sub f
                   (ring_mul f
                    (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 z1)
                      (ring_mul f x1 z2))
                     2)
                    (ring_mul f x1 z2))
                   (ring_sub f
                    (ring_sub f
                     (ring_mul f
                      (ring_pow f
                       (ring_sub f (ring_mul f y2 z1)
                       (ring_mul f y1 z2))
                      2)
                     (ring_mul f z1 z2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    2)
                   (ring_mul f x1 z2))))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f y1 z2)))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_mul f
                   (ring_div f
                    (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                   (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                  (ring_sub f (ring_div f x1 z1)
                  (ring_sub f
                   (ring_pow f
                    (ring_div f
                     (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                    (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                   2)
                  (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
                  (ring_div f y1 z1) [340]
              proof
                assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [341];
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [342];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,334,333,342,341;
              ~(ring_mul f x1 z2 = ring_mul f x2 z1)
              ==> ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
              ==> ring_div f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  (ring_sub f
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f y2 z1)
                      (ring_mul f y1 z2))
                     2)
                    (ring_mul f z1 z2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   2)
                  (ring_mul f x1 z2)))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_pow f
                   (ring_div f
                    (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                   (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                  2)
                  (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)) /\
                  ring_div f
                  (ring_sub f
                   (ring_mul f
                    (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 z1)
                      (ring_mul f x1 z2))
                     2)
                    (ring_mul f x1 z2))
                   (ring_sub f
                    (ring_sub f
                     (ring_mul f
                      (ring_pow f
                       (ring_sub f (ring_mul f y2 z1)
                       (ring_mul f y1 z2))
                      2)
                     (ring_mul f z1 z2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    2)
                   (ring_mul f x1 z2))))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f y1 z2)))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_mul f
                   (ring_div f
                    (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                   (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                  (ring_sub f (ring_div f x1 z1)
                  (ring_sub f
                   (ring_pow f
                    (ring_div f
                     (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                    (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                   2)
                  (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
                  (ring_div f y1 z1) [343]
              proof
                assume ~(ring_mul f x1 z2 = ring_mul f x2 z1) [344];
                assume ~(ring_mul f (ring_neg f y1) z2 =
                         ring_mul f y2 z1) [345];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,334,333,345,344;
              ~(ring_mul f y1 z2 = ring_mul f y2 z1)
              ==> ~(ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
              ==> ring_div f
                  (ring_mul f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  (ring_sub f
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f y2 z1)
                      (ring_mul f y1 z2))
                     2)
                    (ring_mul f z1 z2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   2)
                  (ring_mul f x1 z2)))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_pow f
                   (ring_div f
                    (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                   (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                  2)
                  (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)) /\
                  ring_div f
                  (ring_sub f
                   (ring_mul f
                    (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f x2 z1)
                      (ring_mul f x1 z2))
                     2)
                    (ring_mul f x1 z2))
                   (ring_sub f
                    (ring_sub f
                     (ring_mul f
                      (ring_pow f
                       (ring_sub f (ring_mul f y2 z1)
                       (ring_mul f y1 z2))
                      2)
                     (ring_mul f z1 z2))
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    3))
                   (ring_mul f (ring_of_num f 2)
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    2)
                   (ring_mul f x1 z2))))))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f y1 z2)))
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3)
                  (ring_mul f z1 z2)) =
                  ring_sub f
                  (ring_mul f
                   (ring_div f
                    (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                   (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                  (ring_sub f (ring_div f x1 z1)
                  (ring_sub f
                   (ring_pow f
                    (ring_div f
                     (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                    (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
                   2)
                  (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
                  (ring_div f y1 z1) [346]
              proof
                assume ~(ring_mul f y1 z2 = ring_mul f y2 z1) [347];
                assume ~(ring_mul f (ring_neg f y1) z2 =
                         ring_mul f y2 z1) [348];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,334,333,348,347;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT
  (orelse_ (FIRST_X_ASSUM DISJ_CASES_TAC)
     (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)))),14,13,12,11,10,9,8,7,6,5,4,26,25,336,335,334,333,337,340,343,346;
            ring_div f
            (ring_mul f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            (ring_sub f
             (ring_sub f
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
               2)
              (ring_mul f z1 z2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             3))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2)
            (ring_mul f x1 z2)))))
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             3)
            (ring_mul f z1 z2)) =
            ring_sub f
            (ring_pow f
             (ring_div f
              (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
             (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
            2)
            (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)) /\
            ring_div f
            (ring_sub f
             (ring_mul f
              (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
             (ring_sub f
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
               2)
              (ring_mul f x1 z2))
             (ring_sub f
              (ring_sub f
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                2)
               (ring_mul f z1 z2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              2)
             (ring_mul f x1 z2))))))
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             3)
            (ring_mul f y1 z2)))
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             3)
            (ring_mul f z1 z2)) =
            ring_sub f
            (ring_mul f
             (ring_div f
              (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
             (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
            (ring_sub f (ring_div f x1 z1)
            (ring_sub f
             (ring_pow f
              (ring_div f
               (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
              (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
             2)
            (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
            (ring_div f y1 z1) [349]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM])),14,13,12,11,10,9,8,7,6,5,4,26,25,309,308,307,331,332;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,5,4,26,25,309,308,307,331,349;
          (if ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              3)
              (ring_mul f z1 z2) =
              ring_0 f
           then NONE
           else SOME
                (ring_div f
                 (ring_mul f
                  (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                 (ring_sub f
                  (ring_sub f
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                    2)
                   (ring_mul f z1 z2))
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3))
                 (ring_mul f (ring_of_num f 2)
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  2)
                 (ring_mul f x1 z2)))))
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3)
                 (ring_mul f z1 z2)),
                 ring_div f
                 (ring_sub f
                  (ring_mul f
                   (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                  (ring_sub f
                   (ring_mul f
                    (ring_pow f
                     (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                    2)
                   (ring_mul f x1 z2))
                  (ring_sub f
                   (ring_sub f
                    (ring_mul f
                     (ring_pow f
                      (ring_sub f (ring_mul f y2 z1)
                      (ring_mul f y1 z2))
                     2)
                    (ring_mul f z1 z2))
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   3))
                  (ring_mul f (ring_of_num f 2)
                  (ring_mul f
                   (ring_pow f
                    (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                   2)
                  (ring_mul f x1 z2))))))
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3)
                 (ring_mul f y1 z2)))
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
                  3)
                 (ring_mul f z1 z2)))) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_div f
             (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
            (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
           2)
           (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)),
           ring_sub f
           (ring_mul f
            (ring_div f
             (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
            (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
           (ring_sub f (ring_div f x1 z1)
           (ring_sub f
            (ring_pow f
             (ring_div f
              (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
             (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
            2)
           (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
           (ring_div f y1 z1)) [350]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,309,308,307,310,330;
          weierstrass_of_projective f
          (ring_mul f
           (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           (ring_sub f
            (ring_sub f
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
              2)
             (ring_mul f z1 z2))
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            2)
           (ring_mul f x1 z2)))),
           ring_sub f
           (ring_mul f
            (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
           (ring_sub f
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2)
            (ring_mul f x1 z2))
           (ring_sub f
            (ring_sub f
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
              2)
             (ring_mul f z1 z2))
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            2)
           (ring_mul f x1 z2))))))
           (ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3)
           (ring_mul f y1 z2)),
           ring_mul f
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           3)
           (ring_mul f z1 z2)) =
          SOME
          (ring_sub f
           (ring_pow f
            (ring_div f
             (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
            (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
           2)
           (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)),
           ring_sub f
           (ring_mul f
            (ring_div f
             (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
            (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
           (ring_sub f (ring_div f x1 z1)
           (ring_sub f
            (ring_pow f
             (ring_div f
              (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
             (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)))
            2)
           (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)))))
           (ring_div f y1 z1)) [351]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_projective]),14,13,12,11,10,9,8,7,6,5,4,26,25,309,308,307,350;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),14,13,12,11,10,9,8,7,6,5,4,26,25,309,308,307,351;
        weierstrass_of_projective f
        (if ring_mul f x1 z2 = ring_mul f x2 z1 /\
            ring_mul f y1 z2 = ring_mul f y2 z1
         then let t =
                  ring_add f (ring_mul f a (ring_pow f z1 2))
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
              and u = ring_mul f y1 z1 in
              let v = ring_mul f u (ring_mul f x1 y1) in
              let w =
                  ring_sub f (ring_pow f t 2)
                  (ring_mul f (ring_of_num f 8) v) in
              ring_mul f (ring_of_num f 2) (ring_mul f u w),
              ring_sub f
              (ring_mul f t
              (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
              (ring_mul f (ring_of_num f 8)
              (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
              ring_mul f (ring_of_num f 8) (ring_pow f u 3)
         else if ring_mul f x1 z2 = ring_mul f x2 z1 /\
                 ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1
              then ring_0 f,ring_1 f,ring_0 f
              else let u =
                       ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2)
                   and v =
                       ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2) in
                   let w =
                       ring_sub f
                       (ring_sub f
                        (ring_mul f (ring_pow f u 2)
                        (ring_mul f z1 z2))
                       (ring_pow f v 3))
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f (ring_pow f v 2) (ring_mul f x1 z2))) in
                   ring_mul f v w,
                   ring_sub f
                   (ring_mul f u
                   (ring_sub f
                    (ring_mul f (ring_pow f v 2) (ring_mul f x1 z2))
                   w))
                   (ring_mul f (ring_pow f v 3) (ring_mul f y1 z2)),
                   ring_mul f (ring_pow f v 3) (ring_mul f z1 z2)) =
        (if ring_div f x1 z1 = ring_div f x2 z2
         then if ring_div f y1 z1 = ring_div f y2 z2 /\
                 ~(ring_div f y1 z1 = ring_0 f)
              then let m =
                       ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f (ring_div f x1 z1) 2))
                       a)
                       (ring_mul f (ring_of_num f 2)
                       (ring_div f y1 z1)) in
                   let x3 =
                       ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2)
                       (ring_div f x1 z1)) in
                   let y3 =
                       ring_sub f
                       (ring_mul f m
                       (ring_sub f (ring_div f x1 z1) x3))
                       (ring_div f y1 z1) in
                   SOME (x3,y3)
              else NONE
         else let m =
                  ring_div f
                  (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                  (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)) in
              let x3 =
                  ring_sub f (ring_pow f m 2)
                  (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)) in
              let y3 =
                  ring_sub f
                  (ring_mul f m (ring_sub f (ring_div f x1 z1) x3))
                  (ring_div f y1 z1) in
              SOME (x3,y3)) [352]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 9 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,5,4,26,25,27,84,110,144,169,174,193,258,306;
        weierstrass_of_projective f
        (if projective_eq f (x1,y1,z1) (x2,y2,z2)
         then let t =
                  ring_add f (ring_mul f a (ring_pow f z1 2))
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
              and u = ring_mul f y1 z1 in
              let v = ring_mul f u (ring_mul f x1 y1) in
              let w =
                  ring_sub f (ring_pow f t 2)
                  (ring_mul f (ring_of_num f 8) v) in
              ring_mul f (ring_of_num f 2) (ring_mul f u w),
              ring_sub f
              (ring_mul f t
              (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
              (ring_mul f (ring_of_num f 8)
              (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
              ring_mul f (ring_of_num f 8) (ring_pow f u 3)
         else if projective_eq f (projective_neg (f,a,b) (x1,y1,z1))
                 (x2,y2,z2)
              then projective_0 (f,a,b)
              else let u =
                       ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2)
                   and v =
                       ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2) in
                   let w =
                       ring_sub f
                       (ring_sub f
                        (ring_mul f (ring_pow f u 2)
                        (ring_mul f z1 z2))
                       (ring_pow f v 3))
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f (ring_pow f v 2) (ring_mul f x1 z2))) in
                   ring_mul f v w,
                   ring_sub f
                   (ring_mul f u
                   (ring_sub f
                    (ring_mul f (ring_pow f v 2) (ring_mul f x1 z2))
                   w))
                   (ring_mul f (ring_pow f v 3) (ring_mul f y1 z2)),
                   ring_mul f (ring_pow f v 3) (ring_mul f z1 z2)) =
        (if ring_div f x1 z1 = ring_div f x2 z2
         then if ring_div f y1 z1 = ring_div f y2 z2 /\
                 ~(ring_div f y1 z1 = ring_0 f)
              then let m =
                       ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f (ring_div f x1 z1) 2))
                       a)
                       (ring_mul f (ring_of_num f 2)
                       (ring_div f y1 z1)) in
                   let x3 =
                       ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2)
                       (ring_div f x1 z1)) in
                   let y3 =
                       ring_sub f
                       (ring_mul f m
                       (ring_sub f (ring_div f x1 z1) x3))
                       (ring_div f y1 z1) in
                   SOME (x3,y3)
              else NONE
         else let m =
                  ring_div f
                  (ring_sub f (ring_div f y2 z2) (ring_div f y1 z1))
                  (ring_sub f (ring_div f x2 z2) (ring_div f x1 z1)) in
              let x3 =
                  ring_sub f (ring_pow f m 2)
                  (ring_add f (ring_div f x1 z1) (ring_div f x2 z2)) in
              let y3 =
                  ring_sub f
                  (ring_mul f m (ring_sub f (ring_div f x1 z1) x3))
                  (ring_div f y1 z1) in
              SOME (x3,y3)) [353]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [projective_eq; projective_neg; projective_0]),14,13,12,11,10,9,8,7,6,5,4,26,25,352;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [weierstrass_of_projective; weierstrass_add]),14,13,12,11,10,9,8,7,6,5,4,26,25,353;
      weierstrass_of_projective f
      (if z1 = ring_0 f
       then x2,y2,z2
       else if z2 = ring_0 f
            then x1,y1,z1
            else if projective_eq f (x1,y1,z1) (x2,y2,z2)
                 then let t =
                          ring_add f (ring_mul f a (ring_pow f z1 2))
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x1 2))
                      and u = ring_mul f y1 z1 in
                      let v = ring_mul f u (ring_mul f x1 y1) in
                      let w =
                          ring_sub f (ring_pow f t 2)
                          (ring_mul f (ring_of_num f 8) v) in
                      ring_mul f (ring_of_num f 2) (ring_mul f u w),
                      ring_sub f
                      (ring_mul f t
                      (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
                      (ring_mul f (ring_of_num f 8)
                      (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
                      ring_mul f (ring_of_num f 8) (ring_pow f u 3)
                 else if projective_eq f
                         (projective_neg (f,a,b) (x1,y1,z1))
                         (x2,y2,z2)
                      then projective_0 (f,a,b)
                      else let u =
                               ring_sub f (ring_mul f y2 z1)
                               (ring_mul f y1 z2)
                           and v =
                               ring_sub f (ring_mul f x2 z1)
                               (ring_mul f x1 z2) in
                           let w =
                               ring_sub f
                               (ring_sub f
                                (ring_mul f (ring_pow f u 2)
                                (ring_mul f z1 z2))
                               (ring_pow f v 3))
                               (ring_mul f (ring_of_num f 2)
                               (ring_mul f (ring_pow f v 2)
                               (ring_mul f x1 z2))) in
                           ring_mul f v w,
                           ring_sub f
                           (ring_mul f u
                           (ring_sub f
                            (ring_mul f (ring_pow f v 2)
                            (ring_mul f x1 z2))
                           w))
                           (ring_mul f (ring_pow f v 3)
                           (ring_mul f y1 z2)),
                           ring_mul f (ring_pow f v 3)
                           (ring_mul f z1 z2)) =
      weierstrass_add (f,a,b)
      (if z1 = ring_0 f
       then NONE
       else SOME (ring_div f x1 z1,ring_div f y1 z1))
      (if z2 = ring_0 f
       then NONE
       else SOME (ring_div f x2 z2,ring_div f y2 z2)) [354]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (MAP_EVERY ASM_CASES_TAC
  [parse_term "z1:A = ring_0 f"; parse_term "z2:A = ring_0 f"]),14,13,12,11,10,9,8,7,6,5,4,15,18,21,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_of_projective; projective_add]),14,13,12,11,10,9,8,7,6,5,4,354;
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
      ==> weierstrass_of_projective (f :(A)ring)
          (projective_add ((f :(A)ring),a,b) (p1,p1',p2)
          (p1'',p1''',p2')) =
          weierstrass_add ((f :(A)ring),a,b)
          (weierstrass_of_projective (f :(A)ring) (p1,p1',p2))
          (weierstrass_of_projective (f :(A)ring) (p1'',p1''',p2')) [355] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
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
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FIELD_CHAR_NOT23; FORALL_PAIR_THM; projective_point]),355;
|miz}));;

let PROJECTIVE_EQ_ADD = Miz3_inline.prove
 (`!(f:A ring) a b p p' q q'.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        projective_point f p /\ projective_point f p' /\
        projective_point f q /\ projective_point f q' /\
        projective_eq f p p' /\ projective_eq f q q'
        ==> projective_eq f
              (projective_add (f,a,b) p q) (projective_add (f,a,b) p' q')`,
  ("@binding:EC/projective.ml:307:4:PROJECTIVE_EQ_ADD:0", {miz|!(f:(A)ring) a b p p' q q'. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
projective_point f p /\
projective_point f p' /\
projective_point f q /\
projective_point f q' /\
projective_eq f p p' /\
projective_eq f q q'
==> projective_eq f (projective_add (f,a,b) p q)
    (projective_add (f,a,b) p' q'))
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
    assume projective_point f p [hyp6];
    assume projective_point f p' [hyp7];
    assume projective_point f q [hyp8];
    assume projective_point f q' [hyp9];
    thus projective_eq f p p' /\ projective_eq f q q'
    ==> projective_eq f (projective_add (f,a,b) p q)
        (projective_add (f,a,b) p' q') by ASM_SIMP_TAC [GSYM WEIERSTRASS_OF_PROJECTIVE_EQ; PROJECTIVE_POINT_ADD; WEIERSTRASS_OF_PROJECTIVE_ADD], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
  end;
qed by REPLICATE_TAC 9 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), sufficient;
|miz}));;

let WEIERSTRASS_OF_PROJECTIVE_ADD_OF_WEIERSTRASS = Miz3_inline.prove
 (`!(f:A ring) a b p q.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_point f p /\ weierstrass_point f q
        ==> weierstrass_of_projective f
             (projective_add (f,a,b)
               (projective_of_weierstrass f p)
               (projective_of_weierstrass f q)) =
            weierstrass_add (f,a,b) p q`,
  ("@binding:EC/projective.ml:321:4:WEIERSTRASS_OF_PROJECTIVE_ADD_OF_WEIERSTRASS:0", {miz|!(f:(A)ring) a b p q. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_point f p /\
weierstrass_point f q
==> weierstrass_of_projective f
    (projective_add (f,a,b) (projective_of_weierstrass f p)
    (projective_of_weierstrass f q)) =
    weierstrass_add (f,a,b) p q) by SIMP_TAC
  [WEIERSTRASS_OF_PROJECTIVE_ADD;
  PROJECTIVE_OF_WEIERSTRASS_POINT;
  WEIERSTRASS_OF_PROJECTIVE_OF_WEIERSTRASS];
|miz}));;

let PROJECTIVE_OF_WEIERSTRASS_ADD = Miz3_inline.prove
 (`!(f:A ring) a b p q.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_point f p /\ weierstrass_point f q
        ==> projective_eq f
             (projective_of_weierstrass f (weierstrass_add (f,a,b) p q))
             (projective_add (f,a,b)
               (projective_of_weierstrass f p)
               (projective_of_weierstrass f q))`,
  ("@binding:EC/projective.ml:335:4:PROJECTIVE_OF_WEIERSTRASS_ADD:0", {miz|!(f:(A)ring) a b p q. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_point f p /\
weierstrass_point f q
==> projective_eq f
    (projective_of_weierstrass f (weierstrass_add (f,a,b) p q))
    (projective_add (f,a,b) (projective_of_weierstrass f p)
    (projective_of_weierstrass f q))) by SIMP_TAC
  [GSYM WEIERSTRASS_OF_PROJECTIVE_EQ;
  PROJECTIVE_OF_WEIERSTRASS_POINT;
  PROJECTIVE_POINT_ADD;
  WEIERSTRASS_POINT_ADD;
  WEIERSTRASS_OF_PROJECTIVE_ADD;
  WEIERSTRASS_OF_PROJECTIVE_OF_WEIERSTRASS];
|miz}));;

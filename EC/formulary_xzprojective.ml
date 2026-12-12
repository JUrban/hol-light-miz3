(* ========================================================================= *)
(* Specific formulas for evaluating (X,Z)-only projective point operations.  *)
(* ========================================================================= *)

needs "EC/xzprojective.ml";;

(* ------------------------------------------------------------------------- *)
(* Montgomery ladder step, XZ-coordinate differential addition and doubling. *)
(*                                                                           *)
(* Source: Montgomery [1987] "Speeding the Pollard and elliptic curve..."    *)
(* ------------------------------------------------------------------------- *)

(***
 ***
http://hyperelliptic.org/EFD/g1p/auto-code/montgom/xz/ladder/mladd-1987-m.op3
 ***)

let mladd_1987_m = new_definition
 `mladd_1987_m (f:A ring,a:A,b:A) a24 X1 (X2,Z2) (X3,Z3) =
        let A = ring_add f X2 Z2 in
        let AA = ring_pow f A 2 in
        let B = ring_sub f X2 Z2 in
        let BB = ring_pow f B 2 in
        let E = ring_sub f AA BB in
        let C = ring_add f X3 Z3 in
        let D = ring_sub f X3 Z3 in
        let DA = ring_mul f D A in
        let CB = ring_mul f C B in
        let t0 = ring_add f DA CB in
        let X5 = ring_pow f t0 2 in
        let t1 = ring_sub f DA CB in
        let t2 = ring_pow f t1 2 in
        let Z5 = ring_mul f X1 t2 in
        let X4 = ring_mul f AA BB in
        let t3 = ring_mul f a24 E in
        let t4 = ring_add f BB t3 in
        let Z4 = ring_mul f E t4 in
        (X4,Z4),(X5,Z5)`;;

let MLADD_1987_M = Miz3_inline.prove
 (`!f (a:A) b a24 X1 X2 Z2 X3 Z3.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        a24 IN ring_carrier f /\ X1 IN ring_carrier f /\
        X2 IN ring_carrier f /\ Z2 IN ring_carrier f /\
        X3 IN ring_carrier f /\ Z3 IN ring_carrier f /\
        ring_mul f (ring_of_num f 4) a24 = ring_add f a (ring_of_num f 2)
        ==> mladd_1987_m (f,a,b) a24 X1 (X2,Z2) (X3,Z3) =
                (montgomery_xzdouble (f,a,b) (X2,Z2),
                 montgomery_xzdiffadd (f,a,b) (X1,ring_1 f) (X2,Z2) (X3,Z3))`,
  ("@binding:EC/formulary_xzprojective.ml:40:4:MLADD_1987_M:0", {miz|!(f:(A)ring) a b a24 X1 X2 Z2 X3 Z3. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
a24 IN ring_carrier f /\
X1 IN ring_carrier f /\
X2 IN ring_carrier f /\
Z2 IN ring_carrier f /\
X3 IN ring_carrier f /\
Z3 IN ring_carrier f /\
ring_mul f (ring_of_num f 4) a24 = ring_add f a (ring_of_num f 2)
==> mladd_1987_m (f,a,b) a24 X1 (X2,Z2) (X3,Z3) =
    montgomery_xzdouble (f,a,b) (X2,Z2),
    montgomery_xzdiffadd (f,a,b) (X1,ring_1 f) (X2,Z2) (X3,Z3))
proof
  forall f a b a24 X1 X2 Z2 X3 Z3.
      field f /\
      ~(ring_char f divides 2) /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      a24 IN ring_carrier f /\
      X1 IN ring_carrier f /\
      X2 IN ring_carrier f /\
      Z2 IN ring_carrier f /\
      X3 IN ring_carrier f /\
      Z3 IN ring_carrier f /\
      ring_mul f (ring_of_num f 4) a24 = ring_add f a (ring_of_num f 2)
      ==> (let (A :A) = ring_add f X2 Z2 in
           let AA = ring_pow f (A :A) 2 in
           let B = ring_sub f X2 Z2 in
           let BB = ring_pow f B 2 in
           let E = ring_sub f AA BB in
           let C = ring_add f X3 Z3 in
           let D = ring_sub f X3 Z3 in
           let DA = ring_mul f D (A :A) in
           let CB = ring_mul f C B in
           let t0 = ring_add f DA CB in
           let X5 = ring_pow f t0 2 in
           let t1 = ring_sub f DA CB in
           let t2 = ring_pow f t1 2 in
           let Z5 = ring_mul f X1 t2 in
           let X4 = ring_mul f AA BB in
           let t3 = ring_mul f a24 E in
           let t4 = ring_add f BB t3 in
           let Z4 = ring_mul f E t4 in (X4,Z4),X5,Z5) =
          (ring_pow f (ring_sub f (ring_pow f X2 2) (ring_pow f Z2 2)) 2,
           ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f X2 Z2))
           (ring_add f (ring_pow f X2 2)
           (ring_add f (ring_mul f a (ring_mul f X2 Z2))
           (ring_pow f Z2 2)))),
          ring_mul f (ring_mul f (ring_of_num f 4) (ring_1 f))
          (ring_pow f (ring_sub f (ring_mul f X2 X3) (ring_mul f Z2 Z3))
          2),
          ring_mul f (ring_mul f (ring_of_num f 4) X1)
          (ring_pow f (ring_sub f (ring_mul f X2 Z3) (ring_mul f X3 Z2))
          2) [sufficient2]
  proof
    let f be (A)ring;
    let a b a24 X1 X2 Z2 X3 Z3 be A;
    assume field f /\
    ~(ring_char f divides 2) /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    a24 IN ring_carrier f /\
    X1 IN ring_carrier f /\
    X2 IN ring_carrier f /\
    Z2 IN ring_carrier f /\
    X3 IN ring_carrier f /\
    Z3 IN ring_carrier f /\
    ring_mul f (ring_of_num f 4) a24 = ring_add f a (ring_of_num f 2) [hyp];
    field f [part] by MESON_TAC, hyp;
    ~(ring_char f divides 2) [part2] by MESON_TAC, hyp;
    a IN ring_carrier f [part3] by MESON_TAC, hyp;
    b IN ring_carrier f [part4] by MESON_TAC, hyp;
    a24 IN ring_carrier f [part5] by MESON_TAC, hyp;
    X1 IN ring_carrier f [part6] by MESON_TAC, hyp;
    X2 IN ring_carrier f [part7] by MESON_TAC, hyp;
    Z2 IN ring_carrier f [part8] by MESON_TAC, hyp;
    X3 IN ring_carrier f [part9] by MESON_TAC, hyp;
    Z3 IN ring_carrier f [part10] by MESON_TAC, hyp;
    ring_mul f (ring_of_num f 4) a24 = ring_add f a (ring_of_num f 2) [part11] by MESON_TAC, hyp;
    now [sufficient5]
      let z be A;
      assume z IN ring_carrier f [hyp2];
      thus ~(ring_char f divides 16) by NOT_RING_CHAR_DIVIDES_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp2;
    end;
    (ring_mul f (ring_pow f (ring_add f X2 Z2) 2)
     (ring_pow f (ring_sub f X2 Z2) 2) =
     ring_pow f (ring_sub f (ring_pow f X2 2) (ring_pow f Z2 2)) 2 /\
     ring_mul f
     (ring_sub f (ring_pow f (ring_add f X2 Z2) 2)
     (ring_pow f (ring_sub f X2 Z2) 2))
     (ring_add f (ring_pow f (ring_sub f X2 Z2) 2)
     (ring_mul f a24
     (ring_sub f (ring_pow f (ring_add f X2 Z2) 2)
     (ring_pow f (ring_sub f X2 Z2) 2)))) =
     ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f X2 Z2))
     (ring_add f (ring_pow f X2 2)
     (ring_add f (ring_mul f a (ring_mul f X2 Z2)) (ring_pow f Z2 2)))) /\
    ring_pow f
    (ring_add f (ring_mul f (ring_sub f X3 Z3) (ring_add f X2 Z2))
    (ring_mul f (ring_add f X3 Z3) (ring_sub f X2 Z2)))
    2 =
    ring_mul f (ring_mul f (ring_of_num f 4) (ring_1 f))
    (ring_pow f (ring_sub f (ring_mul f X2 X3) (ring_mul f Z2 Z3)) 2) /\
    ring_mul f X1
    (ring_pow f
     (ring_sub f (ring_mul f (ring_sub f X3 Z3) (ring_add f X2 Z2))
     (ring_mul f (ring_add f X3 Z3) (ring_sub f X2 Z2)))
    2) =
    ring_mul f (ring_mul f (ring_of_num f 4) X1)
    (ring_pow f (ring_sub f (ring_mul f X2 Z3) (ring_mul f X3 Z2)) 2) [sufficient4] by FIELD_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, sufficient5;
    (ring_mul f (ring_pow f (ring_add f X2 Z2) 2)
     (ring_pow f (ring_sub f X2 Z2) 2),
     ring_mul f
     (ring_sub f (ring_pow f (ring_add f X2 Z2) 2)
     (ring_pow f (ring_sub f X2 Z2) 2))
     (ring_add f (ring_pow f (ring_sub f X2 Z2) 2)
     (ring_mul f a24
     (ring_sub f (ring_pow f (ring_add f X2 Z2) 2)
     (ring_pow f (ring_sub f X2 Z2) 2))))),
    ring_pow f
    (ring_add f (ring_mul f (ring_sub f X3 Z3) (ring_add f X2 Z2))
    (ring_mul f (ring_add f X3 Z3) (ring_sub f X2 Z2)))
    2,
    ring_mul f X1
    (ring_pow f
     (ring_sub f (ring_mul f (ring_sub f X3 Z3) (ring_add f X2 Z2))
     (ring_mul f (ring_add f X3 Z3) (ring_sub f X2 Z2)))
    2) =
    (ring_pow f (ring_sub f (ring_pow f X2 2) (ring_pow f Z2 2)) 2,
     ring_mul f (ring_mul f (ring_of_num f 4) (ring_mul f X2 Z2))
     (ring_add f (ring_pow f X2 2)
     (ring_add f (ring_mul f a (ring_mul f X2 Z2)) (ring_pow f Z2 2)))),
    ring_mul f (ring_mul f (ring_of_num f 4) (ring_1 f))
    (ring_pow f (ring_sub f (ring_mul f X2 X3) (ring_mul f Z2 Z3)) 2),
    ring_mul f (ring_mul f (ring_of_num f 4) X1)
    (ring_pow f (ring_sub f (ring_mul f X2 Z3) (ring_mul f X3 Z2)) 2) [sufficient3] by REWRITE_TAC [PAIR_EQ], sufficient4;
  qed by CONV_TAC (TOP_DEPTH_CONV let_CONV), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, sufficient3;
  forall (f :(A)ring) a b a24 X1 X2 Z2 X3 Z3.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) divides 2) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      a24 IN ring_carrier (f :(A)ring) /\
      X1 IN ring_carrier (f :(A)ring) /\
      X2 IN ring_carrier (f :(A)ring) /\
      Z2 IN ring_carrier (f :(A)ring) /\
      X3 IN ring_carrier (f :(A)ring) /\
      Z3 IN ring_carrier (f :(A)ring) /\
      ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 4) a24 =
      ring_add (f :(A)ring) a (ring_of_num (f :(A)ring) 2)
      ==> mladd_1987_m ((f :(A)ring),a,b) a24 X1 (X2,Z2) (X3,Z3) =
          montgomery_xzdouble ((f :(A)ring),a,b) (X2,Z2),
          montgomery_xzdiffadd ((f :(A)ring),a,b)
          (X1,ring_1 (f :(A)ring))
          (X2,Z2)
          (X3,Z3) [sufficient] by REWRITE_TAC [mladd_1987_m; montgomery_xzdouble; montgomery_xzdiffadd], sufficient2;
qed by REWRITE_TAC [FIELD_CHAR_NOT2], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Recovering y coordinate within the projective representation.             *)
(*                                                                           *)
(* Source: Okeya and Sakurai [2001] "Efficient Elliptic Curve...", Alg. 1.   *)
(* ------------------------------------------------------------------------- *)

let okeya_sakurai_1 = new_definition
 `okeya_sakurai_1 (f:A ring,a:A,b:A) (x,y) (X1,Z1) (X2,Z2) =
        let a2 = ring_add f a a
        and b2 = ring_add f b b in
        let t1 = ring_mul f x Z1 in
        let t2 = ring_add f X1 t1 in
        let t3 = ring_sub f X1 t1 in
        let t3 = ring_mul f t3 t3 in
        let t3 = ring_mul f t3 X2 in
        let t1 = ring_mul f a2 Z1 in
        let t2 = ring_add f t2 t1 in
        let t4 = ring_mul f x X1 in
        let t4 = ring_add f t4 Z1 in
        let t2 = ring_mul f t2 t4 in
        let t1 = ring_mul f t1 Z1 in
        let t2 = ring_sub f t2 t1 in
        let t2 = ring_mul f t2 Z2 in
        let y' = ring_sub f t2 t3 in
        let t1 = ring_mul f b2 y in
        let t1 = ring_mul f t1 Z1 in
        let t1 = ring_mul f t1 Z2 in
        let x' = ring_mul f t1 X1 in
        let z' = ring_mul f t1 Z1 in
        (x',y',z')`;;

(*** Note the overarching assumption that the initial point is non-trivial
 *** and has nonzero y coordinate, although we do handle degeneracy in the
 *** result point.
 ***)

let OKEYA_SAKURAI_1 = Miz3_inline.prove
 (`!f (a:A) b x y p X1 Z1 X2 Z2.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        montgomery_curve (f,a,b) (SOME(x,y)) /\ ~(y = ring_0 f) /\
        montgomery_curve (f,a,b) p /\
        montgomery_xz f p (X1,Z1) /\
        montgomery_xz f (montgomery_add(f,a,b) (SOME(x,y)) p) (X2,Z2)
        ==> let x',y',z' = okeya_sakurai_1 (f,a,b) (x,y) (X1,Z1) (X2,Z2) in
            p = if z' = ring_0 f then
                 (if Z1 = ring_0 f then NONE else SOME(x,ring_neg f y))
                else SOME(ring_div f x' z',ring_div f y' z')`,
  ("@binding:EC/formulary_xzprojective.ml:93:4:OKEYA_SAKURAI_1:0", {miz|!f (a :A) b x y p X1 Z1 X2 Z2.
    field f /\
    ~(ring_char f = 2) /\
    (a :A) IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
    montgomery_curve (f,(a :A),b) (SOME (x,y)) /\
    ~(y = ring_0 f) /\
    montgomery_curve (f,(a :A),b) p /\
    montgomery_xz f p (X1,Z1) /\
    montgomery_xz f (montgomery_add (f,(a :A),b) (SOME (x,y)) p)
    (X2,Z2)
    ==> (let x',y',z' =
             okeya_sakurai_1 (f,(a :A),b) (x,y) (X1,Z1) (X2,Z2) in
         p =
         (if z' = ring_0 f
          then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
          else SOME (ring_div f x' z',ring_div f y' z'))) [1]
proof
  let f be (A)ring;
  let a b x y be A;
  !Z2 X2 X1 Z1.
      field f /\
      ~num_divides (ring_char f) 2 /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      ~(b = ring_0 f) /\
      (x IN ring_carrier f /\
       y IN ring_carrier f /\
       ring_mul f b (ring_pow f y 2) =
       ring_add f (ring_pow f x 3)
       (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
      ~(y = ring_0 f) /\
      (X1 IN ring_carrier f /\
       Z1 IN ring_carrier f /\
       ~(X1 = ring_0 f) /\
       Z1 = ring_0 f) /\
      montgomery_xz f (montgomery_add (f,a,b) (SOME (x,y)) NONE)
      (X2,Z2)
      ==> (let x',y',z' =
               (let a2 = ring_add f a a
                and b2 = ring_add f b b in
                let t1 = ring_mul f x Z1 in
                let t2 = ring_add f X1 t1 in
                let t3 = ring_sub f X1 t1 in
                let t3 = ring_mul f t3 t3 in
                let t3 = ring_mul f t3 X2 in
                let t1 = ring_mul f a2 Z1 in
                let t2 = ring_add f t2 t1 in
                let t4 = ring_mul f x X1 in
                let t4 = ring_add f t4 Z1 in
                let t2 = ring_mul f t2 t4 in
                let t1 = ring_mul f t1 Z1 in
                let t2 = ring_sub f t2 t1 in
                let t2 = ring_mul f t2 Z2 in
                let y' = ring_sub f t2 t3 in
                let t1 = ring_mul f b2 y in
                let t1 = ring_mul f t1 Z1 in
                let t1 = ring_mul f t1 Z2 in
                let x' = ring_mul f t1 X1 in
                let z' = ring_mul f t1 Z1 in x',y',z') in
           NONE =
           (if z' = ring_0 f
            then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
            else SOME (ring_div f x' z',ring_div f y' z'))) [2]
  proof
    let Z2 X2 X1 Z1 be A;
    Z1 = ring_0 f
    ==> ~(X1 = ring_0 f)
    ==> Z1 IN ring_carrier f
    ==> X1 IN ring_carrier f
    ==> ~(y = ring_0 f)
    ==> ring_mul f b (ring_pow f y 2) =
    ring_add f (ring_pow f x 3)
    (ring_add f (ring_mul f a (ring_pow f x 2)) x)
    ==> y IN ring_carrier f
    ==> x IN ring_carrier f
    ==> ~(b = ring_0 f)
    ==> b IN ring_carrier f
    ==> a IN ring_carrier f
    ==> ~num_divides (ring_char f) 2
    ==> field f
    ==> montgomery_xz f (montgomery_add (f,a,b) (SOME (x,y)) NONE) (X2,Z2)
    ==> (let x',y',z' =
    (let a2 = ring_add f a a
    and b2 = ring_add f b b in
    let t1 = ring_mul f x Z1 in
    let t2 = ring_add f X1 t1 in
    let t3 = ring_sub f X1 t1 in
    let t3 = ring_mul f t3 t3 in
    let t3 = ring_mul f t3 X2 in
    let t1 = ring_mul f a2 Z1 in
    let t2 = ring_add f t2 t1 in
    let t4 = ring_mul f x X1 in
    let t4 = ring_add f t4 Z1 in
    let t2 = ring_mul f t2 t4 in
    let t1 = ring_mul f t1 Z1 in
    let t2 = ring_sub f t2 t1 in
    let t2 = ring_mul f t2 Z2 in
    let y' = ring_sub f t2 t3 in
    let t1 = ring_mul f b2 y in
    let t1 = ring_mul f t1 Z1 in
    let t1 = ring_mul f t1 Z2 in
    let x' = ring_mul f t1 X1 in let z' = ring_mul f t1 Z1 in x',y',z') in
    NONE =
    (if z' = ring_0 f
     then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
     else SOME (ring_div f x' z',ring_div f y' z'))) [3]
    proof
      assume Z1 = ring_0 f [4];
      assume ~(X1 = ring_0 f) [5];
      assume Z1 IN ring_carrier f [6];
      assume X1 IN ring_carrier f [7];
      assume ~(y = ring_0 f) [8];
      assume ring_mul f b (ring_pow f y 2) =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a (ring_pow f x 2)) x) [9];
      assume y IN ring_carrier f [10];
      assume x IN ring_carrier f [11];
      assume ~(b = ring_0 f) [12];
      assume b IN ring_carrier f [13];
      assume a IN ring_carrier f [14];
      assume ~num_divides (ring_char f) 2 [15];
      assume field f [16];
      Z2 = ring_0 f
      ==> ~(X2 = ring_0 f)
      ==> Z2 IN ring_carrier f
      ==> X2 IN ring_carrier f
      ==> NONE =
          (if ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
              Z2)
              Z1 =
              ring_0 f
           then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
           else SOME
                (ring_div f
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 X1)
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 Z1),
                 ring_div f
                 (ring_sub f
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f
                     (ring_add f (ring_add f X1 (ring_mul f x Z1))
                     (ring_mul f (ring_add f a a) Z1))
                    (ring_add f (ring_mul f x X1) Z1))
                   (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
                  Z2)
                 (ring_mul f
                  (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                  (ring_sub f X1 (ring_mul f x Z1)))
                 X2))
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 Z1))) [17]
      proof
        assume Z2 = ring_0 f [18];
        assume ~(X2 = ring_0 f) [19];
        assume Z2 IN ring_carrier f [20];
        assume X2 IN ring_carrier f [21];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [RING_MUL_LZERO; RING_MUL_RZERO; RING_0; RING_ADD; RING_MUL]),16,15,14,13,12,11,10,9,8,7,6,5,4,21,20,19,18;
      !p1.
          ring_div f X2 Z2 = p1
          ==> ~(Z2 = ring_0 f)
          ==> Z2 IN ring_carrier f
          ==> X2 IN ring_carrier f
          ==> NONE =
              (if ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                  Z1 =
                  ring_0 f
               then if Z1 = ring_0 f
                    then NONE
                    else SOME (x,ring_neg f y)
               else SOME
                    (ring_div f
                     (ring_mul f
                      (ring_mul f
                       (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                      Z2)
                     X1)
                     (ring_mul f
                      (ring_mul f
                       (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                      Z2)
                     Z1),
                     ring_div f
                     (ring_sub f
                      (ring_mul f
                       (ring_sub f
                        (ring_mul f
                         (ring_add f (ring_add f X1 (ring_mul f x Z1))
                         (ring_mul f (ring_add f a a) Z1))
                        (ring_add f (ring_mul f x X1) Z1))
                       (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
                      Z2)
                     (ring_mul f
                      (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                      (ring_sub f X1 (ring_mul f x Z1)))
                     X2))
                     (ring_mul f
                      (ring_mul f
                       (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                      Z2)
                     Z1))) [22]
      proof
        let p1 be A;
        assume ring_div f X2 Z2 = p1 [23];
        assume ~(Z2 = ring_0 f) [24];
        assume Z2 IN ring_carrier f [25];
        assume X2 IN ring_carrier f [26];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [RING_MUL_LZERO; RING_MUL_RZERO; RING_0; RING_ADD; RING_MUL]),16,15,14,13,12,11,10,9,8,7,6,5,4,26,25,24,23;
      (X2 IN ring_carrier f /\
       Z2 IN ring_carrier f /\
       ~(X2 = ring_0 f) /\
       Z2 = ring_0 f
       ==> NONE =
           (if ring_mul f
               (ring_mul f
                (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
               Z2)
               Z1 =
               ring_0 f
            then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
            else SOME
                 (ring_div f
                  (ring_mul f
                   (ring_mul f
                    (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                   Z2)
                  X1)
                  (ring_mul f
                   (ring_mul f
                    (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                   Z2)
                  Z1),
                  ring_div f
                  (ring_sub f
                   (ring_mul f
                    (ring_sub f
                     (ring_mul f
                      (ring_add f (ring_add f X1 (ring_mul f x Z1))
                      (ring_mul f (ring_add f a a) Z1))
                     (ring_add f (ring_mul f x X1) Z1))
                    (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
                   Z2)
                  (ring_mul f
                   (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                   (ring_sub f X1 (ring_mul f x Z1)))
                  X2))
                  (ring_mul f
                   (ring_mul f
                    (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                   Z2)
                  Z1)))) /\
      (!p1.
           X2 IN ring_carrier f /\
           Z2 IN ring_carrier f /\
           ~(Z2 = ring_0 f) /\
           ring_div f X2 Z2 = p1
           ==> NONE =
               (if ring_mul f
                   (ring_mul f
                    (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                   Z2)
                   Z1 =
                   ring_0 f
                then if Z1 = ring_0 f
                     then NONE
                     else SOME (x,ring_neg f y)
                else SOME
                     (ring_div f
                      (ring_mul f
                       (ring_mul f
                        (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                       Z2)
                      X1)
                      (ring_mul f
                       (ring_mul f
                        (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                       Z2)
                      Z1),
                      ring_div f
                      (ring_sub f
                       (ring_mul f
                        (ring_sub f
                         (ring_mul f
                          (ring_add f (ring_add f X1 (ring_mul f x Z1))
                          (ring_mul f (ring_add f a a) Z1))
                         (ring_add f (ring_mul f x X1) Z1))
                        (ring_mul f (ring_mul f (ring_add f a a) Z1)
                        Z1))
                       Z2)
                      (ring_mul f
                       (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                       (ring_sub f X1 (ring_mul f x Z1)))
                      X2))
                      (ring_mul f
                       (ring_mul f
                        (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                       Z2)
                      Z1)))) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),16,15,14,13,12,11,10,9,8,7,6,5,4,17,22;
      !q.
          montgomery_xz f q (X2,Z2)
          ==> NONE =
              (if ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                  Z1 =
                  ring_0 f
               then if Z1 = ring_0 f
                    then NONE
                    else SOME (x,ring_neg f y)
               else SOME
                    (ring_div f
                     (ring_mul f
                      (ring_mul f
                       (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                      Z2)
                     X1)
                     (ring_mul f
                      (ring_mul f
                       (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                      Z2)
                     Z1),
                     ring_div f
                     (ring_sub f
                      (ring_mul f
                       (ring_sub f
                        (ring_mul f
                         (ring_add f (ring_add f X1 (ring_mul f x Z1))
                         (ring_mul f (ring_add f a a) Z1))
                        (ring_add f (ring_mul f x X1) Z1))
                       (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
                      Z2)
                     (ring_mul f
                      (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                      (ring_sub f X1 (ring_mul f x Z1)))
                     X2))
                     (ring_mul f
                      (ring_mul f
                       (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                      Z2)
                     Z1))) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM; montgomery_xz]),16,15,14,13,12,11,10,9,8,7,6,5,4,27;
      montgomery_xz f (montgomery_add (f,a,b) (SOME (x,y)) NONE)
      (X2,Z2)
      ==> NONE =
          (if ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
              Z2)
              Z1 =
              ring_0 f
           then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
           else SOME
                (ring_div f
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 X1)
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 Z1),
                 ring_div f
                 (ring_sub f
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f
                     (ring_add f (ring_add f X1 (ring_mul f x Z1))
                     (ring_mul f (ring_add f a a) Z1))
                    (ring_add f (ring_mul f x X1) Z1))
                   (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
                  Z2)
                 (ring_mul f
                  (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                  (ring_sub f X1 (ring_mul f x Z1)))
                 X2))
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 Z1))) [29] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "montgomery_add (f,a:A,b) (SOME(x,y)) NONE"),
    (parse_term "q:(A#A)option"))),16,15,14,13,12,11,10,9,8,7,6,5,4,28;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (TOP_DEPTH_CONV let_CONV)),16,15,14,13,12,11,10,9,8,7,6,5,4,29;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),3;
  !X1 Z1 X2 Z2.
      field f /\
      ~num_divides (ring_char f) 2 /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      ~(b = ring_0 f) /\
      (x IN ring_carrier f /\
       y IN ring_carrier f /\
       ring_mul f b (ring_pow f y 2) =
       ring_add f (ring_pow f x 3)
       (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
      ~(y = ring_0 f) /\
      (X1 IN ring_carrier f /\
       Z1 IN ring_carrier f /\
       ~(X1 = ring_0 f) /\
       Z1 = ring_0 f) /\
      montgomery_xz f (montgomery_add (f,a,b) (SOME (x,y)) NONE)
      (X2,Z2)
      ==> (let x',y',z' =
               (let a2 = ring_add f a a
                and b2 = ring_add f b b in
                let t1 = ring_mul f x Z1 in
                let t2 = ring_add f X1 t1 in
                let t3 = ring_sub f X1 t1 in
                let t3 = ring_mul f t3 t3 in
                let t3 = ring_mul f t3 X2 in
                let t1 = ring_mul f a2 Z1 in
                let t2 = ring_add f t2 t1 in
                let t4 = ring_mul f x X1 in
                let t4 = ring_add f t4 Z1 in
                let t2 = ring_mul f t2 t4 in
                let t1 = ring_mul f t1 Z1 in
                let t2 = ring_sub f t2 t1 in
                let t2 = ring_mul f t2 Z2 in
                let y' = ring_sub f t2 t3 in
                let t1 = ring_mul f b2 y in
                let t1 = ring_mul f t1 Z1 in
                let t1 = ring_mul f t1 Z2 in
                let x' = ring_mul f t1 X1 in
                let z' = ring_mul f t1 Z1 in x',y',z') in
           NONE =
           (if z' = ring_0 f
            then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
            else SOME (ring_div f x' z',ring_div f y' z'))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !x1 y1 Z2 X2 X1 Z1.
      field f /\
      ~num_divides (ring_char f) 2 /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      ~(b = ring_0 f) /\
      (x IN ring_carrier f /\
       y IN ring_carrier f /\
       ring_mul f b (ring_pow f y 2) =
       ring_add f (ring_pow f x 3)
       (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
      ~(y = ring_0 f) /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_mul f b (ring_pow f y1 2) =
       ring_add f (ring_pow f x1 3)
       (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)) /\
      (X1 IN ring_carrier f /\
       Z1 IN ring_carrier f /\
       ~(Z1 = ring_0 f) /\
       ring_div f X1 Z1 = x1) /\
      montgomery_xz f
      (montgomery_add (f,a,b) (SOME (x,y)) (SOME (x1,y1)))
      (X2,Z2)
      ==> (let x',y',z' =
               (let a2 = ring_add f a a
                and b2 = ring_add f b b in
                let t1 = ring_mul f x Z1 in
                let t2 = ring_add f X1 t1 in
                let t3 = ring_sub f X1 t1 in
                let t3 = ring_mul f t3 t3 in
                let t3 = ring_mul f t3 X2 in
                let t1 = ring_mul f a2 Z1 in
                let t2 = ring_add f t2 t1 in
                let t4 = ring_mul f x X1 in
                let t4 = ring_add f t4 Z1 in
                let t2 = ring_mul f t2 t4 in
                let t1 = ring_mul f t1 Z1 in
                let t2 = ring_sub f t2 t1 in
                let t2 = ring_mul f t2 Z2 in
                let y' = ring_sub f t2 t3 in
                let t1 = ring_mul f b2 y in
                let t1 = ring_mul f t1 Z1 in
                let t1 = ring_mul f t1 Z2 in
                let x' = ring_mul f t1 X1 in
                let z' = ring_mul f t1 Z1 in x',y',z') in
           SOME (x1,y1) =
           (if z' = ring_0 f
            then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
            else SOME (ring_div f x' z',ring_div f y' z'))) [31]
  proof
    let x1 y1 Z2 X2 X1 Z1 be A;
    ring_div f X1 Z1 = x1
    ==> ~(Z1 = ring_0 f)
    ==> Z1 IN ring_carrier f
    ==> X1 IN ring_carrier f
    ==> ring_mul f b (ring_pow f y1 2) =
    ring_add f (ring_pow f x1 3)
    (ring_add f (ring_mul f a (ring_pow f x1 2)) x1)
    ==> y1 IN ring_carrier f
    ==> x1 IN ring_carrier f
    ==> ~(y = ring_0 f)
    ==> ring_mul f b (ring_pow f y 2) =
    ring_add f (ring_pow f x 3)
    (ring_add f (ring_mul f a (ring_pow f x 2)) x)
    ==> y IN ring_carrier f
    ==> x IN ring_carrier f
    ==> ~(b = ring_0 f)
    ==> b IN ring_carrier f
    ==> a IN ring_carrier f
    ==> ~num_divides (ring_char f) 2
    ==> field f
    ==> montgomery_xz f (montgomery_add (f,a,b) (SOME (x,y)) (SOME (x1,y1)))
    (X2,Z2)
    ==> (let x',y',z' =
    (let a2 = ring_add f a a
    and b2 = ring_add f b b in
    let t1 = ring_mul f x Z1 in
    let t2 = ring_add f X1 t1 in
    let t3 = ring_sub f X1 t1 in
    let t3 = ring_mul f t3 t3 in
    let t3 = ring_mul f t3 X2 in
    let t1 = ring_mul f a2 Z1 in
    let t2 = ring_add f t2 t1 in
    let t4 = ring_mul f x X1 in
    let t4 = ring_add f t4 Z1 in
    let t2 = ring_mul f t2 t4 in
    let t1 = ring_mul f t1 Z1 in
    let t2 = ring_sub f t2 t1 in
    let t2 = ring_mul f t2 Z2 in
    let y' = ring_sub f t2 t3 in
    let t1 = ring_mul f b2 y in
    let t1 = ring_mul f t1 Z1 in
    let t1 = ring_mul f t1 Z2 in
    let x' = ring_mul f t1 X1 in let z' = ring_mul f t1 Z1 in x',y',z') in
    SOME (x1,y1) =
    (if z' = ring_0 f
     then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
     else SOME (ring_div f x' z',ring_div f y' z'))) [32]
    proof
      assume ring_div f X1 Z1 = x1 [33];
      assume ~(Z1 = ring_0 f) [34];
      assume Z1 IN ring_carrier f [35];
      assume X1 IN ring_carrier f [36];
      assume ring_mul f b (ring_pow f y1 2) =
             ring_add f (ring_pow f x1 3)
             (ring_add f (ring_mul f a (ring_pow f x1 2)) x1) [37];
      assume y1 IN ring_carrier f [38];
      assume x1 IN ring_carrier f [39];
      assume ~(y = ring_0 f) [40];
      assume ring_mul f b (ring_pow f y 2) =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a (ring_pow f x 2)) x) [41];
      assume y IN ring_carrier f [42];
      assume x IN ring_carrier f [43];
      assume ~(b = ring_0 f) [44];
      assume b IN ring_carrier f [45];
      assume a IN ring_carrier f [46];
      assume ~num_divides (ring_char f) 2 [47];
      assume field f [48];
      X2 IN ring_carrier f /\ Z2 IN ring_carrier f
      ==> montgomery_xz f
          (montgomery_add (f,a,b) (SOME (x,y)) (SOME (x1,y1)))
          (X2,Z2)
      ==> SOME (x1,y1) =
          (if ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
              Z2)
              Z1 =
              ring_0 f
           then SOME (x,ring_neg f y)
           else SOME
                (ring_div f
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 X1)
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 Z1),
                 ring_div f
                 (ring_sub f
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f
                     (ring_add f (ring_add f X1 (ring_mul f x Z1))
                     (ring_mul f (ring_add f a a) Z1))
                    (ring_add f (ring_mul f x X1) Z1))
                   (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
                  Z2)
                 (ring_mul f
                  (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                  (ring_sub f X1 (ring_mul f x Z1)))
                 X2))
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 Z1))) [49]
      proof
        assume X2 IN ring_carrier f /\ Z2 IN ring_carrier f [50];
        Z2 IN ring_carrier f
        ==> X2 IN ring_carrier f
        ==> montgomery_xz f
            (montgomery_add (f,a,b) (SOME (x,y)) (SOME (x1,y1)))
            (X2,Z2)
        ==> SOME (x1,y1) =
            (if ring_mul f
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                Z2)
                Z1 =
                ring_0 f
             then SOME (x,ring_neg f y)
             else SOME
                  (ring_div f
                   (ring_mul f
                    (ring_mul f
                     (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                    Z2)
                   X1)
                   (ring_mul f
                    (ring_mul f
                     (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                    Z2)
                   Z1),
                   ring_div f
                   (ring_sub f
                    (ring_mul f
                     (ring_sub f
                      (ring_mul f
                       (ring_add f (ring_add f X1 (ring_mul f x Z1))
                       (ring_mul f (ring_add f a a) Z1))
                      (ring_add f (ring_mul f x X1) Z1))
                     (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
                    Z2)
                   (ring_mul f
                    (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                    (ring_sub f X1 (ring_mul f x Z1)))
                   X2))
                   (ring_mul f
                    (ring_mul f
                     (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                    Z2)
                   Z1))) [51]
        proof
          assume Z2 IN ring_carrier f [52];
          assume X2 IN ring_carrier f [53];
          ~(Z2 = ring_0 f)
          ==> y = y1
          ==> x = x1
          ==> ring_div f X2 Z2 =
              ring_sub f
              (ring_sub f
               (ring_mul f b
               (ring_pow f
                (ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_add f
                  (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
                 (ring_of_num f 1)))
                (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
               2))
              a)
              (ring_mul f (ring_of_num f 2) x1)
          ==> x1 =
              ring_div f
              (ring_mul f
               (ring_mul f
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_of_num f 2) b) y1)
                Z1)
               Z2)
              X1)
              (ring_mul f
               (ring_mul f
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_of_num f 2) b) y1)
                Z1)
               Z2)
              Z1) /\
              y1 =
              ring_div f
              (ring_sub f
               (ring_mul f
                (ring_sub f
                 (ring_mul f
                  (ring_add f (ring_add f X1 (ring_mul f x1 Z1))
                  (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1))
                 (ring_add f (ring_mul f x1 X1) Z1))
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1)
                Z1))
               Z2)
              (ring_mul f
               (ring_mul f (ring_sub f X1 (ring_mul f x1 Z1))
               (ring_sub f X1 (ring_mul f x1 Z1)))
              X2))
              (ring_mul f
               (ring_mul f
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_of_num f 2) b) y1)
                Z1)
               Z2)
              Z1) [54]
          proof
            assume ~(Z2 = ring_0 f) [55];
            assume y = y1 [56];
            assume x = x1 [57];
            !z''''''' z'''''' z''''' z'''' z''' z'' z' z.
                z''''''' IN ring_carrier f
                ==> z'''''' IN ring_carrier f
                ==> z''''' IN ring_carrier f
                ==> z'''' IN ring_carrier f
                ==> z''' IN ring_carrier f
                ==> z'' IN ring_carrier f
                ==> z' IN ring_carrier f
                ==> z IN ring_carrier f
                ==> ~num_divides (ring_char f) 8 [58]
            proof
              let z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
              assume z''''''' IN ring_carrier f [59];
              assume z'''''' IN ring_carrier f [60];
              assume z''''' IN ring_carrier f [61];
              assume z'''' IN ring_carrier f [62];
              assume z''' IN ring_carrier f [63];
              assume z'' IN ring_carrier f [64];
              assume z' IN ring_carrier f [65];
              assume z IN ring_carrier f [66];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),48,47,46,45,43,42,39,38,36,35,53,52,66,65,64,63,62,61,60,59;
            !z''''''' z'''''' z''''' z'''' z''' z'' z' z.
                z''''''' IN ring_carrier f
                ==> z'''''' IN ring_carrier f
                ==> z''''' IN ring_carrier f
                ==> z'''' IN ring_carrier f
                ==> z''' IN ring_carrier f
                ==> z'' IN ring_carrier f
                ==> z' IN ring_carrier f
                ==> z IN ring_carrier f
                ==> ~num_divides (ring_char f) 4 [67]
            proof
              let z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
              assume z''''''' IN ring_carrier f [68];
              assume z'''''' IN ring_carrier f [69];
              assume z''''' IN ring_carrier f [70];
              assume z'''' IN ring_carrier f [71];
              assume z''' IN ring_carrier f [72];
              assume z'' IN ring_carrier f [73];
              assume z' IN ring_carrier f [74];
              assume z IN ring_carrier f [75];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),48,47,46,45,43,42,39,38,36,35,53,52,75,74,73,72,71,70,69,68;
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
                ==> ~num_divides (ring_char f) 16 [76]
            proof
              let z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
              assume z'''''''' IN ring_carrier f [77];
              assume z''''''' IN ring_carrier f [78];
              assume z'''''' IN ring_carrier f [79];
              assume z''''' IN ring_carrier f [80];
              assume z'''' IN ring_carrier f [81];
              assume z''' IN ring_carrier f [82];
              assume z'' IN ring_carrier f [83];
              assume z' IN ring_carrier f [84];
              assume z IN ring_carrier f [85];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),48,47,46,45,43,42,39,38,36,35,53,52,85,84,83,82,81,80,79,78,77;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (FIELD_TAC),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,57,56,55,58,67,76;
          Z2 = ring_0 f
          ==> ~(y = y1)
          ==> x = x1
          ==> ~(X2 = ring_0 f)
          ==> y1 = ring_neg f y [86]
          proof
            assume Z2 = ring_0 f [87];
            assume ~(y = y1) [88];
            assume x = x1 [89];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,89,88,87;
          ~(Z2 = ring_0 f)
          ==> ~(x = x1)
          ==> ring_div f X2 Z2 =
              ring_sub f
              (ring_sub f
               (ring_mul f b
               (ring_pow f
                (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
               2))
              a)
              (ring_add f x x1)
          ==> x1 =
              ring_div f
              (ring_mul f
               (ring_mul f
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                Z1)
               Z2)
              X1)
              (ring_mul f
               (ring_mul f
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                Z1)
               Z2)
              Z1) /\
              y1 =
              ring_div f
              (ring_sub f
               (ring_mul f
                (ring_sub f
                 (ring_mul f
                  (ring_add f (ring_add f X1 (ring_mul f x Z1))
                  (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1))
                 (ring_add f (ring_mul f x X1) Z1))
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1)
                Z1))
               Z2)
              (ring_mul f
               (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
               (ring_sub f X1 (ring_mul f x Z1)))
              X2))
              (ring_mul f
               (ring_mul f
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                Z1)
               Z2)
              Z1) [90]
          proof
            assume ~(Z2 = ring_0 f) [91];
            assume ~(x = x1) [92];
            ~(ring_of_num f 2 = ring_0 f) [93]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,92,91;
            ~(ring_of_num f 2 = ring_0 f)
            ==> ring_div f X2 Z2 =
                ring_sub f
                (ring_sub f
                 (ring_mul f b
                 (ring_pow f
                  (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
                 2))
                a)
                (ring_add f x x1)
            ==> x1 =
                ring_div f
                (ring_mul f
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                  Z1)
                 Z2)
                X1)
                (ring_mul f
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                  Z1)
                 Z2)
                Z1) /\
                y1 =
                ring_div f
                (ring_sub f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f
                    (ring_add f (ring_add f X1 (ring_mul f x Z1))
                    (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1))
                   (ring_add f (ring_mul f x X1) Z1))
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1)
                  Z1))
                 Z2)
                (ring_mul f
                 (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                 (ring_sub f X1 (ring_mul f x Z1)))
                X2))
                (ring_mul f
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                  Z1)
                 Z2)
                Z1) [94]
            proof
              assume ~(ring_of_num f 2 = ring_0 f) [95];
              ring_mul f x1
              (ring_mul f
               (ring_mul f
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                Z1)
               Z2)
              Z1) =
              ring_mul f
              (ring_mul f
               (ring_mul f
                (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
               Z1)
              Z2)
              X1 [96]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,92,91,95;
              ~(ring_sub f x1 x = ring_0 f) [97]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,92,91,95;
              ~(ring_sub f x1 x = ring_0 f)
              ==> ring_mul f y1
                  (ring_mul f
                   (ring_mul f
                    (ring_mul f
                     (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                    Z1)
                   Z2)
                  Z1) =
                  ring_sub f
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f
                     (ring_add f (ring_add f X1 (ring_mul f x Z1))
                     (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1))
                    (ring_add f (ring_mul f x X1) Z1))
                   (ring_mul f
                    (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1)
                   Z1))
                  Z2)
                  (ring_mul f
                   (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                   (ring_sub f X1 (ring_mul f x Z1)))
                  (ring_mul f
                   (ring_sub f
                    (ring_sub f
                     (ring_mul f b
                     (ring_div f (ring_pow f (ring_sub f y1 y) 2)
                     (ring_pow f (ring_sub f x1 x) 2)))
                    a)
                   (ring_add f x x1))
                  Z2)) [98]
              proof
                assume ~(ring_sub f x1 x = ring_0 f) [99];
                ring_mul f
                (ring_mul f y1
                (ring_mul f
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                  Z1)
                 Z2)
                Z1))
                (ring_pow f (ring_sub f x1 x) 2) =
                ring_sub f
                (ring_mul f
                 (ring_mul f
                  (ring_sub f
                   (ring_mul f
                    (ring_add f (ring_add f X1 (ring_mul f x Z1))
                    (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1))
                   (ring_add f (ring_mul f x X1) Z1))
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1)
                  Z1))
                 Z2)
                (ring_pow f (ring_sub f x1 x) 2))
                (ring_mul f
                 (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                 (ring_sub f X1 (ring_mul f x Z1)))
                (ring_mul f
                 (ring_sub f
                  (ring_sub f
                   (ring_mul f b (ring_pow f (ring_sub f y1 y) 2))
                  (ring_mul f a (ring_pow f (ring_sub f x1 x) 2)))
                 (ring_mul f (ring_add f x x1)
                 (ring_pow f (ring_sub f x1 x) 2)))
                Z2)) [100]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,92,91,95,99;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RING_PULL_DIV_TAC),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,92,91,95,99,100;
              ring_mul f y1
              (ring_mul f
               (ring_mul f
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                Z1)
               Z2)
              Z1) =
              ring_sub f
              (ring_mul f
               (ring_sub f
                (ring_mul f
                 (ring_add f (ring_add f X1 (ring_mul f x Z1))
                 (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1))
                (ring_add f (ring_mul f x X1) Z1))
               (ring_mul f
                (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1)
               Z1))
              Z2)
              (ring_mul f
               (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
               (ring_sub f X1 (ring_mul f x Z1)))
              (ring_mul f
               (ring_sub f
                (ring_sub f
                 (ring_mul f b
                 (ring_div f (ring_pow f (ring_sub f y1 y) 2)
                 (ring_pow f (ring_sub f x1 x) 2)))
                a)
               (ring_add f x x1))
              Z2)) [101]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(ring_sub f x1 x:A = ring_0 f)") ASSUME_TAC),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,92,91,95,97,98;
              ring_mul f x1
              (ring_mul f
               (ring_mul f
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                Z1)
               Z2)
              Z1) =
              ring_mul f
              (ring_mul f
               (ring_mul f
                (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
               Z1)
              Z2)
              X1 /\
              ring_mul f y1
              (ring_mul f
               (ring_mul f
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                Z1)
               Z2)
              Z1) =
              ring_sub f
              (ring_mul f
               (ring_sub f
                (ring_mul f
                 (ring_add f (ring_add f X1 (ring_mul f x Z1))
                 (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1))
                (ring_add f (ring_mul f x X1) Z1))
               (ring_mul f
                (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1)
               Z1))
              Z2)
              (ring_mul f
               (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
               (ring_sub f X1 (ring_mul f x Z1)))
              (ring_mul f
               (ring_sub f
                (ring_sub f
                 (ring_mul f b
                 (ring_div f (ring_pow f (ring_sub f y1 y) 2)
                 (ring_pow f (ring_sub f x1 x) 2)))
                a)
               (ring_add f x x1))
              Z2)) [102]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,92,91,95,96,101;
              X2 =
              ring_mul f
              (ring_sub f
               (ring_sub f
                (ring_mul f b
                (ring_div f (ring_pow f (ring_sub f y1 y) 2)
                (ring_pow f (ring_sub f x1 x) 2)))
               a)
              (ring_add f x x1))
              Z2
              ==> ring_mul f x1
                  (ring_mul f
                   (ring_mul f
                    (ring_mul f
                     (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                    Z1)
                   Z2)
                  Z1) =
                  ring_mul f
                  (ring_mul f
                   (ring_mul f
                    (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                   Z1)
                  Z2)
                  X1 /\
                  ring_mul f y1
                  (ring_mul f
                   (ring_mul f
                    (ring_mul f
                     (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                    Z1)
                   Z2)
                  Z1) =
                  ring_sub f
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f
                     (ring_add f (ring_add f X1 (ring_mul f x Z1))
                     (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1))
                    (ring_add f (ring_mul f x X1) Z1))
                   (ring_mul f
                    (ring_mul f (ring_mul f (ring_of_num f 2) a) Z1)
                   Z1))
                  Z2)
                  (ring_mul f
                   (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                   (ring_sub f X1 (ring_mul f x Z1)))
                  X2) [103]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,92,91,95,102;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RING_PULL_DIV_TAC),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,92,91,95,103;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(ring_of_num f 2:A = ring_0 f)") ASSUME_TAC),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,92,91,93,94;
          montgomery_xz f
          (if x = x1
           then if y = y1 /\ ~(y = ring_0 f)
                then SOME
                     (ring_sub f
                      (ring_sub f
                       (ring_mul f b
                       (ring_pow f
                        (ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x 2))
                         (ring_add f
                          (ring_mul f (ring_of_num f 2)
                          (ring_mul f a x))
                         (ring_of_num f 1)))
                        (ring_mul f (ring_of_num f 2) (ring_mul f b y)))
                       2))
                      a)
                      (ring_mul f (ring_of_num f 2) x),
                      ring_sub f
                      (ring_mul f
                       (ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f x 2))
                        (ring_add f
                         (ring_mul f (ring_of_num f 2)
                         (ring_mul f a x))
                        (ring_of_num f 1)))
                       (ring_mul f (ring_of_num f 2) (ring_mul f b y)))
                      (ring_sub f x
                      (ring_sub f
                       (ring_sub f
                        (ring_mul f b
                        (ring_pow f
                         (ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x 2))
                          (ring_add f
                           (ring_mul f (ring_of_num f 2)
                           (ring_mul f a x))
                          (ring_of_num f 1)))
                         (ring_mul f (ring_of_num f 2)
                         (ring_mul f b y)))
                        2))
                       a)
                      (ring_mul f (ring_of_num f 2) x))))
                      y)
                else NONE
           else SOME
                (ring_sub f
                 (ring_sub f
                  (ring_mul f b
                  (ring_pow f
                   (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
                  2))
                 a)
                 (ring_add f x x1),
                 ring_sub f
                 (ring_mul f
                  (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
                 (ring_sub f x
                 (ring_sub f
                  (ring_sub f
                   (ring_mul f b
                   (ring_pow f
                    (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
                   2))
                  a)
                 (ring_add f x x1))))
                 y))
          (X2,Z2)
          ==> SOME (x1,y1) =
              (if Z2 = ring_0 f
               then SOME (x,ring_neg f y)
               else SOME
                    (ring_div f
                     (ring_mul f
                      (ring_mul f
                       (ring_mul f
                        (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                       Z1)
                      Z2)
                     X1)
                     (ring_mul f
                      (ring_mul f
                       (ring_mul f
                        (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                       Z1)
                      Z2)
                     Z1),
                     ring_div f
                     (ring_sub f
                      (ring_mul f
                       (ring_sub f
                        (ring_mul f
                         (ring_add f (ring_add f X1 (ring_mul f x Z1))
                         (ring_mul f (ring_mul f (ring_of_num f 2) a)
                         Z1))
                        (ring_add f (ring_mul f x X1) Z1))
                       (ring_mul f
                        (ring_mul f (ring_mul f (ring_of_num f 2) a)
                        Z1)
                       Z1))
                      Z2)
                     (ring_mul f
                      (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                      (ring_sub f X1 (ring_mul f x Z1)))
                     X2))
                     (ring_mul f
                      (ring_mul f
                       (ring_mul f
                        (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                       Z1)
                      Z2)
                     Z1))) [104]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT
  (then_ COND_CASES_TAC
     (ASM_REWRITE_TAC [montgomery_xz; option_DISTINCT; option_INJ; PAIR_EQ]))),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,54,86,90;
          montgomery_xz f
          (montgomery_add (f,a,b) (SOME (x,y)) (SOME (x1,y1)))
          (X2,Z2)
          ==> SOME (x1,y1) =
              (if Z2 = ring_0 f
               then SOME (x,ring_neg f y)
               else SOME
                    (ring_div f
                     (ring_mul f
                      (ring_mul f
                       (ring_mul f
                        (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                       Z1)
                      Z2)
                     X1)
                     (ring_mul f
                      (ring_mul f
                       (ring_mul f
                        (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                       Z1)
                      Z2)
                     Z1),
                     ring_div f
                     (ring_sub f
                      (ring_mul f
                       (ring_sub f
                        (ring_mul f
                         (ring_add f (ring_add f X1 (ring_mul f x Z1))
                         (ring_mul f (ring_mul f (ring_of_num f 2) a)
                         Z1))
                        (ring_add f (ring_mul f x X1) Z1))
                       (ring_mul f
                        (ring_mul f (ring_mul f (ring_of_num f 2) a)
                        Z1)
                       Z1))
                      Z2)
                     (ring_mul f
                      (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                      (ring_sub f X1 (ring_mul f x Z1)))
                     X2))
                     (ring_mul f
                      (ring_mul f
                       (ring_mul f
                        (ring_mul f (ring_mul f (ring_of_num f 2) b) y)
                       Z1)
                      Z2)
                     Z1))) [105]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [montgomery_add; LET_DEF; LET_END_DEF]),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,104;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM ((o) CONV_TAC (GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 5))
  [FIELD_MUL_EQ_0;
  RING_ADD;
  RING_MUL;
  RING_OF_NUM;
  RING_OF_NUM_EQ_0;
  RING_RULE (parse_term "ring_add f b b:A = ring_mul f (ring_of_num f 2) b")]),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,53,52,105;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,50,51;
      ~(X2 IN ring_carrier f /\ Z2 IN ring_carrier f)
      ==> montgomery_xz f
          (montgomery_add (f,a,b) (SOME (x,y)) (SOME (x1,y1)))
          (X2,Z2)
      ==> SOME (x1,y1) =
          (if ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
              Z2)
              Z1 =
              ring_0 f
           then SOME (x,ring_neg f y)
           else SOME
                (ring_div f
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 X1)
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 Z1),
                 ring_div f
                 (ring_sub f
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f
                     (ring_add f (ring_add f X1 (ring_mul f x Z1))
                     (ring_mul f (ring_add f a a) Z1))
                    (ring_add f (ring_mul f x X1) Z1))
                   (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
                  Z2)
                 (ring_mul f
                  (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                  (ring_sub f X1 (ring_mul f x Z1)))
                 X2))
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 Z1))) [106]
      proof
        assume ~(X2 IN ring_carrier f /\ Z2 IN ring_carrier f) [107];
        ring_mul f
        (ring_mul f (ring_mul f (ring_mul f (ring_add f b b) y1) Z1)
        Z2)
        Z1 =
        ring_0 f
        ==> y = y1
        ==> x = x1
        ==> X2 IN ring_carrier f /\
            Z2 IN ring_carrier f /\
            ~(Z2 = ring_0 f) /\
            ring_div f X2 Z2 =
            ring_sub f
            (ring_sub f
             (ring_mul f b
             (ring_pow f
              (ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_add f
                (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
               (ring_of_num f 1)))
              (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
             2))
            a)
            (ring_mul f (ring_of_num f 2) x1)
        ==> SOME (x1,y1) = SOME (x1,ring_neg f y1) [108]
        proof
          assume ring_mul f
                 (ring_mul f
                  (ring_mul f (ring_mul f (ring_add f b b) y1) Z1)
                 Z2)
                 Z1 =
                 ring_0 f [109];
          assume y = y1 [110];
          assume x = x1 [111];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [CONJ_ASSOC]),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,107,111,110,109;
        ~(ring_mul f
          (ring_mul f (ring_mul f (ring_mul f (ring_add f b b) y1) Z1)
          Z2)
          Z1 =
          ring_0 f)
        ==> y = y1
        ==> x = x1
        ==> X2 IN ring_carrier f /\
            Z2 IN ring_carrier f /\
            ~(Z2 = ring_0 f) /\
            ring_div f X2 Z2 =
            ring_sub f
            (ring_sub f
             (ring_mul f b
             (ring_pow f
              (ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_add f
                (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
               (ring_of_num f 1)))
              (ring_mul f (ring_of_num f 2) (ring_mul f b y1)))
             2))
            a)
            (ring_mul f (ring_of_num f 2) x1)
        ==> SOME (x1,y1) =
            SOME
            (ring_div f
             (ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y1) Z1)
              Z2)
             X1)
             (ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y1) Z1)
              Z2)
             Z1),
             ring_div f
             (ring_sub f
              (ring_mul f
               (ring_sub f
                (ring_mul f
                 (ring_add f (ring_add f X1 (ring_mul f x1 Z1))
                 (ring_mul f (ring_add f a a) Z1))
                (ring_add f (ring_mul f x1 X1) Z1))
               (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
              Z2)
             (ring_mul f
              (ring_mul f (ring_sub f X1 (ring_mul f x1 Z1))
              (ring_sub f X1 (ring_mul f x1 Z1)))
             X2))
             (ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y1) Z1)
              Z2)
             Z1)) [112]
        proof
          assume ~(ring_mul f
                   (ring_mul f
                    (ring_mul f (ring_mul f (ring_add f b b) y1) Z1)
                   Z2)
                   Z1 =
                   ring_0 f) [113];
          assume y = y1 [114];
          assume x = x1 [115];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [CONJ_ASSOC]),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,107,115,114,113;
        ring_mul f
        (ring_mul f (ring_mul f (ring_mul f (ring_add f b b) y) Z1) Z2)
        Z1 =
        ring_0 f
        ==> ~(y = y1)
        ==> x = x1
        ==> X2 IN ring_carrier f /\
            Z2 IN ring_carrier f /\
            ~(X2 = ring_0 f) /\
            Z2 = ring_0 f
        ==> SOME (x1,y1) = SOME (x1,ring_neg f y) [116]
        proof
          assume ring_mul f
                 (ring_mul f
                  (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                 Z2)
                 Z1 =
                 ring_0 f [117];
          assume ~(y = y1) [118];
          assume x = x1 [119];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [CONJ_ASSOC]),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,107,119,118,117;
        ~(ring_mul f
          (ring_mul f (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
          Z2)
          Z1 =
          ring_0 f)
        ==> ~(y = y1)
        ==> x = x1
        ==> X2 IN ring_carrier f /\
            Z2 IN ring_carrier f /\
            ~(X2 = ring_0 f) /\
            Z2 = ring_0 f
        ==> SOME (x1,y1) =
            SOME
            (ring_div f
             (ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
              Z2)
             X1)
             (ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
              Z2)
             Z1),
             ring_div f
             (ring_sub f
              (ring_mul f
               (ring_sub f
                (ring_mul f
                 (ring_add f (ring_add f X1 (ring_mul f x1 Z1))
                 (ring_mul f (ring_add f a a) Z1))
                (ring_add f (ring_mul f x1 X1) Z1))
               (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
              Z2)
             (ring_mul f
              (ring_mul f (ring_sub f X1 (ring_mul f x1 Z1))
              (ring_sub f X1 (ring_mul f x1 Z1)))
             X2))
             (ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
              Z2)
             Z1)) [120]
        proof
          assume ~(ring_mul f
                   (ring_mul f
                    (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                   Z2)
                   Z1 =
                   ring_0 f) [121];
          assume ~(y = y1) [122];
          assume x = x1 [123];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [CONJ_ASSOC]),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,107,123,122,121;
        ring_mul f
        (ring_mul f (ring_mul f (ring_mul f (ring_add f b b) y) Z1) Z2)
        Z1 =
        ring_0 f
        ==> ~(x = x1)
        ==> X2 IN ring_carrier f /\
            Z2 IN ring_carrier f /\
            ~(Z2 = ring_0 f) /\
            ring_div f X2 Z2 =
            ring_sub f
            (ring_sub f
             (ring_mul f b
             (ring_pow f
              (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
             2))
            a)
            (ring_add f x x1)
        ==> SOME (x1,y1) = SOME (x,ring_neg f y) [124]
        proof
          assume ring_mul f
                 (ring_mul f
                  (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                 Z2)
                 Z1 =
                 ring_0 f [125];
          assume ~(x = x1) [126];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [CONJ_ASSOC]),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,107,126,125;
        ~(ring_mul f
          (ring_mul f (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
          Z2)
          Z1 =
          ring_0 f)
        ==> ~(x = x1)
        ==> X2 IN ring_carrier f /\
            Z2 IN ring_carrier f /\
            ~(Z2 = ring_0 f) /\
            ring_div f X2 Z2 =
            ring_sub f
            (ring_sub f
             (ring_mul f b
             (ring_pow f
              (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
             2))
            a)
            (ring_add f x x1)
        ==> SOME (x1,y1) =
            SOME
            (ring_div f
             (ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
              Z2)
             X1)
             (ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
              Z2)
             Z1),
             ring_div f
             (ring_sub f
              (ring_mul f
               (ring_sub f
                (ring_mul f
                 (ring_add f (ring_add f X1 (ring_mul f x Z1))
                 (ring_mul f (ring_add f a a) Z1))
                (ring_add f (ring_mul f x X1) Z1))
               (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
              Z2)
             (ring_mul f
              (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
              (ring_sub f X1 (ring_mul f x Z1)))
             X2))
             (ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
              Z2)
             Z1)) [127]
        proof
          assume ~(ring_mul f
                   (ring_mul f
                    (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                   Z2)
                   Z1 =
                   ring_0 f) [128];
          assume ~(x = x1) [129];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [CONJ_ASSOC]),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,107,129,128;
        montgomery_xz f
        (if x = x1
         then if y = y1
              then SOME
                   (ring_sub f
                    (ring_sub f
                     (ring_mul f b
                     (ring_pow f
                      (ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                       (ring_add f
                        (ring_mul f (ring_of_num f 2) (ring_mul f a x))
                       (ring_of_num f 1)))
                      (ring_mul f (ring_of_num f 2) (ring_mul f b y)))
                     2))
                    a)
                    (ring_mul f (ring_of_num f 2) x),
                    ring_sub f
                    (ring_mul f
                     (ring_div f
                      (ring_add f
                       (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                      (ring_add f
                       (ring_mul f (ring_of_num f 2) (ring_mul f a x))
                      (ring_of_num f 1)))
                     (ring_mul f (ring_of_num f 2) (ring_mul f b y)))
                    (ring_sub f x
                    (ring_sub f
                     (ring_sub f
                      (ring_mul f b
                      (ring_pow f
                       (ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f x 2))
                        (ring_add f
                         (ring_mul f (ring_of_num f 2)
                         (ring_mul f a x))
                        (ring_of_num f 1)))
                       (ring_mul f (ring_of_num f 2) (ring_mul f b y)))
                      2))
                     a)
                    (ring_mul f (ring_of_num f 2) x))))
                    y)
              else NONE
         else SOME
              (ring_sub f
               (ring_sub f
                (ring_mul f b
                (ring_pow f
                 (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
                2))
               a)
               (ring_add f x x1),
               ring_sub f
               (ring_mul f
                (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
               (ring_sub f x
               (ring_sub f
                (ring_sub f
                 (ring_mul f b
                 (ring_pow f
                  (ring_div f (ring_sub f y1 y) (ring_sub f x1 x))
                 2))
                a)
               (ring_add f x x1))))
               y))
        (X2,Z2)
        ==> SOME (x1,y1) =
            (if ring_mul f
                (ring_mul f
                 (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                Z2)
                Z1 =
                ring_0 f
             then SOME (x,ring_neg f y)
             else SOME
                  (ring_div f
                   (ring_mul f
                    (ring_mul f
                     (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                    Z2)
                   X1)
                   (ring_mul f
                    (ring_mul f
                     (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                    Z2)
                   Z1),
                   ring_div f
                   (ring_sub f
                    (ring_mul f
                     (ring_sub f
                      (ring_mul f
                       (ring_add f (ring_add f X1 (ring_mul f x Z1))
                       (ring_mul f (ring_add f a a) Z1))
                      (ring_add f (ring_mul f x X1) Z1))
                     (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
                    Z2)
                   (ring_mul f
                    (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                    (ring_sub f X1 (ring_mul f x Z1)))
                   X2))
                   (ring_mul f
                    (ring_mul f
                     (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                    Z2)
                   Z1))) [130]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 6 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [montgomery_xz]))),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,107,108,112,116,120,124,127;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [montgomery_add; LET_DEF; LET_END_DEF]),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,107,130;
      montgomery_xz f
      (montgomery_add (f,a,b) (SOME (x,y)) (SOME (x1,y1)))
      (X2,Z2)
      ==> SOME (x1,y1) =
          (if ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
              Z2)
              Z1 =
              ring_0 f
           then SOME (x,ring_neg f y)
           else SOME
                (ring_div f
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 X1)
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 Z1),
                 ring_div f
                 (ring_sub f
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f
                     (ring_add f (ring_add f X1 (ring_mul f x Z1))
                     (ring_mul f (ring_add f a a) Z1))
                    (ring_add f (ring_mul f x X1) Z1))
                   (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
                  Z2)
                 (ring_mul f
                  (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                  (ring_sub f X1 (ring_mul f x Z1)))
                 X2))
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 Z1))) [131]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term "(X2:A) IN ring_carrier f /\\ Z2 IN ring_carrier f")),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,49,106;
      montgomery_xz f
      (montgomery_add (f,a,b) (SOME (x,y)) (SOME (x1,y1)))
      (X2,Z2)
      ==> SOME (x1,y1) =
          (if ring_mul f
              (ring_mul f
               (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
              Z2)
              Z1 =
              ring_0 f
           then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
           else SOME
                (ring_div f
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 X1)
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 Z1),
                 ring_div f
                 (ring_sub f
                  (ring_mul f
                   (ring_sub f
                    (ring_mul f
                     (ring_add f (ring_add f X1 (ring_mul f x Z1))
                     (ring_mul f (ring_add f a a) Z1))
                    (ring_add f (ring_mul f x X1) Z1))
                   (ring_mul f (ring_mul f (ring_add f a a) Z1) Z1))
                  Z2)
                 (ring_mul f
                  (ring_mul f (ring_sub f X1 (ring_mul f x Z1))
                  (ring_sub f X1 (ring_mul f x Z1)))
                 X2))
                 (ring_mul f
                  (ring_mul f
                   (ring_mul f (ring_mul f (ring_add f b b) y) Z1)
                  Z2)
                 Z1))) [132]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FIELD_MUL_EQ_0; RING_ADD; RING_MUL]),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,131;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (TOP_DEPTH_CONV let_CONV)),48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,132;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),32;
  !p1 p2 X1 Z1 X2 Z2.
      field f /\
      ~num_divides (ring_char f) 2 /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      ~(b = ring_0 f) /\
      (x IN ring_carrier f /\
       y IN ring_carrier f /\
       ring_mul f b (ring_pow f y 2) =
       ring_add f (ring_pow f x 3)
       (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
      ~(y = ring_0 f) /\
      (p1 IN ring_carrier f /\
       p2 IN ring_carrier f /\
       ring_mul f b (ring_pow f p2 2) =
       ring_add f (ring_pow f p1 3)
       (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)) /\
      (X1 IN ring_carrier f /\
       Z1 IN ring_carrier f /\
       ~(Z1 = ring_0 f) /\
       ring_div f X1 Z1 = p1) /\
      montgomery_xz f
      (montgomery_add (f,a,b) (SOME (x,y)) (SOME (p1,p2)))
      (X2,Z2)
      ==> (let x',y',z' =
               (let a2 = ring_add f a a
                and b2 = ring_add f b b in
                let t1 = ring_mul f x Z1 in
                let t2 = ring_add f X1 t1 in
                let t3 = ring_sub f X1 t1 in
                let t3 = ring_mul f t3 t3 in
                let t3 = ring_mul f t3 X2 in
                let t1 = ring_mul f a2 Z1 in
                let t2 = ring_add f t2 t1 in
                let t4 = ring_mul f x X1 in
                let t4 = ring_add f t4 Z1 in
                let t2 = ring_mul f t2 t4 in
                let t1 = ring_mul f t1 Z1 in
                let t2 = ring_sub f t2 t1 in
                let t2 = ring_mul f t2 Z2 in
                let y' = ring_sub f t2 t3 in
                let t1 = ring_mul f b2 y in
                let t1 = ring_mul f t1 Z1 in
                let t1 = ring_mul f t1 Z2 in
                let x' = ring_mul f t1 X1 in
                let z' = ring_mul f t1 Z1 in x',y',z') in
           SOME (p1,p2) =
           (if z' = ring_0 f
            then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
            else SOME (ring_div f x' z',ring_div f y' z'))) [133] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x1:A";
  parse_term "y1:A";
  parse_term "X1:A";
  parse_term "Z1:A";
  parse_term "X2:A";
  parse_term "Z2:A"]),31;
  (!X1 Z1 X2 Z2.
       field f /\
       ~num_divides (ring_char f) 2 /\
       a IN ring_carrier f /\
       b IN ring_carrier f /\
       ~(b = ring_0 f) /\
       (x IN ring_carrier f /\
        y IN ring_carrier f /\
        ring_mul f b (ring_pow f y 2) =
        ring_add f (ring_pow f x 3)
        (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
       ~(y = ring_0 f) /\
       (X1 IN ring_carrier f /\
        Z1 IN ring_carrier f /\
        ~(X1 = ring_0 f) /\
        Z1 = ring_0 f) /\
       montgomery_xz f (montgomery_add (f,a,b) (SOME (x,y)) NONE)
       (X2,Z2)
       ==> (let x',y',z' =
                (let a2 = ring_add f a a
                 and b2 = ring_add f b b in
                 let t1 = ring_mul f x Z1 in
                 let t2 = ring_add f X1 t1 in
                 let t3 = ring_sub f X1 t1 in
                 let t3 = ring_mul f t3 t3 in
                 let t3 = ring_mul f t3 X2 in
                 let t1 = ring_mul f a2 Z1 in
                 let t2 = ring_add f t2 t1 in
                 let t4 = ring_mul f x X1 in
                 let t4 = ring_add f t4 Z1 in
                 let t2 = ring_mul f t2 t4 in
                 let t1 = ring_mul f t1 Z1 in
                 let t2 = ring_sub f t2 t1 in
                 let t2 = ring_mul f t2 Z2 in
                 let y' = ring_sub f t2 t3 in
                 let t1 = ring_mul f b2 y in
                 let t1 = ring_mul f t1 Z1 in
                 let t1 = ring_mul f t1 Z2 in
                 let x' = ring_mul f t1 X1 in
                 let z' = ring_mul f t1 Z1 in x',y',z') in
            NONE =
            (if z' = ring_0 f
             then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
             else SOME (ring_div f x' z',ring_div f y' z')))) /\
  (!p1 p2 X1 Z1 X2 Z2.
       field f /\
       ~num_divides (ring_char f) 2 /\
       a IN ring_carrier f /\
       b IN ring_carrier f /\
       ~(b = ring_0 f) /\
       (x IN ring_carrier f /\
        y IN ring_carrier f /\
        ring_mul f b (ring_pow f y 2) =
        ring_add f (ring_pow f x 3)
        (ring_add f (ring_mul f a (ring_pow f x 2)) x)) /\
       ~(y = ring_0 f) /\
       (p1 IN ring_carrier f /\
        p2 IN ring_carrier f /\
        ring_mul f b (ring_pow f p2 2) =
        ring_add f (ring_pow f p1 3)
        (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)) /\
       (X1 IN ring_carrier f /\
        Z1 IN ring_carrier f /\
        ~(Z1 = ring_0 f) /\
        ring_div f X1 Z1 = p1) /\
       montgomery_xz f
       (montgomery_add (f,a,b) (SOME (x,y)) (SOME (p1,p2)))
       (X2,Z2)
       ==> (let x',y',z' =
                (let a2 = ring_add f a a
                 and b2 = ring_add f b b in
                 let t1 = ring_mul f x Z1 in
                 let t2 = ring_add f X1 t1 in
                 let t3 = ring_sub f X1 t1 in
                 let t3 = ring_mul f t3 t3 in
                 let t3 = ring_mul f t3 X2 in
                 let t1 = ring_mul f a2 Z1 in
                 let t2 = ring_add f t2 t1 in
                 let t4 = ring_mul f x X1 in
                 let t4 = ring_add f t4 Z1 in
                 let t2 = ring_mul f t2 t4 in
                 let t1 = ring_mul f t1 Z1 in
                 let t2 = ring_sub f t2 t1 in
                 let t2 = ring_mul f t2 Z2 in
                 let y' = ring_sub f t2 t3 in
                 let t1 = ring_mul f b2 y in
                 let t1 = ring_mul f t1 Z1 in
                 let t1 = ring_mul f t1 Z2 in
                 let x' = ring_mul f t1 X1 in
                 let z' = ring_mul f t1 Z1 in x',y',z') in
            SOME (p1,p2) =
            (if z' = ring_0 f
             then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
             else SOME (ring_div f x' z',ring_div f y' z')))) [134]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),30,133;
  (!X1 Z1 X2 Z2.
       field f /\
       ~num_divides (ring_char f) 2 /\
       a IN ring_carrier f /\
       b IN ring_carrier f /\
       ~(b = ring_0 f) /\
       montgomery_curve (f,a,b) (SOME (x,y)) /\
       ~(y = ring_0 f) /\
       montgomery_curve (f,a,b) NONE /\
       montgomery_xz f NONE (X1,Z1) /\
       montgomery_xz f (montgomery_add (f,a,b) (SOME (x,y)) NONE)
       (X2,Z2)
       ==> (let x',y',z' =
                okeya_sakurai_1 (f,a,b) (x,y) (X1,Z1) (X2,Z2) in
            NONE =
            (if z' = ring_0 f
             then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
             else SOME (ring_div f x' z',ring_div f y' z')))) /\
  (!p1 p2 X1 Z1 X2 Z2.
       field f /\
       ~num_divides (ring_char f) 2 /\
       a IN ring_carrier f /\
       b IN ring_carrier f /\
       ~(b = ring_0 f) /\
       montgomery_curve (f,a,b) (SOME (x,y)) /\
       ~(y = ring_0 f) /\
       montgomery_curve (f,a,b) (SOME (p1,p2)) /\
       montgomery_xz f (SOME (p1,p2)) (X1,Z1) /\
       montgomery_xz f
       (montgomery_add (f,a,b) (SOME (x,y)) (SOME (p1,p2)))
       (X2,Z2)
       ==> (let x',y',z' =
                okeya_sakurai_1 (f,a,b) (x,y) (X1,Z1) (X2,Z2) in
            SOME (p1,p2) =
            (if z' = ring_0 f
             then if Z1 = ring_0 f then NONE else SOME (x,ring_neg f y)
             else SOME (ring_div f x' z',ring_div f y' z')))) [135]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [montgomery_curve; montgomery_xz; okeya_sakurai_1]),134;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FIELD_CHAR_NOT2; FORALL_OPTION_THM; FORALL_PAIR_THM]),135;
|miz}));;

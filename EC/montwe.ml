(* ========================================================================= *)
(* Isomorphic mappings from Montgomery to Weierstrass form and back again.   *)
(* ========================================================================= *)

needs "EC/montgomery.ml";;
needs "EC/weierstrass.ml";;

(* ------------------------------------------------------------------------- *)
(* Map from Montgomery to Weierstrass by (x,y) |-> ((x + A / 3) / B, y / B)  *)
(* and from Weierstrass to Montgomery by (x,y) |-> (B * x - A / 3, B * y)    *)
(* and thus Montgomery(A,B) curve gives Weierstrass(a,b) where               *)
(*                                                                           *)
(*     a = (1 - A^2 / 3) / B^2                                               *)
(*     b = A * (2 * A^2 - 9) / (27 * B^3)                                    *)
(* ------------------------------------------------------------------------- *)

let wcurve_of_mcurve = define
 `wcurve_of_mcurve(f,(a:A),b) =
   (f,
    ring_div f (ring_sub f (ring_of_num f 1)
                           (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
               (ring_pow f b 2),
    ring_div f (ring_mul f a (ring_sub f (ring_mul f (ring_of_num f 2)
                                                     (ring_pow f a 2))
                                         (ring_of_num f 9)))
               (ring_mul f (ring_of_num f 27) (ring_pow f b 3)))`;;

let WCURVE_OF_MCURVE_NONSINGULAR_EQ = Miz3_inline.prove
 (`!f a b:A.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f)
        ==> (weierstrass_nonsingular(wcurve_of_mcurve(f,a,b)) <=>
             ~(ring_pow f a 2 = ring_of_num f 4))`,
  ("@binding:EC/montwe.ml:28:4:WCURVE_OF_MCURVE_NONSINGULAR_EQ:0", {miz|!(f :(A)ring) a b.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    ~(ring_char (f :(A)ring) = 3) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    ~(b = ring_0 (f :(A)ring))
    ==> weierstrass_nonsingular (wcurve_of_mcurve ((f :(A)ring),a,b)) =
        ~(ring_pow (f :(A)ring) a 2 = ring_of_num (f :(A)ring) 4) [1]
proof
  !(z'' :A) z' z b a f.
      (z'' :A) IN ring_carrier f
      ==> z' IN ring_carrier f
      ==> z IN ring_carrier f
      ==> b IN ring_carrier f
      ==> a IN ring_carrier f
      ==> ~num_divides (ring_char f) 3
      ==> ~num_divides (ring_char f) 2
      ==> field f
      ==> ~num_divides (ring_char f) 27 [2]
  proof
    let z'' z' z b a be A;
    let f be (A)ring;
    assume z'' IN ring_carrier f [3];
    assume z' IN ring_carrier f [4];
    assume z IN ring_carrier f [5];
    assume b IN ring_carrier f [6];
    assume a IN ring_carrier f [7];
    assume ~num_divides (ring_char f) 3 [8];
    assume ~num_divides (ring_char f) 2 [9];
    assume field f [10];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),10,9,8,7,6,5,4,3;
  !(z''' :A) z'' z' z b a f.
      (z''' :A) IN ring_carrier f
      ==> z'' IN ring_carrier f
      ==> z' IN ring_carrier f
      ==> z IN ring_carrier f
      ==> b IN ring_carrier f
      ==> a IN ring_carrier f
      ==> ~num_divides (ring_char f) 3
      ==> ~num_divides (ring_char f) 2
      ==> field f
      ==> ~num_divides (ring_char f) 27 [11]
  proof
    let z''' z'' z' z b a be A;
    let f be (A)ring;
    assume z''' IN ring_carrier f [12];
    assume z'' IN ring_carrier f [13];
    assume z' IN ring_carrier f [14];
    assume z IN ring_carrier f [15];
    assume b IN ring_carrier f [16];
    assume a IN ring_carrier f [17];
    assume ~num_divides (ring_char f) 3 [18];
    assume ~num_divides (ring_char f) 2 [19];
    assume field f [20];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),20,19,18,17,16,15,14,13,12;
  !(f :(A)ring) a b.
      field (f :(A)ring) /\
      ~num_divides (ring_char (f :(A)ring)) 2 /\
      ~num_divides (ring_char (f :(A)ring)) 3 /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring))
      ==> ~(ring_add (f :(A)ring)
            (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 4)
            (ring_pow (f :(A)ring)
             (ring_div (f :(A)ring)
              (ring_sub (f :(A)ring) (ring_of_num (f :(A)ring) 1)
              (ring_div (f :(A)ring) (ring_pow (f :(A)ring) a 2)
              (ring_of_num (f :(A)ring) 3)))
             (ring_pow (f :(A)ring) b 2))
            3))
            (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 27)
            (ring_pow (f :(A)ring)
             (ring_div (f :(A)ring)
              (ring_mul (f :(A)ring) a
              (ring_sub (f :(A)ring)
               (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 2)
               (ring_pow (f :(A)ring) a 2))
              (ring_of_num (f :(A)ring) 9)))
             (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 27)
             (ring_pow (f :(A)ring) b 3)))
            2)) =
            ring_0 (f :(A)ring)) =
          ~(ring_pow (f :(A)ring) a 2 = ring_of_num (f :(A)ring) 4) [21]
    by MIZ3_HOL_BRANCHES [] 2 (FIELD_TAC),2,11;
  !(f :(A)ring) a b.
      field (f :(A)ring) /\
      ~num_divides (ring_char (f :(A)ring)) 2 /\
      ~num_divides (ring_char (f :(A)ring)) 3 /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring))
      ==> weierstrass_nonsingular (wcurve_of_mcurve ((f :(A)ring),a,b)) =
          ~(ring_pow (f :(A)ring) a 2 = ring_of_num (f :(A)ring) 4) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [montgomery_nonsingular; weierstrass_nonsingular; wcurve_of_mcurve]),21;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FIELD_CHAR_NOT23]),22;
|miz}));;

let WCURVE_OF_MCURVE_NONSINGULAR = Miz3_inline.prove
 (`!f a b:A.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_nonsingular(f,a,b)
        ==> weierstrass_nonsingular(wcurve_of_mcurve(f,a,b))`,
  ("@binding:EC/montwe.ml:39:4:WCURVE_OF_MCURVE_NONSINGULAR:0", {miz|!(f:(A)ring) a b. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_nonsingular (f,a,b)
==> weierstrass_nonsingular (wcurve_of_mcurve (f,a,b))) by SIMP_TAC
  [montgomery_nonsingular; DE_MORGAN_THM; WCURVE_OF_MCURVE_NONSINGULAR_EQ];
|miz}));;

let weierstrass_of_montgomery = define
 `weierstrass_of_montgomery(f,a:A,b) NONE = NONE /\
  weierstrass_of_montgomery(f,a:A,b) (SOME(x,y)) =
  SOME(ring_div f (ring_add f x (ring_div f a (ring_of_num f 3))) b,
       ring_div f y b)`;;

let montgomery_of_weierstrass = define
 `montgomery_of_weierstrass(f,a:A,b) NONE = NONE /\
  montgomery_of_weierstrass(f,a:A,b) (SOME(x,y)) =
  SOME(ring_sub f (ring_mul f b x) (ring_div f a (ring_of_num f 3)),
       ring_mul f b y)`;;

let MONTGOMERY_OF_WEIERSTRASS_OF_MONTGOMERY = Miz3_inline.prove
 (`!f a (b:A) p.
        field f /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        montgomery_point f p
        ==> montgomery_of_weierstrass(f,a,b)
              (weierstrass_of_montgomery(f,a,b) p) = p`,
  ("@binding:EC/montwe.ml:60:4:MONTGOMERY_OF_WEIERSTRASS_OF_MONTGOMERY:0", {miz|!(f:(A)ring) a b p. (field f /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
~(b = ring_0 f) /\
montgomery_point f p
==> montgomery_of_weierstrass (f,a,b)
    (weierstrass_of_montgomery (f,a,b) p) =
    p)
proof
  now [first]
    let p2 b a p1 be A;
    let f be (A)ring;
    assume field f [hyp];
    assume ~(ring_char f divides 3) [hyp2];
    assume a IN ring_carrier f [hyp3];
    assume b IN ring_carrier f [hyp4];
    assume ~(b = ring_0 f) [hyp5];
    assume p1 IN ring_carrier f [hyp6];
    assume p2 IN ring_carrier f [hyp7];
    thus ring_sub f
    (ring_mul f b
    (ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b))
    (ring_div f a (ring_of_num f 3)) =
    p1 by FIELD_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
  end;
  now [second]
    let p1 a b p2 be A;
    let f be (A)ring;
    assume field f [hyp8];
    assume ~(ring_char f divides 3) [hyp9];
    assume a IN ring_carrier f [hyp10];
    assume b IN ring_carrier f [hyp11];
    assume ~(b = ring_0 f) [hyp12];
    assume p1 IN ring_carrier f [hyp13];
    assume p2 IN ring_carrier f [hyp14];
    thus ring_mul f b (ring_div f p2 b) = p2 by FIELD_TAC, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14;
  end;
  forall (f :(A)ring) a b p1 p2.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) divides 3) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring)) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring)
      ==> ring_sub (f :(A)ring)
          (ring_mul (f :(A)ring) b
          (ring_div (f :(A)ring)
           (ring_add (f :(A)ring) p1
           (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
          b))
          (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)) =
          p1 /\
          ring_mul (f :(A)ring) b (ring_div (f :(A)ring) p2 b) = p2 [sufficient4] by REPEAT STRIP_TAC, first, second;
  forall (f :(A)ring) a b p1 p2.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) divides 3) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring)) /\
      montgomery_point (f :(A)ring) (SOME (p1,p2))
      ==> SOME
          (ring_sub (f :(A)ring)
           (ring_mul (f :(A)ring) b
           (ring_div (f :(A)ring)
            (ring_add (f :(A)ring) p1
            (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
           b))
           (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)),
           ring_mul (f :(A)ring) b (ring_div (f :(A)ring) p2 b)) =
          SOME (p1,p2) [sufficient3] by REWRITE_TAC [montgomery_point; option_INJ; PAIR_EQ], sufficient4;
  forall (f :(A)ring) a b.
      (field (f :(A)ring) /\
       ~(ring_char (f :(A)ring) divides 3) /\
       a IN ring_carrier (f :(A)ring) /\
       b IN ring_carrier (f :(A)ring) /\
       ~(b = ring_0 (f :(A)ring)) /\
       montgomery_point (f :(A)ring) NONE
       ==> montgomery_of_weierstrass ((f :(A)ring),a,b)
           (weierstrass_of_montgomery ((f :(A)ring),a,b) NONE) =
           NONE) /\
      (forall p1 p2.
           field (f :(A)ring) /\
           ~(ring_char (f :(A)ring) divides 3) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           ~(b = ring_0 (f :(A)ring)) /\
           montgomery_point (f :(A)ring) (SOME (p1,p2))
           ==> montgomery_of_weierstrass ((f :(A)ring),a,b)
               (weierstrass_of_montgomery ((f :(A)ring),a,b)
               (SOME (p1,p2))) =
               SOME (p1,p2)) [sufficient2] by REWRITE_TAC [montgomery_of_weierstrass; weierstrass_of_montgomery], sufficient3;
  forall (f :(A)ring) a b p.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) divides 3) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring)) /\
      montgomery_point (f :(A)ring) p
      ==> montgomery_of_weierstrass ((f :(A)ring),a,b)
          (weierstrass_of_montgomery ((f :(A)ring),a,b) p) =
          p [sufficient] by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM], sufficient2;
qed by REWRITE_TAC [FIELD_CHAR_NOT3], sufficient;
|miz}));;

let WEIERSTRASS_OF_MONTGOMERY_OF_WEIERSTRASS = Miz3_inline.prove
 (`!f a (b:A) p.
        field f /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        weierstrass_point f p
        ==> weierstrass_of_montgomery(f,a,b)
              (montgomery_of_weierstrass(f,a,b) p) = p`,
  ("@binding:EC/montwe.ml:73:4:WEIERSTRASS_OF_MONTGOMERY_OF_WEIERSTRASS:0", {miz|!(f:(A)ring) a b p. (field f /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
~(b = ring_0 f) /\
weierstrass_point f p
==> weierstrass_of_montgomery (f,a,b)
    (montgomery_of_weierstrass (f,a,b) p) =
    p)
proof
  now [first]
    let p2 a b p1 be A;
    let f be (A)ring;
    assume field f [hyp];
    assume ~(ring_char f divides 3) [hyp2];
    assume a IN ring_carrier f [hyp3];
    assume b IN ring_carrier f [hyp4];
    assume ~(b = ring_0 f) [hyp5];
    assume p1 IN ring_carrier f [hyp6];
    assume p2 IN ring_carrier f [hyp7];
    thus ring_div f
    (ring_add f
     (ring_sub f (ring_mul f b p1) (ring_div f a (ring_of_num f 3)))
    (ring_div f a (ring_of_num f 3)))
    b =
    p1 by FIELD_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
  end;
  now [second]
    let p1 a b p2 be A;
    let f be (A)ring;
    assume field f [hyp8];
    assume ~(ring_char f divides 3) [hyp9];
    assume a IN ring_carrier f [hyp10];
    assume b IN ring_carrier f [hyp11];
    assume ~(b = ring_0 f) [hyp12];
    assume p1 IN ring_carrier f [hyp13];
    assume p2 IN ring_carrier f [hyp14];
    thus ring_div f (ring_mul f b p2) b = p2 by FIELD_TAC, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14;
  end;
  forall (f :(A)ring) a b p1 p2.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) divides 3) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring)) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring)
      ==> ring_div (f :(A)ring)
          (ring_add (f :(A)ring)
           (ring_sub (f :(A)ring) (ring_mul (f :(A)ring) b p1)
           (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
          (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
          b =
          p1 /\
          ring_div (f :(A)ring) (ring_mul (f :(A)ring) b p2) b = p2 [sufficient4] by REPEAT STRIP_TAC, first, second;
  forall (f :(A)ring) a b p1 p2.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) divides 3) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring)) /\
      weierstrass_point (f :(A)ring) (SOME (p1,p2))
      ==> SOME
          (ring_div (f :(A)ring)
           (ring_add (f :(A)ring)
            (ring_sub (f :(A)ring) (ring_mul (f :(A)ring) b p1)
            (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
           (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
           b,
           ring_div (f :(A)ring) (ring_mul (f :(A)ring) b p2) b) =
          SOME (p1,p2) [sufficient3] by REWRITE_TAC [weierstrass_point; option_INJ; PAIR_EQ], sufficient4;
  forall (f :(A)ring) a b.
      (field (f :(A)ring) /\
       ~(ring_char (f :(A)ring) divides 3) /\
       a IN ring_carrier (f :(A)ring) /\
       b IN ring_carrier (f :(A)ring) /\
       ~(b = ring_0 (f :(A)ring)) /\
       weierstrass_point (f :(A)ring) NONE
       ==> weierstrass_of_montgomery ((f :(A)ring),a,b)
           (montgomery_of_weierstrass ((f :(A)ring),a,b) NONE) =
           NONE) /\
      (forall p1 p2.
           field (f :(A)ring) /\
           ~(ring_char (f :(A)ring) divides 3) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           ~(b = ring_0 (f :(A)ring)) /\
           weierstrass_point (f :(A)ring) (SOME (p1,p2))
           ==> weierstrass_of_montgomery ((f :(A)ring),a,b)
               (montgomery_of_weierstrass ((f :(A)ring),a,b)
               (SOME (p1,p2))) =
               SOME (p1,p2)) [sufficient2] by REWRITE_TAC [montgomery_of_weierstrass; weierstrass_of_montgomery], sufficient3;
  forall (f :(A)ring) a b p.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) divides 3) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring)) /\
      weierstrass_point (f :(A)ring) p
      ==> weierstrass_of_montgomery ((f :(A)ring),a,b)
          (montgomery_of_weierstrass ((f :(A)ring),a,b) p) =
          p [sufficient] by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM], sufficient2;
qed by REWRITE_TAC [FIELD_CHAR_NOT3], sufficient;
|miz}));;

let WEIERSTRASS_OF_MONTGOMERY = Miz3_inline.prove
 (`!f (a:A) b p.
        field f /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_curve(f,a,b) p
        ==> weierstrass_curve (wcurve_of_mcurve(f,a,b))
                              (weierstrass_of_montgomery(f,a,b) p)`,
  ("@binding:EC/montwe.ml:86:4:WEIERSTRASS_OF_MONTGOMERY:0", {miz|!(f:(A)ring) a b p. (field f /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_curve (f,a,b) p
==> weierstrass_curve (wcurve_of_mcurve (f,a,b))
    (weierstrass_of_montgomery (f,a,b) p))
proof
  forall (f :(A)ring) a b p1 p2.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 3) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 2) =
      ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
      (ring_add (f :(A)ring)
       (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
      p1)
      ==> ring_div (f :(A)ring)
          (ring_add (f :(A)ring) p1
          (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
          b IN
          ring_carrier (f :(A)ring) /\
          ring_div (f :(A)ring) p2 b IN ring_carrier (f :(A)ring) /\
          ring_pow (f :(A)ring) (ring_div (f :(A)ring) p2 b) 2 =
          ring_add (f :(A)ring)
          (ring_pow (f :(A)ring)
           (ring_div (f :(A)ring)
            (ring_add (f :(A)ring) p1
            (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
           b)
          3)
          (ring_add (f :(A)ring)
           (ring_mul (f :(A)ring)
            (ring_div (f :(A)ring)
             (ring_sub (f :(A)ring) (ring_of_num (f :(A)ring) 1)
             (ring_div (f :(A)ring) (ring_pow (f :(A)ring) a 2)
             (ring_of_num (f :(A)ring) 3)))
            (ring_pow (f :(A)ring) b 2))
           (ring_div (f :(A)ring)
            (ring_add (f :(A)ring) p1
            (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
           b))
          (ring_div (f :(A)ring)
           (ring_mul (f :(A)ring) a
           (ring_sub (f :(A)ring)
            (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 2)
            (ring_pow (f :(A)ring) a 2))
           (ring_of_num (f :(A)ring) 9)))
          (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 27)
          (ring_pow (f :(A)ring) b 3)))) [sufficient2]
  proof
    let f be (A)ring;
    let a b p1 p2 be A;
    now [branch]
      assume field f [hyp];
      assume ~(ring_char f divides 3) [hyp2];
      assume a IN ring_carrier f [hyp3];
      assume b IN ring_carrier f [hyp4];
      assume p1 IN ring_carrier f [hyp5];
      assume p2 IN ring_carrier f [hyp6];
      assume ring_mul f b (ring_pow f p2 2) =
      ring_add f (ring_pow f p1 3)
      (ring_add f (ring_mul f a (ring_pow f p1 2)) p1) [hyp7];
      thus ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b IN
      ring_carrier f by TRY RING_CARRIER_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
    end;
    now [branch2]
      assume field f [hyp8];
      assume ~(ring_char f divides 3) [hyp9];
      assume a IN ring_carrier f [hyp10];
      assume b IN ring_carrier f [hyp11];
      assume p1 IN ring_carrier f [hyp12];
      assume p2 IN ring_carrier f [hyp13];
      assume ring_mul f b (ring_pow f p2 2) =
      ring_add f (ring_pow f p1 3)
      (ring_add f (ring_mul f a (ring_pow f p1 2)) p1) [hyp14];
      thus ring_div f p2 b IN ring_carrier f by TRY RING_CARRIER_TAC, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14;
    end;
    now [branch3]
      assume field f [hyp15];
      assume ~(ring_char f divides 3) [hyp16];
      assume a IN ring_carrier f [hyp17];
      assume b IN ring_carrier f [hyp18];
      assume p1 IN ring_carrier f [hyp19];
      assume p2 IN ring_carrier f [hyp20];
      assume ring_mul f b (ring_pow f p2 2) =
      ring_add f (ring_pow f p1 3)
      (ring_add f (ring_mul f a (ring_pow f p1 2)) p1) [hyp21];
      thus ring_pow f (ring_div f p2 b) 2 =
      ring_add f
      (ring_pow f
       (ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b)
      3)
      (ring_add f
       (ring_mul f
        (ring_div f
         (ring_sub f (ring_of_num f 1)
         (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
        (ring_pow f b 2))
       (ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b))
      (ring_div f
       (ring_mul f a
       (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
       (ring_of_num f 9)))
      (ring_mul f (ring_of_num f 27) (ring_pow f b 3))))
      proof
        now [branch4]
          let z'' z' z be A;
          assume z IN ring_carrier f [hyp22];
          assume z' IN ring_carrier f [hyp23];
          assume z'' IN ring_carrier f [hyp24];
          thus ~(ring_char f divides 27) by NOT_RING_CHAR_DIVIDES_TAC, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp22, hyp23, hyp24;
        end;
        now [branch5]
          let z''' z'' z' z be A;
          assume z IN ring_carrier f [hyp25];
          assume z' IN ring_carrier f [hyp26];
          assume z'' IN ring_carrier f [hyp27];
          assume z''' IN ring_carrier f [hyp28];
          thus ~(ring_char f divides 27) by NOT_RING_CHAR_DIVIDES_TAC, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp25, hyp26, hyp27, hyp28;
        end;
        now [branch6]
          let z''' z'' z' z be A;
          assume z IN ring_carrier f [hyp29];
          assume z' IN ring_carrier f [hyp30];
          assume z'' IN ring_carrier f [hyp31];
          assume z''' IN ring_carrier f [hyp32];
          thus ~(ring_char f divides 27) by NOT_RING_CHAR_DIVIDES_TAC, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp29, hyp30, hyp31, hyp32;
        end;
        now [branch7]
          let z''' z'' z' z be A;
          assume z IN ring_carrier f [hyp33];
          assume z' IN ring_carrier f [hyp34];
          assume z'' IN ring_carrier f [hyp35];
          assume z''' IN ring_carrier f [hyp36];
          thus ~(ring_char f divides 27) by NOT_RING_CHAR_DIVIDES_TAC, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp33, hyp34, hyp35, hyp36;
        end;
        now [branch8]
          let z'''' z''' z'' z' z be A;
          assume z IN ring_carrier f [hyp37];
          assume z' IN ring_carrier f [hyp38];
          assume z'' IN ring_carrier f [hyp39];
          assume z''' IN ring_carrier f [hyp40];
          assume z'''' IN ring_carrier f [hyp41];
          thus ~(ring_char f divides 729) by NOT_RING_CHAR_DIVIDES_TAC, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp37, hyp38, hyp39, hyp40, hyp41;
        end;
      qed by FIELD_TAC, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, branch4, branch5, branch6, branch7, branch8;
    end;
    field f /\
    ~(ring_char f divides 3) /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    p1 IN ring_carrier f /\
    p2 IN ring_carrier f /\
    ring_mul f b (ring_pow f p2 2) =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)
    ==> ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b IN
        ring_carrier f /\
        ring_div f p2 b IN ring_carrier f /\
        ring_pow f (ring_div f p2 b) 2 =
        ring_add f
        (ring_pow f
         (ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b)
        3)
        (ring_add f
         (ring_mul f
          (ring_div f
           (ring_sub f (ring_of_num f 1)
           (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
          (ring_pow f b 2))
         (ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b))
        (ring_div f
         (ring_mul f a
         (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
         (ring_of_num f 9)))
        (ring_mul f (ring_of_num f 27) (ring_pow f b 3)))) [sufficient3] by REPEAT STRIP_TAC, branch, branch2, branch3;
  qed by REWRITE_TAC [FIELD_CHAR_NOT3], sufficient3;
  forall (f :(A)ring) a b.
      (field (f :(A)ring) /\
       ~(ring_char (f :(A)ring) = 3) /\
       a IN ring_carrier (f :(A)ring) /\
       b IN ring_carrier (f :(A)ring) /\
       montgomery_curve ((f :(A)ring),a,b) NONE
       ==> weierstrass_curve (wcurve_of_mcurve ((f :(A)ring),a,b))
           (weierstrass_of_montgomery ((f :(A)ring),a,b) NONE)) /\
      (forall p1 p2.
           field (f :(A)ring) /\
           ~(ring_char (f :(A)ring) = 3) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           montgomery_curve ((f :(A)ring),a,b) (SOME (p1,p2))
           ==> weierstrass_curve (wcurve_of_mcurve ((f :(A)ring),a,b))
               (weierstrass_of_montgomery ((f :(A)ring),a,b)
               (SOME (p1,p2)))) [sufficient] by REWRITE_TAC
    [montgomery_curve;
    weierstrass_curve;
    weierstrass_of_montgomery;
    wcurve_of_mcurve], sufficient2;
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM], sufficient;
|miz}));;

let MONTGOMERY_OF_WEIERSTRASS = Miz3_inline.prove
 (`!f (a:A) b p.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        weierstrass_curve (wcurve_of_mcurve(f,a,b)) p
        ==> montgomery_curve(f,a,b) (montgomery_of_weierstrass(f,a,b) p)`,
  ("@binding:EC/montwe.ml:100:4:MONTGOMERY_OF_WEIERSTRASS:0", {miz|!(f:(A)ring) a b p. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
~(b = ring_0 f) /\
weierstrass_curve (wcurve_of_mcurve (f,a,b)) p
==> montgomery_curve (f,a,b) (montgomery_of_weierstrass (f,a,b) p))
proof
  forall (f :(A)ring) a b p1 p2.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      ~(ring_char (f :(A)ring) = 3) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring)) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      ring_pow (f :(A)ring) p2 2 =
      ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
      (ring_add (f :(A)ring)
       (ring_mul (f :(A)ring)
        (ring_div (f :(A)ring)
         (ring_sub (f :(A)ring) (ring_of_num (f :(A)ring) 1)
         (ring_div (f :(A)ring) (ring_pow (f :(A)ring) a 2)
         (ring_of_num (f :(A)ring) 3)))
        (ring_pow (f :(A)ring) b 2))
       p1)
      (ring_div (f :(A)ring)
       (ring_mul (f :(A)ring) a
       (ring_sub (f :(A)ring)
        (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 2)
        (ring_pow (f :(A)ring) a 2))
       (ring_of_num (f :(A)ring) 9)))
      (ring_mul (f :(A)ring) (ring_of_num (f :(A)ring) 27)
      (ring_pow (f :(A)ring) b 3))))
      ==> ring_sub (f :(A)ring) (ring_mul (f :(A)ring) b p1)
          (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)) IN
          ring_carrier (f :(A)ring) /\
          ring_mul (f :(A)ring) b p2 IN ring_carrier (f :(A)ring) /\
          ring_mul (f :(A)ring) b
          (ring_pow (f :(A)ring) (ring_mul (f :(A)ring) b p2) 2) =
          ring_add (f :(A)ring)
          (ring_pow (f :(A)ring)
           (ring_sub (f :(A)ring) (ring_mul (f :(A)ring) b p1)
           (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
          3)
          (ring_add (f :(A)ring)
           (ring_mul (f :(A)ring) a
           (ring_pow (f :(A)ring)
            (ring_sub (f :(A)ring) (ring_mul (f :(A)ring) b p1)
            (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
           2))
          (ring_sub (f :(A)ring) (ring_mul (f :(A)ring) b p1)
          (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))) [sufficient2]
  proof
    let f be (A)ring;
    let a b p1 p2 be A;
    now [branch]
      assume field f [hyp];
      assume ~(ring_char f divides 2) [hyp2];
      assume ~(ring_char f divides 3) [hyp3];
      assume a IN ring_carrier f [hyp4];
      assume b IN ring_carrier f [hyp5];
      assume ~(b = ring_0 f) [hyp6];
      assume p1 IN ring_carrier f [hyp7];
      assume p2 IN ring_carrier f [hyp8];
      assume ring_pow f p2 2 =
      ring_add f (ring_pow f p1 3)
      (ring_add f
       (ring_mul f
        (ring_div f
         (ring_sub f (ring_of_num f 1)
         (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
        (ring_pow f b 2))
       p1)
      (ring_div f
       (ring_mul f a
       (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
       (ring_of_num f 9)))
      (ring_mul f (ring_of_num f 27) (ring_pow f b 3)))) [hyp9];
      thus ring_sub f (ring_mul f b p1) (ring_div f a (ring_of_num f 3)) IN
      ring_carrier f by TRY RING_CARRIER_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
    end;
    now [branch2]
      assume field f [hyp10];
      assume ~(ring_char f divides 2) [hyp11];
      assume ~(ring_char f divides 3) [hyp12];
      assume a IN ring_carrier f [hyp13];
      assume b IN ring_carrier f [hyp14];
      assume ~(b = ring_0 f) [hyp15];
      assume p1 IN ring_carrier f [hyp16];
      assume p2 IN ring_carrier f [hyp17];
      assume ring_pow f p2 2 =
      ring_add f (ring_pow f p1 3)
      (ring_add f
       (ring_mul f
        (ring_div f
         (ring_sub f (ring_of_num f 1)
         (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
        (ring_pow f b 2))
       p1)
      (ring_div f
       (ring_mul f a
       (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
       (ring_of_num f 9)))
      (ring_mul f (ring_of_num f 27) (ring_pow f b 3)))) [hyp18];
      thus ring_mul f b p2 IN ring_carrier f by TRY RING_CARRIER_TAC, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18;
    end;
    now [branch3]
      assume field f [hyp19];
      assume ~(ring_char f divides 2) [hyp20];
      assume ~(ring_char f divides 3) [hyp21];
      assume a IN ring_carrier f [hyp22];
      assume b IN ring_carrier f [hyp23];
      assume ~(b = ring_0 f) [hyp24];
      assume p1 IN ring_carrier f [hyp25];
      assume p2 IN ring_carrier f [hyp26];
      assume ring_pow f p2 2 =
      ring_add f (ring_pow f p1 3)
      (ring_add f
       (ring_mul f
        (ring_div f
         (ring_sub f (ring_of_num f 1)
         (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
        (ring_pow f b 2))
       p1)
      (ring_div f
       (ring_mul f a
       (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
       (ring_of_num f 9)))
      (ring_mul f (ring_of_num f 27) (ring_pow f b 3)))) [hyp27];
      thus ring_mul f b (ring_pow f (ring_mul f b p2) 2) =
      ring_add f
      (ring_pow f
       (ring_sub f (ring_mul f b p1) (ring_div f a (ring_of_num f 3)))
      3)
      (ring_add f
       (ring_mul f a
       (ring_pow f
        (ring_sub f (ring_mul f b p1) (ring_div f a (ring_of_num f 3)))
       2))
      (ring_sub f (ring_mul f b p1) (ring_div f a (ring_of_num f 3))))
      proof
        now [branch4]
          let z''' z'' z' z be A;
          assume z IN ring_carrier f [hyp28];
          assume z' IN ring_carrier f [hyp29];
          assume z'' IN ring_carrier f [hyp30];
          assume z''' IN ring_carrier f [hyp31];
          thus ~(ring_char f divides 27) by NOT_RING_CHAR_DIVIDES_TAC, hyp19, hyp20, hyp21, hyp22, hyp23, hyp25, hyp26, hyp28, hyp29, hyp30, hyp31;
        end;
        now [branch5]
          let z''' z'' z' z be A;
          assume z IN ring_carrier f [hyp32];
          assume z' IN ring_carrier f [hyp33];
          assume z'' IN ring_carrier f [hyp34];
          assume z''' IN ring_carrier f [hyp35];
          thus ~(ring_char f divides 27) by NOT_RING_CHAR_DIVIDES_TAC, hyp19, hyp20, hyp21, hyp22, hyp23, hyp25, hyp26, hyp32, hyp33, hyp34, hyp35;
        end;
        now [branch6]
          let z'''' z''' z'' z' z be A;
          assume z IN ring_carrier f [hyp36];
          assume z' IN ring_carrier f [hyp37];
          assume z'' IN ring_carrier f [hyp38];
          assume z''' IN ring_carrier f [hyp39];
          assume z'''' IN ring_carrier f [hyp40];
          thus ~(ring_char f divides 54) by NOT_RING_CHAR_DIVIDES_TAC, hyp19, hyp20, hyp21, hyp22, hyp23, hyp25, hyp26, hyp36, hyp37, hyp38, hyp39, hyp40;
        end;
      qed by FIELD_TAC, hyp19, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, branch4, branch5, branch6;
    end;
    field f /\
    ~(ring_char f divides 2) /\
    ~(ring_char f divides 3) /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
    p1 IN ring_carrier f /\
    p2 IN ring_carrier f /\
    ring_pow f p2 2 =
    ring_add f (ring_pow f p1 3)
    (ring_add f
     (ring_mul f
      (ring_div f
       (ring_sub f (ring_of_num f 1)
       (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
      (ring_pow f b 2))
     p1)
    (ring_div f
     (ring_mul f a
     (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
     (ring_of_num f 9)))
    (ring_mul f (ring_of_num f 27) (ring_pow f b 3))))
    ==> ring_sub f (ring_mul f b p1) (ring_div f a (ring_of_num f 3)) IN
        ring_carrier f /\
        ring_mul f b p2 IN ring_carrier f /\
        ring_mul f b (ring_pow f (ring_mul f b p2) 2) =
        ring_add f
        (ring_pow f
         (ring_sub f (ring_mul f b p1) (ring_div f a (ring_of_num f 3)))
        3)
        (ring_add f
         (ring_mul f a
         (ring_pow f
          (ring_sub f (ring_mul f b p1) (ring_div f a (ring_of_num f 3)))
         2))
        (ring_sub f (ring_mul f b p1) (ring_div f a (ring_of_num f 3)))) [sufficient3] by REPEAT STRIP_TAC, branch, branch2, branch3;
  qed by REWRITE_TAC [FIELD_CHAR_NOT23], sufficient3;
  forall (f :(A)ring) a b.
      (field (f :(A)ring) /\
       ~(ring_char (f :(A)ring) = 2) /\
       ~(ring_char (f :(A)ring) = 3) /\
       a IN ring_carrier (f :(A)ring) /\
       b IN ring_carrier (f :(A)ring) /\
       ~(b = ring_0 (f :(A)ring)) /\
       weierstrass_curve (wcurve_of_mcurve ((f :(A)ring),a,b)) NONE
       ==> montgomery_curve ((f :(A)ring),a,b)
           (montgomery_of_weierstrass ((f :(A)ring),a,b) NONE)) /\
      (forall p1 p2.
           field (f :(A)ring) /\
           ~(ring_char (f :(A)ring) = 2) /\
           ~(ring_char (f :(A)ring) = 3) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           ~(b = ring_0 (f :(A)ring)) /\
           weierstrass_curve (wcurve_of_mcurve ((f :(A)ring),a,b))
           (SOME (p1,p2))
           ==> montgomery_curve ((f :(A)ring),a,b)
               (montgomery_of_weierstrass ((f :(A)ring),a,b)
               (SOME (p1,p2)))) [sufficient] by REWRITE_TAC
    [montgomery_curve;
    weierstrass_curve;
    montgomery_of_weierstrass;
    wcurve_of_mcurve], sufficient2;
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM], sufficient;
|miz}));;

let WEIERSTRASS_OF_MONTGOMERY_NEG = Miz3_inline.prove
 (`!f (a:A) b p.
        field f /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f) /\
        montgomery_curve(f,a,b) p
        ==> weierstrass_of_montgomery(f,a,b) (montgomery_neg(f,a,b) p) =
            weierstrass_neg (wcurve_of_mcurve(f,a,b))
                            (weierstrass_of_montgomery(f,a,b) p)`,
  ("@binding:EC/montwe.ml:113:4:WEIERSTRASS_OF_MONTGOMERY_NEG:0", {miz|!(f:(A)ring) a b p. (field f /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
~(b = ring_0 f) /\
montgomery_curve (f,a,b) p
==> weierstrass_of_montgomery (f,a,b) (montgomery_neg (f,a,b) p) =
    weierstrass_neg (wcurve_of_mcurve (f,a,b))
    (weierstrass_of_montgomery (f,a,b) p))
proof
  forall (f :(A)ring) a b p1 p2.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 3) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring)) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 2) =
      ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
      (ring_add (f :(A)ring)
       (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
      p1)
      ==> SOME
          (ring_div (f :(A)ring)
           (ring_add (f :(A)ring) p1
           (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
           b,
           ring_div (f :(A)ring) (ring_neg (f :(A)ring) p2) b) =
          SOME
          (ring_div (f :(A)ring)
           (ring_add (f :(A)ring) p1
           (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
           b,
           ring_neg (f :(A)ring) (ring_div (f :(A)ring) p2 b)) [sufficient2]
  proof
    let f be (A)ring;
    let a b p1 p2 be A;
    field f /\
    ~(ring_char f divides 3) /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
    p1 IN ring_carrier f /\
    p2 IN ring_carrier f /\
    ring_mul f b (ring_pow f p2 2) =
    ring_add f (ring_pow f p1 3)
    (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)
    ==> ring_div f (ring_neg f p2) b = ring_neg f (ring_div f p2 b) [sufficient3]
    proof
      assume field f /\
      ~(ring_char f divides 3) /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      ~(b = ring_0 f) /\
      p1 IN ring_carrier f /\
      p2 IN ring_carrier f /\
      ring_mul f b (ring_pow f p2 2) =
      ring_add f (ring_pow f p1 3)
      (ring_add f (ring_mul f a (ring_pow f p1 2)) p1) [hyp];
      field f [part] by MESON_TAC, hyp;
      ~(ring_char f divides 3) [part2] by MESON_TAC, hyp;
      a IN ring_carrier f [part3] by MESON_TAC, hyp;
      b IN ring_carrier f [part4] by MESON_TAC, hyp;
      ~(b = ring_0 f) [part5] by MESON_TAC, hyp;
      p1 IN ring_carrier f [part6] by MESON_TAC, hyp;
      p2 IN ring_carrier f [part7] by MESON_TAC, hyp;
      ring_mul f b (ring_pow f p2 2) =
      ring_add f (ring_pow f p1 3)
      (ring_add f (ring_mul f a (ring_pow f p1 2)) p1) [part8] by MESON_TAC, hyp;
    qed by FIELD_TAC, part, part2, part3, part4, part5, part6, part7, part8;
  qed by REWRITE_TAC [option_INJ; PAIR_EQ; FIELD_CHAR_NOT3], sufficient3;
  forall (f :(A)ring) a b.
      (field (f :(A)ring) /\
       ~(ring_char (f :(A)ring) = 3) /\
       a IN ring_carrier (f :(A)ring) /\
       b IN ring_carrier (f :(A)ring) /\
       ~(b = ring_0 (f :(A)ring)) /\
       montgomery_curve ((f :(A)ring),a,b) NONE
       ==> weierstrass_of_montgomery ((f :(A)ring),a,b)
           (montgomery_neg ((f :(A)ring),a,b) NONE) =
           weierstrass_neg (wcurve_of_mcurve ((f :(A)ring),a,b))
           (weierstrass_of_montgomery ((f :(A)ring),a,b) NONE)) /\
      (forall p1 p2.
           field (f :(A)ring) /\
           ~(ring_char (f :(A)ring) = 3) /\
           a IN ring_carrier (f :(A)ring) /\
           b IN ring_carrier (f :(A)ring) /\
           ~(b = ring_0 (f :(A)ring)) /\
           montgomery_curve ((f :(A)ring),a,b) (SOME (p1,p2))
           ==> weierstrass_of_montgomery ((f :(A)ring),a,b)
               (montgomery_neg ((f :(A)ring),a,b) (SOME (p1,p2))) =
               weierstrass_neg (wcurve_of_mcurve ((f :(A)ring),a,b))
               (weierstrass_of_montgomery ((f :(A)ring),a,b)
               (SOME (p1,p2)))) [sufficient] by REWRITE_TAC
    [montgomery_curve;
    weierstrass_of_montgomery;
    montgomery_of_weierstrass;
    wcurve_of_mcurve;
    montgomery_neg;
    weierstrass_neg], sufficient2;
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM], sufficient;
|miz}));;

let WEIERSTRASS_OF_MONTGOMERY_ADD = Miz3_inline.prove
 (`!f (a:A) b p q.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f) /\
        montgomery_curve(f,a,b) p /\ montgomery_curve(f,a,b) q
        ==> weierstrass_of_montgomery(f,a,b) (montgomery_add(f,a,b) p q) =
            weierstrass_add (wcurve_of_mcurve(f,a,b))
                            (weierstrass_of_montgomery(f,a,b) p)
                            (weierstrass_of_montgomery(f,a,b) q)`,
  ("@binding:EC/montwe.ml:130:4:WEIERSTRASS_OF_MONTGOMERY_ADD:0", {miz|!(f :(A)ring) a b p q.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    ~(ring_char (f :(A)ring) = 3) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    ~(b = ring_0 (f :(A)ring)) /\
    montgomery_curve ((f :(A)ring),a,b) p /\
    montgomery_curve ((f :(A)ring),a,b) q
    ==> weierstrass_of_montgomery ((f :(A)ring),a,b)
        (montgomery_add ((f :(A)ring),a,b) p q) =
        weierstrass_add (wcurve_of_mcurve ((f :(A)ring),a,b))
        (weierstrass_of_montgomery ((f :(A)ring),a,b) p)
        (weierstrass_of_montgomery ((f :(A)ring),a,b) q) [1]
proof
  !p2' p2 p1' p1 a b (f :(A)ring).
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      ~(ring_char (f :(A)ring) = 3) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring)) /\
      (p1 IN ring_carrier (f :(A)ring) /\
       p2 IN ring_carrier (f :(A)ring) /\
       ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 2) =
       ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
       (ring_add (f :(A)ring)
        (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
       p1)) /\
      p1' IN ring_carrier (f :(A)ring) /\
      p2' IN ring_carrier (f :(A)ring) /\
      ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2' 2) =
      ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1' 3)
      (ring_add (f :(A)ring)
       (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1' 2))
      p1')
      ==> weierstrass_of_montgomery ((f :(A)ring),a,b)
          (if p1 = p1'
           then if p2 = p2' /\ ~(p2 = ring_0 (f :(A)ring))
                then let l =
                         ring_div (f :(A)ring)
                         (ring_add (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 3)
                          (ring_pow (f :(A)ring) p1 2))
                         (ring_add (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 2)
                          (ring_mul (f :(A)ring) a p1))
                         (ring_of_num (f :(A)ring) 1)))
                         (ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                         (ring_mul (f :(A)ring) b p2)) in
                     let x3 =
                         ring_sub (f :(A)ring)
                         (ring_sub (f :(A)ring)
                          (ring_mul (f :(A)ring) b
                          (ring_pow (f :(A)ring) l 2))
                         a)
                         (ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                         p1) in
                     let y3 =
                         ring_sub (f :(A)ring)
                         (ring_mul (f :(A)ring) l
                         (ring_sub (f :(A)ring) p1 x3))
                         p2 in
                     SOME (x3,y3)
                else NONE
           else let l =
                    ring_div (f :(A)ring)
                    (ring_sub (f :(A)ring) p2' p2)
                    (ring_sub (f :(A)ring) p1' p1) in
                let x3 =
                    ring_sub (f :(A)ring)
                    (ring_sub (f :(A)ring)
                     (ring_mul (f :(A)ring) b
                     (ring_pow (f :(A)ring) l 2))
                    a)
                    (ring_add (f :(A)ring) p1 p1') in
                let y3 =
                    ring_sub (f :(A)ring)
                    (ring_mul (f :(A)ring) l
                    (ring_sub (f :(A)ring) p1 x3))
                    p2 in
                SOME (x3,y3)) =
          (if ring_div (f :(A)ring)
              (ring_add (f :(A)ring) p1
              (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
              b =
              ring_div (f :(A)ring)
              (ring_add (f :(A)ring) p1'
              (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
              b
           then if ring_div (f :(A)ring) p2 b =
                   ring_div (f :(A)ring) p2' b /\
                   ~(ring_div (f :(A)ring) p2 b = ring_0 (f :(A)ring))
                then let m =
                         ring_div (f :(A)ring)
                         (ring_add (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 3)
                          (ring_pow (f :(A)ring)
                           (ring_div (f :(A)ring)
                            (ring_add (f :(A)ring) p1
                            (ring_div (f :(A)ring) a
                            (ring_of_num (f :(A)ring) 3)))
                           b)
                          2))
                         (ring_div (f :(A)ring)
                          (ring_sub (f :(A)ring)
                           (ring_of_num (f :(A)ring) 1)
                          (ring_div (f :(A)ring)
                           (ring_pow (f :(A)ring) a 2)
                          (ring_of_num (f :(A)ring) 3)))
                         (ring_pow (f :(A)ring) b 2)))
                         (ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                         (ring_div (f :(A)ring) p2 b)) in
                     let x3 =
                         ring_sub (f :(A)ring)
                         (ring_pow (f :(A)ring) m 2)
                         (ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                         (ring_div (f :(A)ring)
                          (ring_add (f :(A)ring) p1
                          (ring_div (f :(A)ring) a
                          (ring_of_num (f :(A)ring) 3)))
                         b)) in
                     let y3 =
                         ring_sub (f :(A)ring)
                         (ring_mul (f :(A)ring) m
                         (ring_sub (f :(A)ring)
                          (ring_div (f :(A)ring)
                           (ring_add (f :(A)ring) p1
                           (ring_div (f :(A)ring) a
                           (ring_of_num (f :(A)ring) 3)))
                          b)
                         x3))
                         (ring_div (f :(A)ring) p2 b) in
                     SOME (x3,y3)
                else NONE
           else let m =
                    ring_div (f :(A)ring)
                    (ring_sub (f :(A)ring)
                     (ring_div (f :(A)ring) p2' b)
                    (ring_div (f :(A)ring) p2 b))
                    (ring_sub (f :(A)ring)
                     (ring_div (f :(A)ring)
                      (ring_add (f :(A)ring) p1'
                      (ring_div (f :(A)ring) a
                      (ring_of_num (f :(A)ring) 3)))
                     b)
                    (ring_div (f :(A)ring)
                     (ring_add (f :(A)ring) p1
                     (ring_div (f :(A)ring) a
                     (ring_of_num (f :(A)ring) 3)))
                    b)) in
                let x3 =
                    ring_sub (f :(A)ring) (ring_pow (f :(A)ring) m 2)
                    (ring_add (f :(A)ring)
                     (ring_div (f :(A)ring)
                      (ring_add (f :(A)ring) p1
                      (ring_div (f :(A)ring) a
                      (ring_of_num (f :(A)ring) 3)))
                     b)
                    (ring_div (f :(A)ring)
                     (ring_add (f :(A)ring) p1'
                     (ring_div (f :(A)ring) a
                     (ring_of_num (f :(A)ring) 3)))
                    b)) in
                let y3 =
                    ring_sub (f :(A)ring)
                    (ring_mul (f :(A)ring) m
                    (ring_sub (f :(A)ring)
                     (ring_div (f :(A)ring)
                      (ring_add (f :(A)ring) p1
                      (ring_div (f :(A)ring) a
                      (ring_of_num (f :(A)ring) 3)))
                     b)
                    x3))
                    (ring_div (f :(A)ring) p2 b) in
                SOME (x3,y3)) [2]
  proof
    let p2' p2 p1' p1 a b be A;
    let f be (A)ring;
    ~(ring_div f p2' b = ring_0 f)
    ==> p2 = p2' /\ ~(p2 = ring_0 f)
    ==> p1 = p1'
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
    p1' IN ring_carrier f /\
    p2' IN ring_carrier f /\
    ring_mul f b (ring_pow f p2' 2) =
    ring_add f (ring_pow f p1' 3)
    (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
    ==> weierstrass_of_montgomery (f,a,b)
    (let l =
    ring_div f
    (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
    (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
    (ring_of_num f 1)))
    (ring_mul f (ring_of_num f 2) (ring_mul f b p2')) in
    let x3 =
    ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
    (ring_mul f (ring_of_num f 2) p1') in
    let y3 = ring_sub f (ring_mul f l (ring_sub f p1' x3)) p2' in
    SOME (x3,y3)) =
    (let m =
    ring_div f
    (ring_add f
    (ring_mul f (ring_of_num f 3)
    (ring_pow f
     (ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b)
    2))
    (ring_div f
    (ring_sub f (ring_of_num f 1)
    (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
    (ring_pow f b 2)))
    (ring_mul f (ring_of_num f 2) (ring_div f p2' b)) in
    let x3 =
    ring_sub f (ring_pow f m 2)
    (ring_mul f (ring_of_num f 2)
    (ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b)) in
    let y3 =
    ring_sub f
    (ring_mul f m
    (ring_sub f
    (ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b)
    x3))
    (ring_div f p2' b) in
    SOME (x3,y3)) [3]
    proof
      assume ~(ring_div f p2' b = ring_0 f) [4];
      assume p2 = p2' /\ ~(p2 = ring_0 f) [5];
      assume p1 = p1' [6];
      !l m x3' y3' x3 y3.
          ring_sub f (ring_mul f l (ring_sub f p1' x3')) p2' = y3'
          ==> ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
              (ring_mul f (ring_of_num f 2) p1') =
              x3'
          ==> ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
              (ring_add f
               (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
              (ring_of_num f 1)))
              (ring_mul f (ring_of_num f 2) (ring_mul f b p2')) =
              l
          ==> ring_sub f
              (ring_mul f m
              (ring_sub f
               (ring_div f
                (ring_add f p1' (ring_div f a (ring_of_num f 3)))
               b)
              x3))
              (ring_div f p2' b) =
              y3
          ==> ring_sub f (ring_pow f m 2)
              (ring_mul f (ring_of_num f 2)
              (ring_div f
               (ring_add f p1' (ring_div f a (ring_of_num f 3)))
              b)) =
              x3
          ==> ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_div f
                 (ring_add f p1' (ring_div f a (ring_of_num f 3)))
                b)
               2))
              (ring_div f
               (ring_sub f (ring_of_num f 1)
               (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
              (ring_pow f b 2)))
              (ring_mul f (ring_of_num f 2) (ring_div f p2' b)) =
              m
          ==> field f /\
              ~num_divides (ring_char f) 2 /\
              ~num_divides (ring_char f) 3 /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              ~(b = ring_0 f) /\
              p1' IN ring_carrier f /\
              p2' IN ring_carrier f /\
              ring_mul f b (ring_pow f p2' 2) =
              ring_add f (ring_pow f p1' 3)
              (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
          ==> weierstrass_of_montgomery (f,a,b) (SOME (x3',y3')) =
              SOME (x3,y3) [7]
      proof
        let l m x3' y3' x3 y3 be A;
        assume ring_sub f (ring_mul f l (ring_sub f p1' x3')) p2' = y3' [8];
        assume ring_sub f
               (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
               (ring_mul f (ring_of_num f 2) p1') =
               x3' [9];
        assume ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
               (ring_add f
                (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
               (ring_of_num f 1)))
               (ring_mul f (ring_of_num f 2) (ring_mul f b p2')) =
               l [10];
        assume ring_sub f
               (ring_mul f m
               (ring_sub f
                (ring_div f
                 (ring_add f p1' (ring_div f a (ring_of_num f 3)))
                b)
               x3))
               (ring_div f p2' b) =
               y3 [11];
        assume ring_sub f (ring_pow f m 2)
               (ring_mul f (ring_of_num f 2)
               (ring_div f
                (ring_add f p1' (ring_div f a (ring_of_num f 3)))
               b)) =
               x3 [12];
        assume ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3)
                (ring_pow f
                 (ring_div f
                  (ring_add f p1' (ring_div f a (ring_of_num f 3)))
                 b)
                2))
               (ring_div f
                (ring_sub f (ring_of_num f 1)
                (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
               (ring_pow f b 2)))
               (ring_mul f (ring_of_num f 2) (ring_div f p2' b)) =
               m [13];
        ring_mul f b (ring_pow f p2' 2) =
        ring_add f (ring_pow f p1' 3)
        (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
        ==> p2' IN ring_carrier f
        ==> p1' IN ring_carrier f
        ==> ~(b = ring_0 f)
        ==> b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> ~num_divides (ring_char f) 3
        ==> ~num_divides (ring_char f) 2
        ==> field f
        ==> ring_div f
            (ring_add f x3' (ring_div f a (ring_of_num f 3)))
            b =
            x3 [14]
        proof
          assume ring_mul f b (ring_pow f p2' 2) =
                 ring_add f (ring_pow f p1' 3)
                 (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1') [15];
          assume p2' IN ring_carrier f [16];
          assume p1' IN ring_carrier f [17];
          assume ~(b = ring_0 f) [18];
          assume b IN ring_carrier f [19];
          assume a IN ring_carrier f [20];
          assume ~num_divides (ring_char f) 3 [21];
          assume ~num_divides (ring_char f) 2 [22];
          assume field f [23];
          !z''''''' z'''''' z''''' z'''' z''' z'' z' z.
              z''''''' IN ring_carrier f
              ==> z'''''' IN ring_carrier f
              ==> z''''' IN ring_carrier f
              ==> z'''' IN ring_carrier f
              ==> z''' IN ring_carrier f
              ==> z'' IN ring_carrier f
              ==> z' IN ring_carrier f
              ==> z IN ring_carrier f
              ==> p1 IN ring_carrier f
              ==> p2 IN ring_carrier f
              ==> m IN ring_carrier f
              ==> x3 IN ring_carrier f
              ==> y3 IN ring_carrier f
              ==> l IN ring_carrier f
              ==> x3' IN ring_carrier f
              ==> y3' IN ring_carrier f
              ==> ~num_divides (ring_char f) 6 [24]
          proof
            let z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
            assume z''''''' IN ring_carrier f [25];
            assume z'''''' IN ring_carrier f [26];
            assume z''''' IN ring_carrier f [27];
            assume z'''' IN ring_carrier f [28];
            assume z''' IN ring_carrier f [29];
            assume z'' IN ring_carrier f [30];
            assume z' IN ring_carrier f [31];
            assume z IN ring_carrier f [32];
            assume p1 IN ring_carrier f [33];
            assume p2 IN ring_carrier f [34];
            assume m IN ring_carrier f [35];
            assume x3 IN ring_carrier f [36];
            assume y3 IN ring_carrier f [37];
            assume l IN ring_carrier f [38];
            assume x3' IN ring_carrier f [39];
            assume y3' IN ring_carrier f [40];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),23,22,21,20,19,17,16,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIELD_TAC),6,5,4,13,12,11,10,9,8,23,22,21,20,19,18,17,16,15,24;
        ring_mul f b (ring_pow f p2' 2) =
        ring_add f (ring_pow f p1' 3)
        (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
        ==> p2' IN ring_carrier f
        ==> p1' IN ring_carrier f
        ==> ~(b = ring_0 f)
        ==> b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> ~num_divides (ring_char f) 3
        ==> ~num_divides (ring_char f) 2
        ==> field f
        ==> ring_div f y3' b = y3 [41]
        proof
          assume ring_mul f b (ring_pow f p2' 2) =
                 ring_add f (ring_pow f p1' 3)
                 (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1') [42];
          assume p2' IN ring_carrier f [43];
          assume p1' IN ring_carrier f [44];
          assume ~(b = ring_0 f) [45];
          assume b IN ring_carrier f [46];
          assume a IN ring_carrier f [47];
          assume ~num_divides (ring_char f) 3 [48];
          assume ~num_divides (ring_char f) 2 [49];
          assume field f [50];
          !z''''''' z'''''' z''''' z'''' z''' z'' z' z.
              z''''''' IN ring_carrier f
              ==> z'''''' IN ring_carrier f
              ==> z''''' IN ring_carrier f
              ==> z'''' IN ring_carrier f
              ==> z''' IN ring_carrier f
              ==> z'' IN ring_carrier f
              ==> z' IN ring_carrier f
              ==> z IN ring_carrier f
              ==> p1 IN ring_carrier f
              ==> p2 IN ring_carrier f
              ==> m IN ring_carrier f
              ==> x3 IN ring_carrier f
              ==> y3 IN ring_carrier f
              ==> l IN ring_carrier f
              ==> x3' IN ring_carrier f
              ==> y3' IN ring_carrier f
              ==> ~num_divides (ring_char f) 6 [51]
          proof
            let z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
            assume z''''''' IN ring_carrier f [52];
            assume z'''''' IN ring_carrier f [53];
            assume z''''' IN ring_carrier f [54];
            assume z'''' IN ring_carrier f [55];
            assume z''' IN ring_carrier f [56];
            assume z'' IN ring_carrier f [57];
            assume z' IN ring_carrier f [58];
            assume z IN ring_carrier f [59];
            assume p1 IN ring_carrier f [60];
            assume p2 IN ring_carrier f [61];
            assume m IN ring_carrier f [62];
            assume x3 IN ring_carrier f [63];
            assume y3 IN ring_carrier f [64];
            assume l IN ring_carrier f [65];
            assume x3' IN ring_carrier f [66];
            assume y3' IN ring_carrier f [67];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),50,49,48,47,46,44,43,67,66,65,64,63,62,61,60,59,58,57,56,55,54,53,52;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIELD_TAC),6,5,4,13,12,11,10,9,8,50,49,48,47,46,45,44,43,42,51;
        field f /\
        ~num_divides (ring_char f) 2 /\
        ~num_divides (ring_char f) 3 /\
        a IN ring_carrier f /\
        b IN ring_carrier f /\
        ~(b = ring_0 f) /\
        p1' IN ring_carrier f /\
        p2' IN ring_carrier f /\
        ring_mul f b (ring_pow f p2' 2) =
        ring_add f (ring_pow f p1' 3)
        (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
        ==> ring_div f
            (ring_add f x3' (ring_div f a (ring_of_num f 3)))
            b =
            x3 /\
            ring_div f y3' b = y3 [68]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,13,12,11,10,9,8,14,41;
        field f /\
        ~num_divides (ring_char f) 2 /\
        ~num_divides (ring_char f) 3 /\
        a IN ring_carrier f /\
        b IN ring_carrier f /\
        ~(b = ring_0 f) /\
        p1' IN ring_carrier f /\
        p2' IN ring_carrier f /\
        ring_mul f b (ring_pow f p2' 2) =
        ring_add f (ring_pow f p1' 3)
        (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
        ==> SOME
            (ring_div f
             (ring_add f x3' (ring_div f a (ring_of_num f 3)))
             b,
             ring_div f y3' b) =
            SOME (x3,y3) [69]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_INJ; option_DISTINCT; PAIR_EQ]),6,5,4,13,12,11,10,9,8,68;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [montgomery_of_weierstrass; weierstrass_of_montgomery]),6,5,4,13,12,11,10,9,8,69;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,7;
    ring_div f p2' b = ring_0 f
    ==> p2 = p2' /\ ~(p2 = ring_0 f)
    ==> p1 = p1'
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
    p1' IN ring_carrier f /\
    p2' IN ring_carrier f /\
    ring_mul f b (ring_pow f p2' 2) =
    ring_add f (ring_pow f p1' 3)
    (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
    ==> weierstrass_of_montgomery (f,a,b)
    (let l =
    ring_div f
    (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
    (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
    (ring_of_num f 1)))
    (ring_mul f (ring_of_num f 2) (ring_mul f b p2')) in
    let x3 =
    ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
    (ring_mul f (ring_of_num f 2) p1') in
    let y3 = ring_sub f (ring_mul f l (ring_sub f p1' x3)) p2' in
    SOME (x3,y3)) =
    NONE [70]
    proof
      assume ring_div f p2' b = ring_0 f [71];
      assume p2 = p2' /\ ~(p2 = ring_0 f) [72];
      assume p1 = p1' [73];
      !l x3 y3.
          ring_sub f (ring_mul f l (ring_sub f p1' x3)) p2' = y3
          ==> ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
              (ring_mul f (ring_of_num f 2) p1') =
              x3
          ==> ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
              (ring_add f
               (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
              (ring_of_num f 1)))
              (ring_mul f (ring_of_num f 2) (ring_mul f b p2')) =
              l
          ==> field f /\
              ~num_divides (ring_char f) 2 /\
              ~num_divides (ring_char f) 3 /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              ~(b = ring_0 f) /\
              p1' IN ring_carrier f /\
              p2' IN ring_carrier f /\
              ring_mul f b (ring_pow f p2' 2) =
              ring_add f (ring_pow f p1' 3)
              (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
          ==> weierstrass_of_montgomery (f,a,b) (SOME (x3,y3)) = NONE [74]
      proof
        let l x3 y3 be A;
        assume ring_sub f (ring_mul f l (ring_sub f p1' x3)) p2' = y3 [75];
        assume ring_sub f
               (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
               (ring_mul f (ring_of_num f 2) p1') =
               x3 [76];
        assume ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
               (ring_add f
                (ring_mul f (ring_of_num f 2) (ring_mul f a p1'))
               (ring_of_num f 1)))
               (ring_mul f (ring_of_num f 2) (ring_mul f b p2')) =
               l [77];
        ring_mul f b (ring_pow f p2' 2) =
        ring_add f (ring_pow f p1' 3)
        (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
        ==> p2' IN ring_carrier f
        ==> p1' IN ring_carrier f
        ==> ~(b = ring_0 f)
        ==> b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> ~num_divides (ring_char f) 3
        ==> ~num_divides (ring_char f) 2
        ==> field f
        ==> F [78]
        proof
          assume ring_mul f b (ring_pow f p2' 2) =
                 ring_add f (ring_pow f p1' 3)
                 (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1') [79];
          assume p2' IN ring_carrier f [80];
          assume p1' IN ring_carrier f [81];
          assume ~(b = ring_0 f) [82];
          assume b IN ring_carrier f [83];
          assume a IN ring_carrier f [84];
          assume ~num_divides (ring_char f) 3 [85];
          assume ~num_divides (ring_char f) 2 [86];
          assume field f [87];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),73,72,71,77,76,75,87,86,85,84,83,82,81,80,79;
        ~(field f /\
          ~num_divides (ring_char f) 2 /\
          ~num_divides (ring_char f) 3 /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          ~(b = ring_0 f) /\
          p1' IN ring_carrier f /\
          p2' IN ring_carrier f /\
          ring_mul f b (ring_pow f p2' 2) =
          ring_add f (ring_pow f p1' 3)
          (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')) [88]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),73,72,71,77,76,75,78;
        field f /\
        ~num_divides (ring_char f) 2 /\
        ~num_divides (ring_char f) 3 /\
        a IN ring_carrier f /\
        b IN ring_carrier f /\
        ~(b = ring_0 f) /\
        p1' IN ring_carrier f /\
        p2' IN ring_carrier f /\
        ring_mul f b (ring_pow f p2' 2) =
        ring_add f (ring_pow f p1' 3)
        (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
        ==> SOME
            (ring_div f
             (ring_add f x3 (ring_div f a (ring_of_num f 3)))
             b,
             ring_div f y3 b) =
            NONE [89]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_INJ; option_DISTINCT; PAIR_EQ]),73,72,71,77,76,75,88;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [montgomery_of_weierstrass; weierstrass_of_montgomery]),73,72,71,77,76,75,89;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT LET_TAC),73,72,71,74;
    ring_div f p2 b = ring_div f p2' b /\ ~(ring_div f p2 b = ring_0 f)
    ==> ~(p2 = p2' /\ ~(p2 = ring_0 f))
    ==> p1 = p1'
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
    (p1' IN ring_carrier f /\
    p2 IN ring_carrier f /\
    ring_mul f b (ring_pow f p2 2) =
    ring_add f (ring_pow f p1' 3)
    (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')) /\
    p1' IN ring_carrier f /\
    p2' IN ring_carrier f /\
    ring_mul f b (ring_pow f p2' 2) =
    ring_add f (ring_pow f p1' 3)
    (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
    ==> NONE =
    (let m =
    ring_div f
    (ring_add f
    (ring_mul f (ring_of_num f 3)
    (ring_pow f
     (ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b)
    2))
    (ring_div f
    (ring_sub f (ring_of_num f 1)
    (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
    (ring_pow f b 2)))
    (ring_mul f (ring_of_num f 2) (ring_div f p2' b)) in
    let x3 =
    ring_sub f (ring_pow f m 2)
    (ring_mul f (ring_of_num f 2)
    (ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b)) in
    let y3 =
    ring_sub f
    (ring_mul f m
    (ring_sub f
    (ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b)
    x3))
    (ring_div f p2' b) in
    SOME (x3,y3)) [90]
    proof
      assume ring_div f p2 b = ring_div f p2' b /\
             ~(ring_div f p2 b = ring_0 f) [91];
      assume ~(p2 = p2' /\ ~(p2 = ring_0 f)) [92];
      assume p1 = p1' [93];
      !m x3 y3.
          ring_sub f
          (ring_mul f m
          (ring_sub f
           (ring_div f
            (ring_add f p1' (ring_div f a (ring_of_num f 3)))
           b)
          x3))
          (ring_div f p2' b) =
          y3
          ==> ring_sub f (ring_pow f m 2)
              (ring_mul f (ring_of_num f 2)
              (ring_div f
               (ring_add f p1' (ring_div f a (ring_of_num f 3)))
              b)) =
              x3
          ==> ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_div f
                 (ring_add f p1' (ring_div f a (ring_of_num f 3)))
                b)
               2))
              (ring_div f
               (ring_sub f (ring_of_num f 1)
               (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
              (ring_pow f b 2)))
              (ring_mul f (ring_of_num f 2) (ring_div f p2' b)) =
              m
          ==> field f /\
              ~num_divides (ring_char f) 2 /\
              ~num_divides (ring_char f) 3 /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              ~(b = ring_0 f) /\
              (p1' IN ring_carrier f /\
               p2 IN ring_carrier f /\
               ring_mul f b (ring_pow f p2 2) =
               ring_add f (ring_pow f p1' 3)
               (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')) /\
              p1' IN ring_carrier f /\
              p2' IN ring_carrier f /\
              ring_mul f b (ring_pow f p2' 2) =
              ring_add f (ring_pow f p1' 3)
              (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
          ==> NONE = SOME (x3,y3) [94]
      proof
        let m x3 y3 be A;
        assume ring_sub f
               (ring_mul f m
               (ring_sub f
                (ring_div f
                 (ring_add f p1' (ring_div f a (ring_of_num f 3)))
                b)
               x3))
               (ring_div f p2' b) =
               y3 [95];
        assume ring_sub f (ring_pow f m 2)
               (ring_mul f (ring_of_num f 2)
               (ring_div f
                (ring_add f p1' (ring_div f a (ring_of_num f 3)))
               b)) =
               x3 [96];
        assume ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3)
                (ring_pow f
                 (ring_div f
                  (ring_add f p1' (ring_div f a (ring_of_num f 3)))
                 b)
                2))
               (ring_div f
                (ring_sub f (ring_of_num f 1)
                (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
               (ring_pow f b 2)))
               (ring_mul f (ring_of_num f 2) (ring_div f p2' b)) =
               m [97];
        ring_mul f b (ring_pow f p2' 2) =
        ring_add f (ring_pow f p1' 3)
        (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
        ==> p2' IN ring_carrier f
        ==> ring_mul f b (ring_pow f p2 2) =
            ring_add f (ring_pow f p1' 3)
            (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
        ==> p2 IN ring_carrier f
        ==> p1' IN ring_carrier f
        ==> ~(b = ring_0 f)
        ==> b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> ~num_divides (ring_char f) 3
        ==> ~num_divides (ring_char f) 2
        ==> field f
        ==> F [98]
        proof
          assume ring_mul f b (ring_pow f p2' 2) =
                 ring_add f (ring_pow f p1' 3)
                 (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1') [99];
          assume p2' IN ring_carrier f [100];
          assume ring_mul f b (ring_pow f p2 2) =
                 ring_add f (ring_pow f p1' 3)
                 (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1') [101];
          assume p2 IN ring_carrier f [102];
          assume p1' IN ring_carrier f [103];
          assume ~(b = ring_0 f) [104];
          assume b IN ring_carrier f [105];
          assume a IN ring_carrier f [106];
          assume ~num_divides (ring_char f) 3 [107];
          assume ~num_divides (ring_char f) 2 [108];
          assume field f [109];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),93,92,91,97,96,95,109,108,107,106,105,104,103,102,101,100,99;
        ~(field f /\
          ~num_divides (ring_char f) 2 /\
          ~num_divides (ring_char f) 3 /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          ~(b = ring_0 f) /\
          (p1' IN ring_carrier f /\
           p2 IN ring_carrier f /\
           ring_mul f b (ring_pow f p2 2) =
           ring_add f (ring_pow f p1' 3)
           (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')) /\
          p1' IN ring_carrier f /\
          p2' IN ring_carrier f /\
          ring_mul f b (ring_pow f p2' 2) =
          ring_add f (ring_pow f p1' 3)
          (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')) [110]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),93,92,91,97,96,95,98;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_INJ; option_DISTINCT; PAIR_EQ]),93,92,91,97,96,95,110;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT LET_TAC),93,92,91,94;
    ring_div f p2 b = ring_div f p2' b /\ ~(ring_div f p2 b = ring_0 f)
    ==> ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b =
    ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b
    ==> ~(p1 = p1')
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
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
    ==> weierstrass_of_montgomery (f,a,b)
    (let l = ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
    let x3 =
    ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
    (ring_add f p1 p1') in
    let y3 = ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 in SOME (x3,y3)) =
    (let m =
    ring_div f
    (ring_add f
    (ring_mul f (ring_of_num f 3)
    (ring_pow f
     (ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b)
    2))
    (ring_div f
    (ring_sub f (ring_of_num f 1)
    (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
    (ring_pow f b 2)))
    (ring_mul f (ring_of_num f 2) (ring_div f p2' b)) in
    let x3 =
    ring_sub f (ring_pow f m 2)
    (ring_mul f (ring_of_num f 2)
    (ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b)) in
    let y3 =
    ring_sub f
    (ring_mul f m
    (ring_sub f
    (ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b)
    x3))
    (ring_div f p2' b) in
    SOME (x3,y3)) [111]
    proof
      assume ring_div f p2 b = ring_div f p2' b /\
             ~(ring_div f p2 b = ring_0 f) [112];
      assume ring_div f
             (ring_add f p1 (ring_div f a (ring_of_num f 3)))
             b =
             ring_div f
             (ring_add f p1' (ring_div f a (ring_of_num f 3)))
             b [113];
      assume ~(p1 = p1') [114];
      !l m x3' y3' x3 y3.
          ring_sub f (ring_mul f l (ring_sub f p1 x3')) p2 = y3'
          ==> ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
              (ring_add f p1 p1') =
              x3'
          ==> ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) = l
          ==> ring_sub f
              (ring_mul f m
              (ring_sub f
               (ring_div f
                (ring_add f p1' (ring_div f a (ring_of_num f 3)))
               b)
              x3))
              (ring_div f p2' b) =
              y3
          ==> ring_sub f (ring_pow f m 2)
              (ring_mul f (ring_of_num f 2)
              (ring_div f
               (ring_add f p1' (ring_div f a (ring_of_num f 3)))
              b)) =
              x3
          ==> ring_div f
              (ring_add f
               (ring_mul f (ring_of_num f 3)
               (ring_pow f
                (ring_div f
                 (ring_add f p1' (ring_div f a (ring_of_num f 3)))
                b)
               2))
              (ring_div f
               (ring_sub f (ring_of_num f 1)
               (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
              (ring_pow f b 2)))
              (ring_mul f (ring_of_num f 2) (ring_div f p2' b)) =
              m
          ==> field f /\
              ~num_divides (ring_char f) 2 /\
              ~num_divides (ring_char f) 3 /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              ~(b = ring_0 f) /\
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
          ==> weierstrass_of_montgomery (f,a,b) (SOME (x3',y3')) =
              SOME (x3,y3) [115]
      proof
        let l m x3' y3' x3 y3 be A;
        assume ring_sub f (ring_mul f l (ring_sub f p1 x3')) p2 = y3' [116];
        assume ring_sub f
               (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
               (ring_add f p1 p1') =
               x3' [117];
        assume ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) = l [118];
        assume ring_sub f
               (ring_mul f m
               (ring_sub f
                (ring_div f
                 (ring_add f p1' (ring_div f a (ring_of_num f 3)))
                b)
               x3))
               (ring_div f p2' b) =
               y3 [119];
        assume ring_sub f (ring_pow f m 2)
               (ring_mul f (ring_of_num f 2)
               (ring_div f
                (ring_add f p1' (ring_div f a (ring_of_num f 3)))
               b)) =
               x3 [120];
        assume ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3)
                (ring_pow f
                 (ring_div f
                  (ring_add f p1' (ring_div f a (ring_of_num f 3)))
                 b)
                2))
               (ring_div f
                (ring_sub f (ring_of_num f 1)
                (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
               (ring_pow f b 2)))
               (ring_mul f (ring_of_num f 2) (ring_div f p2' b)) =
               m [121];
        ring_mul f b (ring_pow f p2' 2) =
        ring_add f (ring_pow f p1' 3)
        (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
        ==> p2' IN ring_carrier f
        ==> p1' IN ring_carrier f
        ==> ring_mul f b (ring_pow f p2 2) =
            ring_add f (ring_pow f p1 3)
            (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)
        ==> p2 IN ring_carrier f
        ==> p1 IN ring_carrier f
        ==> ~(b = ring_0 f)
        ==> b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> ~num_divides (ring_char f) 3
        ==> ~num_divides (ring_char f) 2
        ==> field f
        ==> ring_div f
            (ring_add f x3' (ring_div f a (ring_of_num f 3)))
            b =
            x3 [122]
        proof
          assume ring_mul f b (ring_pow f p2' 2) =
                 ring_add f (ring_pow f p1' 3)
                 (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1') [123];
          assume p2' IN ring_carrier f [124];
          assume p1' IN ring_carrier f [125];
          assume ring_mul f b (ring_pow f p2 2) =
                 ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f a (ring_pow f p1 2)) p1) [126];
          assume p2 IN ring_carrier f [127];
          assume p1 IN ring_carrier f [128];
          assume ~(b = ring_0 f) [129];
          assume b IN ring_carrier f [130];
          assume a IN ring_carrier f [131];
          assume ~num_divides (ring_char f) 3 [132];
          assume ~num_divides (ring_char f) 2 [133];
          assume field f [134];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),114,113,112,121,120,119,118,117,116,134,133,132,131,130,129,128,127,126,125,124,123;
        ring_mul f b (ring_pow f p2' 2) =
        ring_add f (ring_pow f p1' 3)
        (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
        ==> p2' IN ring_carrier f
        ==> p1' IN ring_carrier f
        ==> ring_mul f b (ring_pow f p2 2) =
            ring_add f (ring_pow f p1 3)
            (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)
        ==> p2 IN ring_carrier f
        ==> p1 IN ring_carrier f
        ==> ~(b = ring_0 f)
        ==> b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> ~num_divides (ring_char f) 3
        ==> ~num_divides (ring_char f) 2
        ==> field f
        ==> ring_div f y3' b = y3 [135]
        proof
          assume ring_mul f b (ring_pow f p2' 2) =
                 ring_add f (ring_pow f p1' 3)
                 (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1') [136];
          assume p2' IN ring_carrier f [137];
          assume p1' IN ring_carrier f [138];
          assume ring_mul f b (ring_pow f p2 2) =
                 ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f a (ring_pow f p1 2)) p1) [139];
          assume p2 IN ring_carrier f [140];
          assume p1 IN ring_carrier f [141];
          assume ~(b = ring_0 f) [142];
          assume b IN ring_carrier f [143];
          assume a IN ring_carrier f [144];
          assume ~num_divides (ring_char f) 3 [145];
          assume ~num_divides (ring_char f) 2 [146];
          assume field f [147];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),114,113,112,121,120,119,118,117,116,147,146,145,144,143,142,141,140,139,138,137,136;
        field f /\
        ~num_divides (ring_char f) 2 /\
        ~num_divides (ring_char f) 3 /\
        a IN ring_carrier f /\
        b IN ring_carrier f /\
        ~(b = ring_0 f) /\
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
        ==> ring_div f
            (ring_add f x3' (ring_div f a (ring_of_num f 3)))
            b =
            x3 /\
            ring_div f y3' b = y3 [148]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),114,113,112,121,120,119,118,117,116,122,135;
        field f /\
        ~num_divides (ring_char f) 2 /\
        ~num_divides (ring_char f) 3 /\
        a IN ring_carrier f /\
        b IN ring_carrier f /\
        ~(b = ring_0 f) /\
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
        ==> SOME
            (ring_div f
             (ring_add f x3' (ring_div f a (ring_of_num f 3)))
             b,
             ring_div f y3' b) =
            SOME (x3,y3) [149]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_INJ; option_DISTINCT; PAIR_EQ]),114,113,112,121,120,119,118,117,116,148;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [montgomery_of_weierstrass; weierstrass_of_montgomery]),114,113,112,121,120,119,118,117,116,149;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT LET_TAC),114,113,112,115;
    ~(ring_div f p2 b = ring_div f p2' b /\ ~(ring_div f p2 b = ring_0 f))
    ==> ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b =
    ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b
    ==> ~(p1 = p1')
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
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
    ==> weierstrass_of_montgomery (f,a,b)
    (let l = ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
    let x3 =
    ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
    (ring_add f p1 p1') in
    let y3 = ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 in SOME (x3,y3)) =
    NONE [150]
    proof
      assume ~(ring_div f p2 b = ring_div f p2' b /\
               ~(ring_div f p2 b = ring_0 f)) [151];
      assume ring_div f
             (ring_add f p1 (ring_div f a (ring_of_num f 3)))
             b =
             ring_div f
             (ring_add f p1' (ring_div f a (ring_of_num f 3)))
             b [152];
      assume ~(p1 = p1') [153];
      !l x3 y3.
          ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 = y3
          ==> ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
              (ring_add f p1 p1') =
              x3
          ==> ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) = l
          ==> field f /\
              ~num_divides (ring_char f) 2 /\
              ~num_divides (ring_char f) 3 /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              ~(b = ring_0 f) /\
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
          ==> weierstrass_of_montgomery (f,a,b) (SOME (x3,y3)) = NONE [154]
      proof
        let l x3 y3 be A;
        assume ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 = y3 [155];
        assume ring_sub f
               (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
               (ring_add f p1 p1') =
               x3 [156];
        assume ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) = l [157];
        ring_mul f b (ring_pow f p2' 2) =
        ring_add f (ring_pow f p1' 3)
        (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
        ==> p2' IN ring_carrier f
        ==> p1' IN ring_carrier f
        ==> ring_mul f b (ring_pow f p2 2) =
            ring_add f (ring_pow f p1 3)
            (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)
        ==> p2 IN ring_carrier f
        ==> p1 IN ring_carrier f
        ==> ~(b = ring_0 f)
        ==> b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> ~num_divides (ring_char f) 3
        ==> ~num_divides (ring_char f) 2
        ==> field f
        ==> F [158]
        proof
          assume ring_mul f b (ring_pow f p2' 2) =
                 ring_add f (ring_pow f p1' 3)
                 (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1') [159];
          assume p2' IN ring_carrier f [160];
          assume p1' IN ring_carrier f [161];
          assume ring_mul f b (ring_pow f p2 2) =
                 ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f a (ring_pow f p1 2)) p1) [162];
          assume p2 IN ring_carrier f [163];
          assume p1 IN ring_carrier f [164];
          assume ~(b = ring_0 f) [165];
          assume b IN ring_carrier f [166];
          assume a IN ring_carrier f [167];
          assume ~num_divides (ring_char f) 3 [168];
          assume ~num_divides (ring_char f) 2 [169];
          assume field f [170];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),153,152,151,157,156,155,170,169,168,167,166,165,164,163,162,161,160,159;
        ~(field f /\
          ~num_divides (ring_char f) 2 /\
          ~num_divides (ring_char f) 3 /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          ~(b = ring_0 f) /\
          (p1 IN ring_carrier f /\
           p2 IN ring_carrier f /\
           ring_mul f b (ring_pow f p2 2) =
           ring_add f (ring_pow f p1 3)
           (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)) /\
          p1' IN ring_carrier f /\
          p2' IN ring_carrier f /\
          ring_mul f b (ring_pow f p2' 2) =
          ring_add f (ring_pow f p1' 3)
          (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')) [171]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),153,152,151,157,156,155,158;
        field f /\
        ~num_divides (ring_char f) 2 /\
        ~num_divides (ring_char f) 3 /\
        a IN ring_carrier f /\
        b IN ring_carrier f /\
        ~(b = ring_0 f) /\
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
        ==> SOME
            (ring_div f
             (ring_add f x3 (ring_div f a (ring_of_num f 3)))
             b,
             ring_div f y3 b) =
            NONE [172]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_INJ; option_DISTINCT; PAIR_EQ]),153,152,151,157,156,155,171;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [montgomery_of_weierstrass; weierstrass_of_montgomery]),153,152,151,157,156,155,172;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT LET_TAC),153,152,151,154;
    ~(ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b =
    ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b)
    ==> ~(p1 = p1')
    ==> field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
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
    ==> weierstrass_of_montgomery (f,a,b)
    (let l = ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
    let x3 =
    ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
    (ring_add f p1 p1') in
    let y3 = ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 in SOME (x3,y3)) =
    (let m =
    ring_div f (ring_sub f (ring_div f p2' b) (ring_div f p2 b))
    (ring_sub f
    (ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b)
    (ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b)) in
    let x3 =
    ring_sub f (ring_pow f m 2)
    (ring_add f
    (ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b)
    (ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b)) in
    let y3 =
    ring_sub f
    (ring_mul f m
    (ring_sub f
    (ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b)
    x3))
    (ring_div f p2 b) in
    SOME (x3,y3)) [173]
    proof
      assume ~(ring_div f
               (ring_add f p1 (ring_div f a (ring_of_num f 3)))
               b =
               ring_div f
               (ring_add f p1' (ring_div f a (ring_of_num f 3)))
               b) [174];
      assume ~(p1 = p1') [175];
      !l m x3' y3' x3 y3.
          ring_sub f (ring_mul f l (ring_sub f p1 x3')) p2 = y3'
          ==> ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
              (ring_add f p1 p1') =
              x3'
          ==> ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) = l
          ==> ring_sub f
              (ring_mul f m
              (ring_sub f
               (ring_div f
                (ring_add f p1 (ring_div f a (ring_of_num f 3)))
               b)
              x3))
              (ring_div f p2 b) =
              y3
          ==> ring_sub f (ring_pow f m 2)
              (ring_add f
               (ring_div f
                (ring_add f p1 (ring_div f a (ring_of_num f 3)))
               b)
              (ring_div f
               (ring_add f p1' (ring_div f a (ring_of_num f 3)))
              b)) =
              x3
          ==> ring_div f
              (ring_sub f (ring_div f p2' b) (ring_div f p2 b))
              (ring_sub f
               (ring_div f
                (ring_add f p1' (ring_div f a (ring_of_num f 3)))
               b)
              (ring_div f
               (ring_add f p1 (ring_div f a (ring_of_num f 3)))
              b)) =
              m
          ==> field f /\
              ~num_divides (ring_char f) 2 /\
              ~num_divides (ring_char f) 3 /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              ~(b = ring_0 f) /\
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
          ==> weierstrass_of_montgomery (f,a,b) (SOME (x3',y3')) =
              SOME (x3,y3) [176]
      proof
        let l m x3' y3' x3 y3 be A;
        assume ring_sub f (ring_mul f l (ring_sub f p1 x3')) p2 = y3' [177];
        assume ring_sub f
               (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
               (ring_add f p1 p1') =
               x3' [178];
        assume ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) = l [179];
        assume ring_sub f
               (ring_mul f m
               (ring_sub f
                (ring_div f
                 (ring_add f p1 (ring_div f a (ring_of_num f 3)))
                b)
               x3))
               (ring_div f p2 b) =
               y3 [180];
        assume ring_sub f (ring_pow f m 2)
               (ring_add f
                (ring_div f
                 (ring_add f p1 (ring_div f a (ring_of_num f 3)))
                b)
               (ring_div f
                (ring_add f p1' (ring_div f a (ring_of_num f 3)))
               b)) =
               x3 [181];
        assume ring_div f
               (ring_sub f (ring_div f p2' b) (ring_div f p2 b))
               (ring_sub f
                (ring_div f
                 (ring_add f p1' (ring_div f a (ring_of_num f 3)))
                b)
               (ring_div f
                (ring_add f p1 (ring_div f a (ring_of_num f 3)))
               b)) =
               m [182];
        ring_mul f b (ring_pow f p2' 2) =
        ring_add f (ring_pow f p1' 3)
        (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
        ==> p2' IN ring_carrier f
        ==> p1' IN ring_carrier f
        ==> ring_mul f b (ring_pow f p2 2) =
            ring_add f (ring_pow f p1 3)
            (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)
        ==> p2 IN ring_carrier f
        ==> p1 IN ring_carrier f
        ==> ~(b = ring_0 f)
        ==> b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> ~num_divides (ring_char f) 3
        ==> ~num_divides (ring_char f) 2
        ==> field f
        ==> ring_div f
            (ring_add f x3' (ring_div f a (ring_of_num f 3)))
            b =
            x3 [183]
        proof
          assume ring_mul f b (ring_pow f p2' 2) =
                 ring_add f (ring_pow f p1' 3)
                 (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1') [184];
          assume p2' IN ring_carrier f [185];
          assume p1' IN ring_carrier f [186];
          assume ring_mul f b (ring_pow f p2 2) =
                 ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f a (ring_pow f p1 2)) p1) [187];
          assume p2 IN ring_carrier f [188];
          assume p1 IN ring_carrier f [189];
          assume ~(b = ring_0 f) [190];
          assume b IN ring_carrier f [191];
          assume a IN ring_carrier f [192];
          assume ~num_divides (ring_char f) 3 [193];
          assume ~num_divides (ring_char f) 2 [194];
          assume field f [195];
          !z''''''' z'''''' z''''' z'''' z''' z'' z' z.
              z''''''' IN ring_carrier f
              ==> z'''''' IN ring_carrier f
              ==> z''''' IN ring_carrier f
              ==> z'''' IN ring_carrier f
              ==> z''' IN ring_carrier f
              ==> z'' IN ring_carrier f
              ==> z' IN ring_carrier f
              ==> z IN ring_carrier f
              ==> m IN ring_carrier f
              ==> x3 IN ring_carrier f
              ==> y3 IN ring_carrier f
              ==> l IN ring_carrier f
              ==> x3' IN ring_carrier f
              ==> y3' IN ring_carrier f
              ==> ~num_divides (ring_char f) 12 [196]
          proof
            let z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
            assume z''''''' IN ring_carrier f [197];
            assume z'''''' IN ring_carrier f [198];
            assume z''''' IN ring_carrier f [199];
            assume z'''' IN ring_carrier f [200];
            assume z''' IN ring_carrier f [201];
            assume z'' IN ring_carrier f [202];
            assume z' IN ring_carrier f [203];
            assume z IN ring_carrier f [204];
            assume m IN ring_carrier f [205];
            assume x3 IN ring_carrier f [206];
            assume y3 IN ring_carrier f [207];
            assume l IN ring_carrier f [208];
            assume x3' IN ring_carrier f [209];
            assume y3' IN ring_carrier f [210];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),195,194,193,192,191,189,188,186,185,210,209,208,207,206,205,204,203,202,201,200,199,198,197;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIELD_TAC),175,174,182,181,180,179,178,177,195,194,193,192,191,190,189,188,187,186,185,184,196;
        ring_mul f b (ring_pow f p2' 2) =
        ring_add f (ring_pow f p1' 3)
        (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1')
        ==> p2' IN ring_carrier f
        ==> p1' IN ring_carrier f
        ==> ring_mul f b (ring_pow f p2 2) =
            ring_add f (ring_pow f p1 3)
            (ring_add f (ring_mul f a (ring_pow f p1 2)) p1)
        ==> p2 IN ring_carrier f
        ==> p1 IN ring_carrier f
        ==> ~(b = ring_0 f)
        ==> b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> ~num_divides (ring_char f) 3
        ==> ~num_divides (ring_char f) 2
        ==> field f
        ==> ring_div f y3' b = y3 [211]
        proof
          assume ring_mul f b (ring_pow f p2' 2) =
                 ring_add f (ring_pow f p1' 3)
                 (ring_add f (ring_mul f a (ring_pow f p1' 2)) p1') [212];
          assume p2' IN ring_carrier f [213];
          assume p1' IN ring_carrier f [214];
          assume ring_mul f b (ring_pow f p2 2) =
                 ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f a (ring_pow f p1 2)) p1) [215];
          assume p2 IN ring_carrier f [216];
          assume p1 IN ring_carrier f [217];
          assume ~(b = ring_0 f) [218];
          assume b IN ring_carrier f [219];
          assume a IN ring_carrier f [220];
          assume ~num_divides (ring_char f) 3 [221];
          assume ~num_divides (ring_char f) 2 [222];
          assume field f [223];
          !z''''''' z'''''' z''''' z'''' z''' z'' z' z.
              z''''''' IN ring_carrier f
              ==> z'''''' IN ring_carrier f
              ==> z''''' IN ring_carrier f
              ==> z'''' IN ring_carrier f
              ==> z''' IN ring_carrier f
              ==> z'' IN ring_carrier f
              ==> z' IN ring_carrier f
              ==> z IN ring_carrier f
              ==> m IN ring_carrier f
              ==> x3 IN ring_carrier f
              ==> y3 IN ring_carrier f
              ==> l IN ring_carrier f
              ==> x3' IN ring_carrier f
              ==> y3' IN ring_carrier f
              ==> ~num_divides (ring_char f) 12 [224]
          proof
            let z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
            assume z''''''' IN ring_carrier f [225];
            assume z'''''' IN ring_carrier f [226];
            assume z''''' IN ring_carrier f [227];
            assume z'''' IN ring_carrier f [228];
            assume z''' IN ring_carrier f [229];
            assume z'' IN ring_carrier f [230];
            assume z' IN ring_carrier f [231];
            assume z IN ring_carrier f [232];
            assume m IN ring_carrier f [233];
            assume x3 IN ring_carrier f [234];
            assume y3 IN ring_carrier f [235];
            assume l IN ring_carrier f [236];
            assume x3' IN ring_carrier f [237];
            assume y3' IN ring_carrier f [238];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),223,222,221,220,219,217,216,214,213,238,237,236,235,234,233,232,231,230,229,228,227,226,225;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIELD_TAC),175,174,182,181,180,179,178,177,223,222,221,220,219,218,217,216,215,214,213,212,224;
        field f /\
        ~num_divides (ring_char f) 2 /\
        ~num_divides (ring_char f) 3 /\
        a IN ring_carrier f /\
        b IN ring_carrier f /\
        ~(b = ring_0 f) /\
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
        ==> ring_div f
            (ring_add f x3' (ring_div f a (ring_of_num f 3)))
            b =
            x3 /\
            ring_div f y3' b = y3 [239]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),175,174,182,181,180,179,178,177,183,211;
        field f /\
        ~num_divides (ring_char f) 2 /\
        ~num_divides (ring_char f) 3 /\
        a IN ring_carrier f /\
        b IN ring_carrier f /\
        ~(b = ring_0 f) /\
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
        ==> SOME
            (ring_div f
             (ring_add f x3' (ring_div f a (ring_of_num f 3)))
             b,
             ring_div f y3' b) =
            SOME (x3,y3) [240]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_INJ; option_DISTINCT; PAIR_EQ]),175,174,182,181,180,179,178,177,239;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [montgomery_of_weierstrass; weierstrass_of_montgomery]),175,174,182,181,180,179,178,177,240;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT LET_TAC),175,174,176;
    field f /\
    ~num_divides (ring_char f) 2 /\
    ~num_divides (ring_char f) 3 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    ~(b = ring_0 f) /\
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
    ==> weierstrass_of_montgomery (f,a,b)
    (if p1 = p1'
     then if p2 = p2' /\ ~(p2 = ring_0 f)
     then let l =
             ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
             (ring_add f
              (ring_mul f (ring_of_num f 2) (ring_mul f a p1))
             (ring_of_num f 1)))
             (ring_mul f (ring_of_num f 2) (ring_mul f b p2)) in
         let x3 =
             ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
             (ring_mul f (ring_of_num f 2) p1) in
         let y3 = ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 in
         SOME (x3,y3)
     else NONE
     else let l = ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
    let x3 =
        ring_sub f (ring_sub f (ring_mul f b (ring_pow f l 2)) a)
        (ring_add f p1 p1') in
    let y3 = ring_sub f (ring_mul f l (ring_sub f p1 x3)) p2 in
    SOME (x3,y3)) =
    (if ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b =
    ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3))) b
     then if ring_div f p2 b = ring_div f p2' b /\
       ~(ring_div f p2 b = ring_0 f)
     then let m =
             ring_div f
             (ring_add f
              (ring_mul f (ring_of_num f 3)
              (ring_pow f
               (ring_div f
                (ring_add f p1 (ring_div f a (ring_of_num f 3)))
               b)
              2))
             (ring_div f
              (ring_sub f (ring_of_num f 1)
              (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
             (ring_pow f b 2)))
             (ring_mul f (ring_of_num f 2) (ring_div f p2 b)) in
         let x3 =
             ring_sub f (ring_pow f m 2)
             (ring_mul f (ring_of_num f 2)
             (ring_div f
              (ring_add f p1 (ring_div f a (ring_of_num f 3)))
             b)) in
         let y3 =
             ring_sub f
             (ring_mul f m
             (ring_sub f
              (ring_div f
               (ring_add f p1 (ring_div f a (ring_of_num f 3)))
              b)
             x3))
             (ring_div f p2 b) in
         SOME (x3,y3)
     else NONE
     else let m =
        ring_div f (ring_sub f (ring_div f p2' b) (ring_div f p2 b))
        (ring_sub f
         (ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3)))
         b)
        (ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3))) b)) in
    let x3 =
        ring_sub f (ring_pow f m 2)
        (ring_add f
         (ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3)))
         b)
        (ring_div f (ring_add f p1' (ring_div f a (ring_of_num f 3)))
        b)) in
    let y3 =
        ring_sub f
        (ring_mul f m
        (ring_sub f
         (ring_div f (ring_add f p1 (ring_div f a (ring_of_num f 3)))
         b)
        x3))
        (ring_div f p2 b) in
    SOME (x3,y3)) [241]
      by MIZ3_HOL_BRANCHES [] 6 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [weierstrass_of_montgomery]))),3,70,90,111,150,173;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FIELD_CHAR_NOT23]),241;
  !(f :(A)ring) a b p1 p2 p1' p2'.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      ~(ring_char (f :(A)ring) = 3) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      ~(b = ring_0 (f :(A)ring)) /\
      (p1 IN ring_carrier (f :(A)ring) /\
       p2 IN ring_carrier (f :(A)ring) /\
       ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2 2) =
       ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
       (ring_add (f :(A)ring)
        (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1 2))
       p1)) /\
      p1' IN ring_carrier (f :(A)ring) /\
      p2' IN ring_carrier (f :(A)ring) /\
      ring_mul (f :(A)ring) b (ring_pow (f :(A)ring) p2' 2) =
      ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1' 3)
      (ring_add (f :(A)ring)
       (ring_mul (f :(A)ring) a (ring_pow (f :(A)ring) p1' 2))
      p1')
      ==> weierstrass_of_montgomery ((f :(A)ring),a,b)
          (if p1 = p1'
           then if p2 = p2' /\ ~(p2 = ring_0 (f :(A)ring))
                then let l =
                         ring_div (f :(A)ring)
                         (ring_add (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 3)
                          (ring_pow (f :(A)ring) p1 2))
                         (ring_add (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 2)
                          (ring_mul (f :(A)ring) a p1))
                         (ring_of_num (f :(A)ring) 1)))
                         (ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                         (ring_mul (f :(A)ring) b p2)) in
                     let x3 =
                         ring_sub (f :(A)ring)
                         (ring_sub (f :(A)ring)
                          (ring_mul (f :(A)ring) b
                          (ring_pow (f :(A)ring) l 2))
                         a)
                         (ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                         p1) in
                     let y3 =
                         ring_sub (f :(A)ring)
                         (ring_mul (f :(A)ring) l
                         (ring_sub (f :(A)ring) p1 x3))
                         p2 in
                     SOME (x3,y3)
                else NONE
           else let l =
                    ring_div (f :(A)ring)
                    (ring_sub (f :(A)ring) p2' p2)
                    (ring_sub (f :(A)ring) p1' p1) in
                let x3 =
                    ring_sub (f :(A)ring)
                    (ring_sub (f :(A)ring)
                     (ring_mul (f :(A)ring) b
                     (ring_pow (f :(A)ring) l 2))
                    a)
                    (ring_add (f :(A)ring) p1 p1') in
                let y3 =
                    ring_sub (f :(A)ring)
                    (ring_mul (f :(A)ring) l
                    (ring_sub (f :(A)ring) p1 x3))
                    p2 in
                SOME (x3,y3)) =
          (if ring_div (f :(A)ring)
              (ring_add (f :(A)ring) p1
              (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
              b =
              ring_div (f :(A)ring)
              (ring_add (f :(A)ring) p1'
              (ring_div (f :(A)ring) a (ring_of_num (f :(A)ring) 3)))
              b
           then if ring_div (f :(A)ring) p2 b =
                   ring_div (f :(A)ring) p2' b /\
                   ~(ring_div (f :(A)ring) p2 b = ring_0 (f :(A)ring))
                then let m =
                         ring_div (f :(A)ring)
                         (ring_add (f :(A)ring)
                          (ring_mul (f :(A)ring)
                           (ring_of_num (f :(A)ring) 3)
                          (ring_pow (f :(A)ring)
                           (ring_div (f :(A)ring)
                            (ring_add (f :(A)ring) p1
                            (ring_div (f :(A)ring) a
                            (ring_of_num (f :(A)ring) 3)))
                           b)
                          2))
                         (ring_div (f :(A)ring)
                          (ring_sub (f :(A)ring)
                           (ring_of_num (f :(A)ring) 1)
                          (ring_div (f :(A)ring)
                           (ring_pow (f :(A)ring) a 2)
                          (ring_of_num (f :(A)ring) 3)))
                         (ring_pow (f :(A)ring) b 2)))
                         (ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                         (ring_div (f :(A)ring) p2 b)) in
                     let x3 =
                         ring_sub (f :(A)ring)
                         (ring_pow (f :(A)ring) m 2)
                         (ring_mul (f :(A)ring)
                          (ring_of_num (f :(A)ring) 2)
                         (ring_div (f :(A)ring)
                          (ring_add (f :(A)ring) p1
                          (ring_div (f :(A)ring) a
                          (ring_of_num (f :(A)ring) 3)))
                         b)) in
                     let y3 =
                         ring_sub (f :(A)ring)
                         (ring_mul (f :(A)ring) m
                         (ring_sub (f :(A)ring)
                          (ring_div (f :(A)ring)
                           (ring_add (f :(A)ring) p1
                           (ring_div (f :(A)ring) a
                           (ring_of_num (f :(A)ring) 3)))
                          b)
                         x3))
                         (ring_div (f :(A)ring) p2 b) in
                     SOME (x3,y3)
                else NONE
           else let m =
                    ring_div (f :(A)ring)
                    (ring_sub (f :(A)ring)
                     (ring_div (f :(A)ring) p2' b)
                    (ring_div (f :(A)ring) p2 b))
                    (ring_sub (f :(A)ring)
                     (ring_div (f :(A)ring)
                      (ring_add (f :(A)ring) p1'
                      (ring_div (f :(A)ring) a
                      (ring_of_num (f :(A)ring) 3)))
                     b)
                    (ring_div (f :(A)ring)
                     (ring_add (f :(A)ring) p1
                     (ring_div (f :(A)ring) a
                     (ring_of_num (f :(A)ring) 3)))
                    b)) in
                let x3 =
                    ring_sub (f :(A)ring) (ring_pow (f :(A)ring) m 2)
                    (ring_add (f :(A)ring)
                     (ring_div (f :(A)ring)
                      (ring_add (f :(A)ring) p1
                      (ring_div (f :(A)ring) a
                      (ring_of_num (f :(A)ring) 3)))
                     b)
                    (ring_div (f :(A)ring)
                     (ring_add (f :(A)ring) p1'
                     (ring_div (f :(A)ring) a
                     (ring_of_num (f :(A)ring) 3)))
                    b)) in
                let y3 =
                    ring_sub (f :(A)ring)
                    (ring_mul (f :(A)ring) m
                    (ring_sub (f :(A)ring)
                     (ring_div (f :(A)ring)
                      (ring_add (f :(A)ring) p1
                      (ring_div (f :(A)ring) a
                      (ring_of_num (f :(A)ring) 3)))
                     b)
                    x3))
                    (ring_div (f :(A)ring) p2 b) in
                SOME (x3,y3)) [242]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !(f :(A)ring) a b.
      ((field (f :(A)ring) /\
        ~(ring_char (f :(A)ring) = 2) /\
        ~(ring_char (f :(A)ring) = 3) /\
        a IN ring_carrier (f :(A)ring) /\
        b IN ring_carrier (f :(A)ring) /\
        ~(b = ring_0 (f :(A)ring)) /\
        montgomery_curve ((f :(A)ring),a,b) NONE
        ==> weierstrass_of_montgomery ((f :(A)ring),a,b)
            (montgomery_add ((f :(A)ring),a,b) NONE NONE) =
            weierstrass_add (wcurve_of_mcurve ((f :(A)ring),a,b))
            (weierstrass_of_montgomery ((f :(A)ring),a,b) NONE)
            (weierstrass_of_montgomery ((f :(A)ring),a,b) NONE)) /\
       (!p1 p2.
            field (f :(A)ring) /\
            ~(ring_char (f :(A)ring) = 2) /\
            ~(ring_char (f :(A)ring) = 3) /\
            a IN ring_carrier (f :(A)ring) /\
            b IN ring_carrier (f :(A)ring) /\
            ~(b = ring_0 (f :(A)ring)) /\
            montgomery_curve ((f :(A)ring),a,b) NONE /\
            montgomery_curve ((f :(A)ring),a,b) (SOME (p1,p2))
            ==> weierstrass_of_montgomery ((f :(A)ring),a,b)
                (montgomery_add ((f :(A)ring),a,b) NONE (SOME (p1,p2))) =
                weierstrass_add (wcurve_of_mcurve ((f :(A)ring),a,b))
                (weierstrass_of_montgomery ((f :(A)ring),a,b) NONE)
                (weierstrass_of_montgomery ((f :(A)ring),a,b)
                (SOME (p1,p2))))) /\
      (!p1 p2.
           (field (f :(A)ring) /\
            ~(ring_char (f :(A)ring) = 2) /\
            ~(ring_char (f :(A)ring) = 3) /\
            a IN ring_carrier (f :(A)ring) /\
            b IN ring_carrier (f :(A)ring) /\
            ~(b = ring_0 (f :(A)ring)) /\
            montgomery_curve ((f :(A)ring),a,b) (SOME (p1,p2)) /\
            montgomery_curve ((f :(A)ring),a,b) NONE
            ==> weierstrass_of_montgomery ((f :(A)ring),a,b)
                (montgomery_add ((f :(A)ring),a,b) (SOME (p1,p2)) NONE) =
                weierstrass_add (wcurve_of_mcurve ((f :(A)ring),a,b))
                (weierstrass_of_montgomery ((f :(A)ring),a,b)
                (SOME (p1,p2)))
                (weierstrass_of_montgomery ((f :(A)ring),a,b) NONE)) /\
           (!p1' p2'.
                field (f :(A)ring) /\
                ~(ring_char (f :(A)ring) = 2) /\
                ~(ring_char (f :(A)ring) = 3) /\
                a IN ring_carrier (f :(A)ring) /\
                b IN ring_carrier (f :(A)ring) /\
                ~(b = ring_0 (f :(A)ring)) /\
                montgomery_curve ((f :(A)ring),a,b) (SOME (p1,p2)) /\
                montgomery_curve ((f :(A)ring),a,b) (SOME (p1',p2'))
                ==> weierstrass_of_montgomery ((f :(A)ring),a,b)
                    (montgomery_add ((f :(A)ring),a,b) (SOME (p1,p2))
                    (SOME (p1',p2'))) =
                    weierstrass_add
                    (wcurve_of_mcurve ((f :(A)ring),a,b))
                    (weierstrass_of_montgomery ((f :(A)ring),a,b)
                    (SOME (p1,p2)))
                    (weierstrass_of_montgomery ((f :(A)ring),a,b)
                    (SOME (p1',p2'))))) [243] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [montgomery_curve;
  weierstrass_of_montgomery;
  montgomery_of_weierstrass;
  wcurve_of_mcurve;
  montgomery_add;
  weierstrass_add]),242;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM]),243;
|miz}));;

let GROUP_ISOMORPHISMS_MONTGOMERY_WEIERSTRASS_GROUP = Miz3_inline.prove
 (`!f a (b:A).
      field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
      a IN ring_carrier f /\ b IN ring_carrier f /\
      montgomery_nonsingular(f,a,b)
      ==> group_isomorphisms
           (montgomery_group(f,a,b),weierstrass_group(wcurve_of_mcurve(f,a,b)))
           (weierstrass_of_montgomery(f,a,b),
            montgomery_of_weierstrass(f,a,b))`,
  ("@binding:EC/montwe.ml:153:4:GROUP_ISOMORPHISMS_MONTGOMERY_WEIERSTRASS_GROUP:0", {miz|!(f:(A)ring) a b. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_nonsingular (f,a,b)
==> group_isomorphisms
    (montgomery_group (f,a,b),
     weierstrass_group (wcurve_of_mcurve (f,a,b)))
    (weierstrass_of_montgomery (f,a,b),
     montgomery_of_weierstrass (f,a,b)))
proof
  let f be (A)ring;
  let a b be A;
  assume field f /\
  ~(ring_char f = 2) /\
  ~(ring_char f = 3) /\
  a IN ring_carrier f /\
  b IN ring_carrier f /\
  montgomery_nonsingular (f,a,b) [hyp];
  field f /\
  ~(ring_char f = 2) /\
  ~(ring_char f = 3) /\
  ring_div f
  (ring_sub f (ring_of_num f 1)
  (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
  (ring_pow f b 2) IN
  ring_carrier f /\
  ring_div f
  (ring_mul f a
  (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
  (ring_of_num f 9)))
  (ring_mul f (ring_of_num f 27) (ring_pow f b 3)) IN
  ring_carrier f /\
  weierstrass_nonsingular (wcurve_of_mcurve (f,a,b)) [first]
  proof
    ring_div f
    (ring_sub f (ring_of_num f 1)
    (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
    (ring_pow f b 2) IN
    ring_carrier f /\
    ring_div f
    (ring_mul f a
    (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
    (ring_of_num f 9)))
    (ring_mul f (ring_of_num f 27) (ring_pow f b 3)) IN
    ring_carrier f [sufficient3]
    proof
      thus ring_div f
      (ring_sub f (ring_of_num f 1)
      (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
      (ring_pow f b 2) IN
      ring_carrier f by RING_CARRIER_TAC, hyp;
      thus ring_div f
      (ring_mul f a
      (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
      (ring_of_num f 9)))
      (ring_mul f (ring_of_num f 27) (ring_pow f b 3)) IN
      ring_carrier f by RING_CARRIER_TAC, hyp;
    end;
  qed by ASM_SIMP_TAC [WCURVE_OF_MCURVE_NONSINGULAR], hyp, sufficient3;
  group_carrier (weierstrass_group (wcurve_of_mcurve (f,a,b))) =
  weierstrass_curve (wcurve_of_mcurve (f,a,b)) /\
  group_id (weierstrass_group (wcurve_of_mcurve (f,a,b))) = NONE /\
  group_inv (weierstrass_group (wcurve_of_mcurve (f,a,b))) =
  weierstrass_neg (wcurve_of_mcurve (f,a,b)) /\
  group_mul (weierstrass_group (wcurve_of_mcurve (f,a,b))) =
  weierstrass_add (wcurve_of_mcurve (f,a,b))
  ==> group_isomorphisms
      (montgomery_group (f,a,b),
       weierstrass_group (wcurve_of_mcurve (f,a,b)))
      (weierstrass_of_montgomery (f,a,b),
       montgomery_of_weierstrass (f,a,b)) [second]
  proof
    assume group_carrier (weierstrass_group (wcurve_of_mcurve (f,a,b))) =
    weierstrass_curve (wcurve_of_mcurve (f,a,b)) /\
    group_id (weierstrass_group (wcurve_of_mcurve (f,a,b))) = NONE /\
    group_inv (weierstrass_group (wcurve_of_mcurve (f,a,b))) =
    weierstrass_neg (wcurve_of_mcurve (f,a,b)) /\
    group_mul (weierstrass_group (wcurve_of_mcurve (f,a,b))) =
    weierstrass_add (wcurve_of_mcurve (f,a,b)) [hyp2];
    group_carrier (montgomery_group (f,a,b)) = montgomery_curve (f,a,b) /\
    group_id (montgomery_group (f,a,b)) = NONE /\
    group_inv (montgomery_group (f,a,b)) = montgomery_neg (f,a,b) /\
    group_mul (montgomery_group (f,a,b)) = montgomery_add (f,a,b)
    ==> group_isomorphisms
        (montgomery_group (f,a,b),
         weierstrass_group (wcurve_of_mcurve (f,a,b)))
        (weierstrass_of_montgomery (f,a,b),
         montgomery_of_weierstrass (f,a,b)) [sufficient5]
    proof
      assume group_carrier (montgomery_group (f,a,b)) = montgomery_curve (f,a,b) /\
      group_id (montgomery_group (f,a,b)) = NONE /\
      group_inv (montgomery_group (f,a,b)) = montgomery_neg (f,a,b) /\
      group_mul (montgomery_group (f,a,b)) = montgomery_add (f,a,b) [hyp3];
      now [sufficient9]
        assume ~(b = ring_0 f) /\ ~(ring_pow f a 2 = ring_of_num f 4) [hyp4];
        thus ((forall x.
              montgomery_curve (f,a,b) x
              ==> weierstrass_curve (wcurve_of_mcurve (f,a,b))
                  (weierstrass_of_montgomery (f,a,b) x)) /\
         (forall x y.
              montgomery_curve (f,a,b) x /\ montgomery_curve (f,a,b) y
              ==> weierstrass_of_montgomery (f,a,b)
                  (montgomery_add (f,a,b) x y) =
                  weierstrass_add (wcurve_of_mcurve (f,a,b))
                  (weierstrass_of_montgomery (f,a,b) x)
                  (weierstrass_of_montgomery (f,a,b) y))) /\
        (forall x.
             montgomery_curve (f,a,b) x
             ==> montgomery_of_weierstrass (f,a,b)
                 (weierstrass_of_montgomery (f,a,b) x) =
                 x) /\
        (forall y.
             weierstrass_curve (wcurve_of_mcurve (f,a,b)) y
             ==> montgomery_curve (f,a,b) (montgomery_of_weierstrass (f,a,b) y) /\
                 weierstrass_of_montgomery (f,a,b)
                 (montgomery_of_weierstrass (f,a,b) y) =
                 y)
        proof
          (forall x.
               weierstrass_curve (wcurve_of_mcurve (f,a,b)) x
               ==> weierstrass_point f x) /\
          (forall y. montgomery_curve (f,a,b) y ==> montgomery_point f y) [first2]
          proof
            ((weierstrass_curve (wcurve_of_mcurve (f,a,b)) NONE
              ==> weierstrass_point f NONE) /\
             (forall p1 p2.
                  weierstrass_curve (wcurve_of_mcurve (f,a,b)) (SOME (p1,p2))
                  ==> weierstrass_point f (SOME (p1,p2)))) /\
            (montgomery_curve (f,a,b) NONE ==> montgomery_point f NONE) /\
            (forall p1 p2.
                 montgomery_curve (f,a,b) (SOME (p1,p2))
                 ==> montgomery_point f (SOME (p1,p2))) [sufficient10] by SIMP_TAC
              [weierstrass_curve;
              weierstrass_point;
              wcurve_of_mcurve;
              montgomery_curve;
              montgomery_point];
          qed by REWRITE_TAC [FORALL_PAIR_THM; FORALL_OPTION_THM], sufficient10;
          now [second2]
            assume forall x.
                weierstrass_curve (wcurve_of_mcurve (f,a,b)) x
                ==> weierstrass_point f x [hyp5];
            assume forall y. montgomery_curve (f,a,b) y ==> montgomery_point f y [hyp6];
            thus ((forall x.
                  montgomery_curve (f,a,b) x
                  ==> weierstrass_curve (wcurve_of_mcurve (f,a,b))
                      (weierstrass_of_montgomery (f,a,b) x)) /\
             (forall x y.
                  montgomery_curve (f,a,b) x /\ montgomery_curve (f,a,b) y
                  ==> weierstrass_of_montgomery (f,a,b)
                      (montgomery_add (f,a,b) x y) =
                      weierstrass_add (wcurve_of_mcurve (f,a,b))
                      (weierstrass_of_montgomery (f,a,b) x)
                      (weierstrass_of_montgomery (f,a,b) y))) /\
            (forall x.
                 montgomery_curve (f,a,b) x
                 ==> montgomery_of_weierstrass (f,a,b)
                     (weierstrass_of_montgomery (f,a,b) x) =
                     x) /\
            (forall y.
                 weierstrass_curve (wcurve_of_mcurve (f,a,b)) y
                 ==> montgomery_curve (f,a,b) (montgomery_of_weierstrass (f,a,b) y) /\
                     weierstrass_of_montgomery (f,a,b)
                     (montgomery_of_weierstrass (f,a,b) y) =
                     y) by ASM_SIMP_TAC
              [WEIERSTRASS_OF_MONTGOMERY;
              WEIERSTRASS_OF_MONTGOMERY_ADD;
              MONTGOMERY_OF_WEIERSTRASS;
              MONTGOMERY_OF_WEIERSTRASS_OF_MONTGOMERY;
              WEIERSTRASS_OF_MONTGOMERY_OF_WEIERSTRASS], hyp, hyp4, hyp2, hyp3, hyp5, hyp6;
          end;
        qed by SUBGOAL_THEN
          `(!x. weierstrass_curve (wcurve_of_mcurve (f,(a:A),b)) x
                 ==> weierstrass_point f x) /\
            (!y. montgomery_curve (f,a,b) y ==> montgomery_point f y)`
          STRIP_ASSUME_TAC, hyp, hyp4, hyp2, hyp3, first2, second2;
      end;
      ((forall x.
            montgomery_curve (f,a,b) x
            ==> weierstrass_curve (wcurve_of_mcurve (f,a,b))
                (weierstrass_of_montgomery (f,a,b) x)) /\
       (forall x y.
            montgomery_curve (f,a,b) x /\ montgomery_curve (f,a,b) y
            ==> weierstrass_of_montgomery (f,a,b)
                (montgomery_add (f,a,b) x y) =
                weierstrass_add (wcurve_of_mcurve (f,a,b))
                (weierstrass_of_montgomery (f,a,b) x)
                (weierstrass_of_montgomery (f,a,b) y))) /\
      (forall x.
           montgomery_curve (f,a,b) x
           ==> montgomery_of_weierstrass (f,a,b)
               (weierstrass_of_montgomery (f,a,b) x) =
               x) /\
      (forall y.
           weierstrass_curve (wcurve_of_mcurve (f,a,b)) y
           ==> montgomery_curve (f,a,b) (montgomery_of_weierstrass (f,a,b) y) /\
               weierstrass_of_montgomery (f,a,b)
               (montgomery_of_weierstrass (f,a,b) y) =
               y) [sufficient8] by RULE_ASSUM_TAC (REWRITE_RULE [montgomery_nonsingular]), hyp, hyp2, hyp3, sufficient9;
      ((forall x.
            x IN montgomery_curve (f,a,b)
            ==> weierstrass_of_montgomery (f,a,b) x IN
                weierstrass_curve (wcurve_of_mcurve (f,a,b))) /\
       (forall x y.
            x IN montgomery_curve (f,a,b) /\ y IN montgomery_curve (f,a,b)
            ==> weierstrass_of_montgomery (f,a,b)
                (montgomery_add (f,a,b) x y) =
                weierstrass_add (wcurve_of_mcurve (f,a,b))
                (weierstrass_of_montgomery (f,a,b) x)
                (weierstrass_of_montgomery (f,a,b) y))) /\
      (forall x.
           x IN montgomery_curve (f,a,b)
           ==> montgomery_of_weierstrass (f,a,b)
               (weierstrass_of_montgomery (f,a,b) x) =
               x) /\
      (forall y.
           y IN weierstrass_curve (wcurve_of_mcurve (f,a,b))
           ==> montgomery_of_weierstrass (f,a,b) y IN
               montgomery_curve (f,a,b) /\
               weierstrass_of_montgomery (f,a,b)
               (montgomery_of_weierstrass (f,a,b) y) =
               y) [sufficient7] by ASM_REWRITE_TAC [IN], hyp, hyp2, hyp3, sufficient8;
      (IMAGE (weierstrass_of_montgomery (f,a,b)) (montgomery_curve (f,a,b)) SUBSET
       weierstrass_curve (wcurve_of_mcurve (f,a,b)) /\
       (forall x y.
            x IN montgomery_curve (f,a,b) /\ y IN montgomery_curve (f,a,b)
            ==> weierstrass_of_montgomery (f,a,b)
                (montgomery_add (f,a,b) x y) =
                weierstrass_add (wcurve_of_mcurve (f,a,b))
                (weierstrass_of_montgomery (f,a,b) x)
                (weierstrass_of_montgomery (f,a,b) y))) /\
      (forall x.
           x IN montgomery_curve (f,a,b)
           ==> montgomery_of_weierstrass (f,a,b)
               (weierstrass_of_montgomery (f,a,b) x) =
               x) /\
      (forall y.
           y IN weierstrass_curve (wcurve_of_mcurve (f,a,b))
           ==> montgomery_of_weierstrass (f,a,b) y IN
               montgomery_curve (f,a,b) /\
               weierstrass_of_montgomery (f,a,b)
               (montgomery_of_weierstrass (f,a,b) y) =
               y) [sufficient6] by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE], sufficient7;
    qed by ASM_REWRITE_TAC [GROUP_ISOMORPHISMS; GROUP_HOMOMORPHISM], hyp, hyp2, hyp3, sufficient6;
    (field f /\
     ~(ring_char f = 2) /\
     a IN ring_carrier f /\
     b IN ring_carrier f /\
     montgomery_nonsingular (f,a,b)
     ==> group_carrier (montgomery_group (f,a,b)) =
         montgomery_curve (f,a,b) /\
         group_id (montgomery_group (f,a,b)) = NONE /\
         group_inv (montgomery_group (f,a,b)) = montgomery_neg (f,a,b) /\
         group_mul (montgomery_group (f,a,b)) = montgomery_add (f,a,b))
    ==> group_isomorphisms
        (montgomery_group (f,a,b),
         weierstrass_group (wcurve_of_mcurve (f,a,b)))
        (weierstrass_of_montgomery (f,a,b),
         montgomery_of_weierstrass (f,a,b)) [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient5;
  qed by MP_TAC
    (ISPECL [`f:A ring`; `a:A`; `b:A`]
       MONTGOMERY_GROUP), hyp, hyp2, sufficient4;
  (field f /\
   ~(ring_char f = 2) /\
   ~(ring_char f = 3) /\
   ring_div f
   (ring_sub f (ring_of_num f 1)
   (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
   (ring_pow f b 2) IN
   ring_carrier f /\
   ring_div f
   (ring_mul f a
   (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
   (ring_of_num f 9)))
   (ring_mul f (ring_of_num f 27) (ring_pow f b 3)) IN
   ring_carrier f /\
   weierstrass_nonsingular (wcurve_of_mcurve (f,a,b))
   ==> group_carrier (weierstrass_group (wcurve_of_mcurve (f,a,b))) =
       weierstrass_curve (wcurve_of_mcurve (f,a,b)) /\
       group_id (weierstrass_group (wcurve_of_mcurve (f,a,b))) = NONE /\
       group_inv (weierstrass_group (wcurve_of_mcurve (f,a,b))) =
       weierstrass_neg (wcurve_of_mcurve (f,a,b)) /\
       group_mul (weierstrass_group (wcurve_of_mcurve (f,a,b))) =
       weierstrass_add (wcurve_of_mcurve (f,a,b)))
  ==> group_isomorphisms
      (montgomery_group (f,a,b),
       weierstrass_group (wcurve_of_mcurve (f,a,b)))
      (weierstrass_of_montgomery (f,a,b),
       montgomery_of_weierstrass (f,a,b)) [sufficient2] by ANTS_TAC, hyp, first, second;
  (field f /\
   ~(ring_char f = 2) /\
   ~(ring_char f = 3) /\
   ring_div f
   (ring_sub f (ring_of_num f 1)
   (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
   (ring_pow f b 2) IN
   ring_carrier f /\
   ring_div f
   (ring_mul f a
   (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
   (ring_of_num f 9)))
   (ring_mul f (ring_of_num f 27) (ring_pow f b 3)) IN
   ring_carrier f /\
   weierstrass_nonsingular
   (f,
    ring_div f
    (ring_sub f (ring_of_num f 1)
    (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
    (ring_pow f b 2),
    ring_div f
    (ring_mul f a
    (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
    (ring_of_num f 9)))
    (ring_mul f (ring_of_num f 27) (ring_pow f b 3)))
   ==> group_carrier
       (weierstrass_group
       (f,
        ring_div f
        (ring_sub f (ring_of_num f 1)
        (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
        (ring_pow f b 2),
        ring_div f
        (ring_mul f a
        (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
        (ring_of_num f 9)))
        (ring_mul f (ring_of_num f 27) (ring_pow f b 3)))) =
       weierstrass_curve
       (f,
        ring_div f
        (ring_sub f (ring_of_num f 1)
        (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
        (ring_pow f b 2),
        ring_div f
        (ring_mul f a
        (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
        (ring_of_num f 9)))
        (ring_mul f (ring_of_num f 27) (ring_pow f b 3))) /\
       group_id
       (weierstrass_group
       (f,
        ring_div f
        (ring_sub f (ring_of_num f 1)
        (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
        (ring_pow f b 2),
        ring_div f
        (ring_mul f a
        (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
        (ring_of_num f 9)))
        (ring_mul f (ring_of_num f 27) (ring_pow f b 3)))) =
       NONE /\
       group_inv
       (weierstrass_group
       (f,
        ring_div f
        (ring_sub f (ring_of_num f 1)
        (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
        (ring_pow f b 2),
        ring_div f
        (ring_mul f a
        (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
        (ring_of_num f 9)))
        (ring_mul f (ring_of_num f 27) (ring_pow f b 3)))) =
       weierstrass_neg
       (f,
        ring_div f
        (ring_sub f (ring_of_num f 1)
        (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
        (ring_pow f b 2),
        ring_div f
        (ring_mul f a
        (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
        (ring_of_num f 9)))
        (ring_mul f (ring_of_num f 27) (ring_pow f b 3))) /\
       group_mul
       (weierstrass_group
       (f,
        ring_div f
        (ring_sub f (ring_of_num f 1)
        (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
        (ring_pow f b 2),
        ring_div f
        (ring_mul f a
        (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
        (ring_of_num f 9)))
        (ring_mul f (ring_of_num f 27) (ring_pow f b 3)))) =
       weierstrass_add
       (f,
        ring_div f
        (ring_sub f (ring_of_num f 1)
        (ring_div f (ring_pow f a 2) (ring_of_num f 3)))
        (ring_pow f b 2),
        ring_div f
        (ring_mul f a
        (ring_sub f (ring_mul f (ring_of_num f 2) (ring_pow f a 2))
        (ring_of_num f 9)))
        (ring_mul f (ring_of_num f 27) (ring_pow f b 3))))
  ==> group_isomorphisms
      (montgomery_group (f,a,b),
       weierstrass_group (wcurve_of_mcurve (f,a,b)))
      (weierstrass_of_montgomery (f,a,b),
       montgomery_of_weierstrass (f,a,b)) [sufficient] by REWRITE_TAC [GSYM wcurve_of_mcurve], sufficient2;
qed by MP_TAC
  (ISPECL (striplist dest_pair (rand (concl wcurve_of_mcurve)))
     WEIERSTRASS_GROUP), hyp, sufficient;
|miz}));;

let GROUP_ISOMORPHISMS_WEIERSTRASS_MONTGOMERY_GROUP = Miz3_inline.prove
 (`!f a (b:A).
      field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
      a IN ring_carrier f /\ b IN ring_carrier f /\
      montgomery_nonsingular(f,a,b)
      ==> group_isomorphisms
           (weierstrass_group(wcurve_of_mcurve(f,a,b)),montgomery_group(f,a,b))
           (montgomery_of_weierstrass(f,a,b),
            weierstrass_of_montgomery(f,a,b))`,
  ("@binding:EC/montwe.ml:188:4:GROUP_ISOMORPHISMS_WEIERSTRASS_MONTGOMERY_GROUP:0", {miz|!(f:(A)ring) a b. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_nonsingular (f,a,b)
==> group_isomorphisms
    (weierstrass_group (wcurve_of_mcurve (f,a,b)),
     montgomery_group (f,a,b))
    (montgomery_of_weierstrass (f,a,b),
     weierstrass_of_montgomery (f,a,b))) by (ONCE_REWRITE_TAC [GROUP_ISOMORPHISMS_SYM] THEN ACCEPT_TAC GROUP_ISOMORPHISMS_MONTGOMERY_WEIERSTRASS_GROUP);
|miz}));;

let ISOMORPHIC_MONTGOMERY_WEIERSTRASS_GROUP = Miz3_inline.prove
 (`!f a (b:A).
      field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
      a IN ring_carrier f /\ b IN ring_carrier f /\
      montgomery_nonsingular(f,a,b)
      ==> (montgomery_group(f,a,b)) isomorphic_group
          (weierstrass_group(wcurve_of_mcurve(f,a,b)))`,
  ("@binding:EC/montwe.ml:200:4:ISOMORPHIC_MONTGOMERY_WEIERSTRASS_GROUP:0", {miz|!(f:(A)ring) a b. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_nonsingular (f,a,b)
==> montgomery_group (f,a,b) isomorphic_group
    weierstrass_group (wcurve_of_mcurve (f,a,b)))
proof
  let f be (A)ring;
  let a b be A;
  group_isomorphisms
  (montgomery_group (f,a,b),weierstrass_group (wcurve_of_mcurve (f,a,b)))
  (weierstrass_of_montgomery (f,a,b),montgomery_of_weierstrass (f,a,b))
  ==> montgomery_group (f,a,b) isomorphic_group
      weierstrass_group (wcurve_of_mcurve (f,a,b)) [sufficient] by MESON_TAC [GROUP_ISOMORPHISMS_IMP_ISOMORPHISM; isomorphic_group];
qed by DISCH_THEN
  ((o) MP_TAC (MATCH_MP GROUP_ISOMORPHISMS_MONTGOMERY_WEIERSTRASS_GROUP)), sufficient;
|miz}));;

let ISOMORPHIC_WEIERSTRASS_MONTGOMERY_GROUP = Miz3_inline.prove
 (`!f a (b:A).
      field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
      a IN ring_carrier f /\ b IN ring_carrier f /\
      montgomery_nonsingular(f,a,b)
      ==> (weierstrass_group(wcurve_of_mcurve(f,a,b))) isomorphic_group
          (montgomery_group(f,a,b))`,
  ("@binding:EC/montwe.ml:211:4:ISOMORPHIC_WEIERSTRASS_MONTGOMERY_GROUP:0", {miz|!(f:(A)ring) a b. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
montgomery_nonsingular (f,a,b)
==> weierstrass_group (wcurve_of_mcurve (f,a,b)) isomorphic_group
    montgomery_group (f,a,b)) by (ONCE_REWRITE_TAC [ISOMORPHIC_GROUP_SYM] THEN ACCEPT_TAC ISOMORPHIC_MONTGOMERY_WEIERSTRASS_GROUP);
|miz}));;

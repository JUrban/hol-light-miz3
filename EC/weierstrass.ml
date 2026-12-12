(* ========================================================================= *)
(* The general notion of an elliptic curve, in the basic Weierstrass form.   *)
(* We use the option type to augment it with the "point at infinity" NONE.   *)
(* Follows Washington "Elliptic Curves, Number Theory and Cryptography" p14. *)
(*                                                                           *)
(*         y^2 = x^3 + a * x + b   over some field F                         *)
(*                                                                           *)
(* This isn't general enough for working over characteristics 2 and 3.       *)
(* ========================================================================= *)

needs "EC/misc.ml";;

(* ------------------------------------------------------------------------- *)
(* Basic definitions and naive cardinality bounds.                           *)
(* ------------------------------------------------------------------------- *)

let weierstrass_point = define
 `(weierstrass_point f NONE <=> T) /\
  (weierstrass_point f (SOME(x:A,y)) <=>
        x IN ring_carrier f /\ y IN ring_carrier f)`;;

let weierstrass_curve = define
 `(weierstrass_curve(f:A ring,a:A,b:A) NONE <=> T) /\
  (weierstrass_curve(f:A ring,a:A,b:A) (SOME(x,y)) <=>
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_pow f y 2 =
        ring_add f (ring_pow f x 3) (ring_add f (ring_mul f a x) b))`;;

let weierstrass_neg = define
 `(weierstrass_neg (f:A ring,a:A,b:A) NONE = NONE) /\
  (weierstrass_neg (f:A ring,a:A,b:A) (SOME(x:A,y)) = SOME(x,ring_neg f y))`;;

let weierstrass_add = define
 `(!y. weierstrass_add (f:A ring,a:A,b:A) NONE y = y) /\
  (!x. weierstrass_add (f:A ring,a:A,b:A) x NONE = x) /\
  (!x1 y1 x2 y2.
        weierstrass_add (f:A ring,a:A,b:A) (SOME(x1,y1)) (SOME(x2,y2)) =
        if x1 = x2 then
          if y1 = y2 /\ ~(y1 = ring_0 f) then
            let m = ring_div f
              (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)) a)
              (ring_mul f (ring_of_num f 2) y1) in
            let x3 = ring_sub f (ring_pow f m 2)
                                (ring_mul f (ring_of_num f 2) x1) in
            let y3 = ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
            SOME(x3,y3)
          else NONE
        else
          let m = ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
          let x3 = ring_sub f (ring_pow f m 2)
                              (ring_add f x1 x2) in
          let y3 = ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
          SOME(x3,y3))`;;

let weierstrass_nonsingular = define
 `weierstrass_nonsingular (f:A ring,a:A,b:A) <=>
        ~(ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f a 3))
                     (ring_mul f (ring_of_num f 27) (ring_pow f b 2)) =
          ring_0 f)`;;

let weierstrass_group = define
 `weierstrass_group (f:A ring,a:A,b:A) =
        group(weierstrass_curve(f,a,b),
              NONE,
              weierstrass_neg(f,a,b),
              weierstrass_add(f,a,b))`;;

let (FINITE_WEIERSTRASS_CURVE,CARD_BOUND_WEIERSTRASS_CURVE) =
 ((Miz3_inline.theorem "@binding:EC/weierstrass.ml:68:5:FINITE_WEIERSTRASS_CURVE:0" {miz|!(f :(A)ring) a b.
    field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
    ==> FINITE (weierstrass_curve ((f :(A)ring),a,b)) [1]
proof
  !a b (f :(A)ring).
      (field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
       ==> FINITE (weierstrass_curve ((f :(A)ring),a,b))) /\
      (field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
       ==> CARD (weierstrass_curve ((f :(A)ring),a,b)) <=
           2 * CARD (ring_carrier (f :(A)ring)) + 1) [2]
  proof
    let a b be A;
    let f be (A)ring;
    FINITE (ring_carrier f)
    ==> field f
    ==> FINITE (weierstrass_curve (f,a,b)) /\
    CARD (weierstrass_curve (f,a,b)) <= 2 * CARD (ring_carrier f) + 1 [3]
    proof
      assume FINITE (ring_carrier f) [4];
      assume field f [5];
      !p1 p2.
          p1 IN ring_carrier f /\
          p2 IN ring_carrier f /\
          ring_pow f p2 2 =
          ring_add f (ring_pow f p1 3) (ring_add f (ring_mul f a p1) b)
          ==> ring_carrier f p1 /\
              ring_carrier f p2 /\
              ring_pow f p2 2 =
              ring_add f (ring_pow f p1 3)
              (ring_add f (ring_mul f a p1) b) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [IN]),5,4;
      !p1 p2.
          weierstrass_curve (f,a,b) (SOME (p1,p2))
          ==> ring_carrier f p1 /\
              ring_carrier f p2 /\
              ring_pow f p2 2 =
              ring_add f (ring_pow f p1 3)
              (ring_add f (ring_mul f a p1) b) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [weierstrass_curve]),5,4,6;
      !p1 p2.
          SOME (p1,p2) IN weierstrass_curve (f,a,b)
          ==> p1 IN ring_carrier f /\
              p2 IN ring_carrier f /\
              ring_pow f p2 2 =
              ring_add f (ring_pow f p1 3)
              (ring_add f (ring_mul f a p1) b) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN]),5,4,7;
      !p1 p2.
          SOME (p1,p2) IN weierstrass_curve (f,a,b)
          ==> p1 IN ring_carrier f /\
              p2 IN ring_carrier f /\
              ring_pow f p2 2 =
              ring_add f (ring_pow f p1 3)
              (ring_add f (ring_mul f a p1) b) \/
              SOME (p1,p2) = NONE [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [option_DISTINCT; IN_CROSS]),5,4,8;
      weierstrass_curve (f,a,b) SUBSET
      IMAGE SOME
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a x) b)} UNION
      {NONE} [10] by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [weierstrass_curve;
  SUBSET;
  FORALL_OPTION_THM;
  IN_UNION;
  IN_SING;
  IN_IMAGE;
  option_INJ;
  FORALL_PAIR_THM;
  IN_ELIM_PAIR_THM;
  UNWIND_THM1]),5,4,9;
      integral_domain f /\ FINITE (ring_carrier f) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]),5,4;
      FINITE
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a x) b)} /\
      CARD
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a x) b)} <=
      2 * CARD (ring_carrier f) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_QUADRATIC_CURVE),5,4,11;
      FINITE
      (IMAGE SOME
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a x) b)}) /\
      CARD
      (IMAGE SOME
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a x) b)}) <=
      2 * CARD (ring_carrier f) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_CARD_LE_IMAGE),5,4,12;
      (FINITE
       (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a x) b)}) /\
       CARD
       (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a x) b)}) <=
       2 * CARD (ring_carrier f)) /\
      FINITE {(NONE :(A#A)option)} /\
      CARD {(NONE :(A#A)option)} <= 1 [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FINITE_SING; CARD_SING; LE_REFL]),5,4,13;
      FINITE
      (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a x) b)} UNION
       {NONE}) /\
      CARD
      (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a x) b)} UNION
       {NONE}) <=
      2 * CARD (ring_carrier f) + 1 [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_CARD_LE_UNION),5,4,14;
      weierstrass_curve (f,a,b) SUBSET
      IMAGE SOME
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a x) b)} UNION
      {NONE} /\
      FINITE
      (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a x) b)} UNION
       {NONE}) /\
      CARD
      (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a x) b)} UNION
       {NONE}) <=
      2 * CARD (ring_carrier f) + 1 [16]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,4,10,15;
      ?t.
          weierstrass_curve (f,a,b) SUBSET t /\
          FINITE t /\
          CARD t <= 2 * CARD (ring_carrier f) + 1 [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "IMAGE SOME\n     {(x,y) | (x:A) IN ring_carrier f /\\ y IN ring_carrier f /\\\n              ring_pow f y 2 =\n              ring_add f (ring_pow f x 3) (ring_add f (ring_mul f a x) b)}\n    UNION {NONE}")),5,4,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_CARD_LE_SUBSET),5,4,17;
    field f /\ FINITE (ring_carrier f)
    ==> FINITE (weierstrass_curve (f,a,b)) /\
    CARD (weierstrass_curve (f,a,b)) <= 2 * CARD (ring_carrier f) + 1 [18]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "(p ==> q) /\\ (p ==> r) <=> p ==> q /\\ r")]),18;
  !(f :(A)ring) a b.
      (field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
       ==> FINITE (weierstrass_curve ((f :(A)ring),a,b))) /\
      (field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
       ==> CARD (weierstrass_curve ((f :(A)ring),a,b)) <=
           2 * CARD (ring_carrier (f :(A)ring)) + 1) [19]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(f :(A)ring) a b.
       field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
       ==> FINITE (weierstrass_curve ((f :(A)ring),a,b))) /\
  (!(f :(A)ring) a b.
       field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
       ==> CARD (weierstrass_curve ((f :(A)ring),a,b)) <=
           2 * CARD (ring_carrier (f :(A)ring)) + 1) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),19;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!f a b:A. field f /\\ FINITE(ring_carrier f)\n              ==> FINITE(weierstrass_curve(f,a,b))) /\\\n   (!f a b:A. field f /\\ FINITE(ring_carrier f)\n              ==> CARD(weierstrass_curve(f,a,b))\n                   <= 2 * CARD(ring_carrier f) + 1)") (ACCEPT_TAC o CONJUNCT1)),20;
|miz}),(Miz3_inline.theorem "@binding:EC/weierstrass.ml:68:30:CARD_BOUND_WEIERSTRASS_CURVE:0" {miz|!(f :(A)ring) a b.
    field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
    ==> CARD (weierstrass_curve ((f :(A)ring),a,b)) <=
        2 * CARD (ring_carrier (f :(A)ring)) + 1 [1]
proof
  !a b (f :(A)ring).
      (field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
       ==> FINITE (weierstrass_curve ((f :(A)ring),a,b))) /\
      (field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
       ==> CARD (weierstrass_curve ((f :(A)ring),a,b)) <=
           2 * CARD (ring_carrier (f :(A)ring)) + 1) [2]
  proof
    let a b be A;
    let f be (A)ring;
    FINITE (ring_carrier f)
    ==> field f
    ==> FINITE (weierstrass_curve (f,a,b)) /\
    CARD (weierstrass_curve (f,a,b)) <= 2 * CARD (ring_carrier f) + 1 [3]
    proof
      assume FINITE (ring_carrier f) [4];
      assume field f [5];
      !p1 p2.
          p1 IN ring_carrier f /\
          p2 IN ring_carrier f /\
          ring_pow f p2 2 =
          ring_add f (ring_pow f p1 3) (ring_add f (ring_mul f a p1) b)
          ==> ring_carrier f p1 /\
              ring_carrier f p2 /\
              ring_pow f p2 2 =
              ring_add f (ring_pow f p1 3)
              (ring_add f (ring_mul f a p1) b) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [IN]),5,4;
      !p1 p2.
          weierstrass_curve (f,a,b) (SOME (p1,p2))
          ==> ring_carrier f p1 /\
              ring_carrier f p2 /\
              ring_pow f p2 2 =
              ring_add f (ring_pow f p1 3)
              (ring_add f (ring_mul f a p1) b) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [weierstrass_curve]),5,4,6;
      !p1 p2.
          SOME (p1,p2) IN weierstrass_curve (f,a,b)
          ==> p1 IN ring_carrier f /\
              p2 IN ring_carrier f /\
              ring_pow f p2 2 =
              ring_add f (ring_pow f p1 3)
              (ring_add f (ring_mul f a p1) b) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN]),5,4,7;
      !p1 p2.
          SOME (p1,p2) IN weierstrass_curve (f,a,b)
          ==> p1 IN ring_carrier f /\
              p2 IN ring_carrier f /\
              ring_pow f p2 2 =
              ring_add f (ring_pow f p1 3)
              (ring_add f (ring_mul f a p1) b) \/
              SOME (p1,p2) = NONE [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [option_DISTINCT; IN_CROSS]),5,4,8;
      weierstrass_curve (f,a,b) SUBSET
      IMAGE SOME
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a x) b)} UNION
      {NONE} [10] by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [weierstrass_curve;
  SUBSET;
  FORALL_OPTION_THM;
  IN_UNION;
  IN_SING;
  IN_IMAGE;
  option_INJ;
  FORALL_PAIR_THM;
  IN_ELIM_PAIR_THM;
  UNWIND_THM1]),5,4,9;
      integral_domain f /\ FINITE (ring_carrier f) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN]),5,4;
      FINITE
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a x) b)} /\
      CARD
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a x) b)} <=
      2 * CARD (ring_carrier f) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_QUADRATIC_CURVE),5,4,11;
      FINITE
      (IMAGE SOME
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a x) b)}) /\
      CARD
      (IMAGE SOME
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a x) b)}) <=
      2 * CARD (ring_carrier f) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_CARD_LE_IMAGE),5,4,12;
      (FINITE
       (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a x) b)}) /\
       CARD
       (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a x) b)}) <=
       2 * CARD (ring_carrier f)) /\
      FINITE {(NONE :(A#A)option)} /\
      CARD {(NONE :(A#A)option)} <= 1 [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FINITE_SING; CARD_SING; LE_REFL]),5,4,13;
      FINITE
      (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a x) b)} UNION
       {NONE}) /\
      CARD
      (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a x) b)} UNION
       {NONE}) <=
      2 * CARD (ring_carrier f) + 1 [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_CARD_LE_UNION),5,4,14;
      weierstrass_curve (f,a,b) SUBSET
      IMAGE SOME
      {x,y | x IN ring_carrier f /\
             y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a x) b)} UNION
      {NONE} /\
      FINITE
      (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a x) b)} UNION
       {NONE}) /\
      CARD
      (IMAGE SOME
       {x,y | x IN ring_carrier f /\
              y IN ring_carrier f /\
              ring_pow f y 2 =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a x) b)} UNION
       {NONE}) <=
      2 * CARD (ring_carrier f) + 1 [16]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,4,10,15;
      ?t.
          weierstrass_curve (f,a,b) SUBSET t /\
          FINITE t /\
          CARD t <= 2 * CARD (ring_carrier f) + 1 [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "IMAGE SOME\n     {(x,y) | (x:A) IN ring_carrier f /\\ y IN ring_carrier f /\\\n              ring_pow f y 2 =\n              ring_add f (ring_pow f x 3) (ring_add f (ring_mul f a x) b)}\n    UNION {NONE}")),5,4,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_CARD_LE_SUBSET),5,4,17;
    field f /\ FINITE (ring_carrier f)
    ==> FINITE (weierstrass_curve (f,a,b)) /\
    CARD (weierstrass_curve (f,a,b)) <= 2 * CARD (ring_carrier f) + 1 [18]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "(p ==> q) /\\ (p ==> r) <=> p ==> q /\\ r")]),18;
  !(f :(A)ring) a b.
      (field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
       ==> FINITE (weierstrass_curve ((f :(A)ring),a,b))) /\
      (field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
       ==> CARD (weierstrass_curve ((f :(A)ring),a,b)) <=
           2 * CARD (ring_carrier (f :(A)ring)) + 1) [19]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(f :(A)ring) a b.
       field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
       ==> FINITE (weierstrass_curve ((f :(A)ring),a,b))) /\
  (!(f :(A)ring) a b.
       field (f :(A)ring) /\ FINITE (ring_carrier (f :(A)ring))
       ==> CARD (weierstrass_curve ((f :(A)ring),a,b)) <=
           2 * CARD (ring_carrier (f :(A)ring)) + 1) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),19;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!f a b:A. field f /\\ FINITE(ring_carrier f)\n              ==> FINITE(weierstrass_curve(f,a,b))) /\\\n   (!f a b:A. field f /\\ FINITE(ring_carrier f)\n              ==> CARD(weierstrass_curve(f,a,b))\n                   <= 2 * CARD(ring_carrier f) + 1)") (ACCEPT_TAC o CONJUNCT2)),20;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proof of the group properties. This is just done by algebraic brute       *)
(* force except for the use of ASSOCIATIVITY_LEMMA to reduce the explosion   *)
(* of case distinctions.                                                     *)
(* ------------------------------------------------------------------------- *)

let WEIERSTRASS_CURVE_IMP_POINT = Miz3_inline.prove
 (`!f a b p. weierstrass_curve(f,a,b) p ==> weierstrass_point f p`,
  ("@binding:EC/weierstrass.ml:101:4:WEIERSTRASS_CURVE_IMP_POINT:0", {miz|!(f:(?492087)ring) a b p. (weierstrass_curve (f,a,b) p ==> weierstrass_point f p) by (REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM] THEN SIMP_TAC [weierstrass_curve; weierstrass_point]);
|miz}));;

let WEIERSTRASS_POINT_NEG = Miz3_inline.prove
 (`!(f:A ring) a b p.
        weierstrass_point f p
        ==> weierstrass_point f (weierstrass_neg (f,a,b) p)`,
  ("@binding:EC/weierstrass.ml:106:4:WEIERSTRASS_POINT_NEG:0", {miz|!(f:(A)ring) a b p. (weierstrass_point f p
==> weierstrass_point f (weierstrass_neg (f,a,b) p)) by (REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM] THEN SIMP_TAC [weierstrass_neg; weierstrass_point; RING_NEG]);
|miz}));;

let WEIERSTRASS_POINT_ADD = Miz3_inline.prove
 (`!(f:A ring) a b p q.
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_point f p /\ weierstrass_point f q
        ==> weierstrass_point f (weierstrass_add (f,a,b) p q)`,
  ("@binding:EC/weierstrass.ml:113:4:WEIERSTRASS_POINT_ADD:0", {miz|!(f:(A)ring) a b p q. (a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_point f p /\
weierstrass_point f q
==> weierstrass_point f (weierstrass_add (f,a,b) p q))
proof
  forall f (a :A) b p1 p2 p1' p2'.
      (a :A) IN ring_carrier f /\
      b IN ring_carrier f /\
      (p1 IN ring_carrier f /\ p2 IN ring_carrier f) /\
      p1' IN ring_carrier f /\
      p2' IN ring_carrier f
      ==> weierstrass_point f
          (if p1 = p1'
           then if p2 = p2' /\ ~(p2 = ring_0 f)
                then SOME
                     (ring_sub f
                      (ring_pow f
                       (ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f p1' 2))
                        (a :A))
                       (ring_mul f (ring_of_num f 2) p2'))
                      2)
                      (ring_mul f (ring_of_num f 2) p1'),
                      ring_sub f
                      (ring_mul f
                       (ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f p1' 2))
                        (a :A))
                       (ring_mul f (ring_of_num f 2) p2'))
                      (ring_sub f p1'
                      (ring_sub f
                       (ring_pow f
                        (ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f p1' 2))
                         (a :A))
                        (ring_mul f (ring_of_num f 2) p2'))
                       2)
                      (ring_mul f (ring_of_num f 2) p1'))))
                      p2')
                else NONE
           else SOME
                (ring_sub f
                 (ring_pow f
                  (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1))
                 2)
                 (ring_add f p1 p1'),
                 ring_sub f
                 (ring_mul f
                  (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1))
                 (ring_sub f p1
                 (ring_sub f
                  (ring_pow f
                   (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1))
                  2)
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
      (ring_pow f
       (ring_div f
        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2)) a)
       (ring_mul f (ring_of_num f 2) p2'))
      2)
      (ring_mul f (ring_of_num f 2) p1') IN
      ring_carrier f /\
      ring_sub f
      (ring_mul f
       (ring_div f
        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2)) a)
       (ring_mul f (ring_of_num f 2) p2'))
      (ring_sub f p1'
      (ring_sub f
       (ring_pow f
        (ring_div f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2)) a)
        (ring_mul f (ring_of_num f 2) p2'))
       2)
      (ring_mul f (ring_of_num f 2) p1'))))
      p2' IN
      ring_carrier f
      proof
        thus ring_sub f
        (ring_pow f
         (ring_div f
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2)) a)
         (ring_mul f (ring_of_num f 2) p2'))
        2)
        (ring_mul f (ring_of_num f 2) p1') IN
        ring_carrier f by RING_CARRIER_TAC, hyp, hyp2, hyp3;
        thus ring_sub f
        (ring_mul f
         (ring_div f
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2)) a)
         (ring_mul f (ring_of_num f 2) p2'))
        (ring_sub f p1'
        (ring_sub f
         (ring_pow f
          (ring_div f
           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2)) a)
          (ring_mul f (ring_of_num f 2) p2'))
         2)
        (ring_mul f (ring_of_num f 2) p1'))))
        p2' IN
        ring_carrier f by RING_CARRIER_TAC, hyp, hyp2, hyp3;
      end;
    end;
    now [second]
      assume ~(p1 = p1') [hyp4];
      thus ring_sub f
      (ring_pow f (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1)) 2)
      (ring_add f p1 p1') IN
      ring_carrier f /\
      ring_sub f
      (ring_mul f (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1))
      (ring_sub f p1
      (ring_sub f
       (ring_pow f (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1)) 2)
      (ring_add f p1 p1'))))
      p2 IN
      ring_carrier f
      proof
        thus ring_sub f
        (ring_pow f (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1)) 2)
        (ring_add f p1 p1') IN
        ring_carrier f by RING_CARRIER_TAC, hyp, hyp4;
        thus ring_sub f
        (ring_mul f (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1))
        (ring_sub f p1
        (ring_sub f
         (ring_pow f (ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1)) 2)
        (ring_add f p1 p1'))))
        p2 IN
        ring_carrier f by RING_CARRIER_TAC, hyp, hyp4;
      end;
    end;
  qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [weierstrass_point])), hyp, first, second;
  forall f (a :A) b.
      (((a :A) IN ring_carrier f /\
        b IN ring_carrier f /\
        weierstrass_point f NONE
        ==> weierstrass_point f (weierstrass_add (f,(a :A),b) NONE NONE)) /\
       (forall p1 p2.
            (a :A) IN ring_carrier f /\
            b IN ring_carrier f /\
            weierstrass_point f NONE /\
            weierstrass_point f (SOME (p1,p2))
            ==> weierstrass_point f
                (weierstrass_add (f,(a :A),b) NONE (SOME (p1,p2))))) /\
      (forall p1 p2.
           ((a :A) IN ring_carrier f /\
            b IN ring_carrier f /\
            weierstrass_point f (SOME (p1,p2)) /\
            weierstrass_point f NONE
            ==> weierstrass_point f
                (weierstrass_add (f,(a :A),b) (SOME (p1,p2)) NONE)) /\
           (forall p1' p2'.
                (a :A) IN ring_carrier f /\
                b IN ring_carrier f /\
                weierstrass_point f (SOME (p1,p2)) /\
                weierstrass_point f (SOME (p1',p2'))
                ==> weierstrass_point f
                    (weierstrass_add (f,(a :A),b) (SOME (p1,p2))
                    (SOME (p1',p2'))))) [sufficient] by SIMP_TAC [weierstrass_add; weierstrass_point; LET_DEF; LET_END_DEF], sufficient2;
qed by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM], sufficient;
|miz}));;

let WEIERSTRASS_CURVE_0 = Miz3_inline.prove
 (`!f a b:A. weierstrass_curve(f,a,b) NONE`,
  ("@binding:EC/weierstrass.ml:124:4:WEIERSTRASS_CURVE_0:0", {miz|!(f:(A)ring) a b. (weierstrass_curve (f,a,b) NONE) by REWRITE_TAC [weierstrass_curve];
|miz}));;

let WEIERSTRASS_CURVE_NEG = Miz3_inline.prove
 (`!f a (b:A) p.
        integral_domain f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_curve(f,a,b) p
        ==> weierstrass_curve(f,a,b) (weierstrass_neg (f,a,b) p)`,
  ("@binding:EC/weierstrass.ml:128:4:WEIERSTRASS_CURVE_NEG:0", {miz|!(f:(A)ring) a b p. (integral_domain f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_curve (f,a,b) p
==> weierstrass_curve (f,a,b) (weierstrass_neg (f,a,b) p))
proof
  forall (f :(A)ring) a b p1 p2.
      integral_domain (f :(A)ring) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      p1 IN ring_carrier (f :(A)ring) /\
      p2 IN ring_carrier (f :(A)ring) /\
      ring_pow (f :(A)ring) p2 2 =
      ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
      (ring_add (f :(A)ring) (ring_mul (f :(A)ring) a p1) b)
      ==> ring_pow (f :(A)ring) (ring_neg (f :(A)ring) p2) 2 =
          ring_add (f :(A)ring) (ring_pow (f :(A)ring) p1 3)
          (ring_add (f :(A)ring) (ring_mul (f :(A)ring) a p1) b) [sufficient]
  proof
    let f be (A)ring;
    let a b p1 p2 be A;
  qed by CONV_TAC INTEGRAL_DOMAIN_RULE;
qed by SIMP_TAC
  [FORALL_OPTION_THM;
  FORALL_PAIR_THM;
  RING_NEG;
  weierstrass_curve;
  weierstrass_neg], sufficient;
|miz}));;

let WEIERSTRASS_CURVE_ADD = Miz3_inline.prove
 (`!f a (b:A) p q.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_curve(f,a,b) p /\ weierstrass_curve(f,a,b) q
        ==> weierstrass_curve(f,a,b) (weierstrass_add (f,a,b) p q)`,
  ("@binding:EC/weierstrass.ml:137:4:WEIERSTRASS_CURVE_ADD:0", {miz|!(f:(A)ring) a b p q. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_curve (f,a,b) p /\
weierstrass_curve (f,a,b) q
==> weierstrass_curve (f,a,b) (weierstrass_add (f,a,b) p q))
proof
  forall (f :(A)ring) a b p q.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) divides 2) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      weierstrass_curve ((f :(A)ring),a,b) p /\
      weierstrass_curve ((f :(A)ring),a,b) q
      ==> weierstrass_curve ((f :(A)ring),a,b)
          (weierstrass_add ((f :(A)ring),a,b) p q) [sufficient]
  proof
    let f be (A)ring;
    let a b be A;
    now [sufficient3]
      let y2 y1 x2 x1 be A;
      thus field f /\
      ~(ring_char f divides 2) /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_pow f y1 2 =
       ring_add f (ring_pow f x1 3) (ring_add f (ring_mul f a x1) b)) /\
      x2 IN ring_carrier f /\
      y2 IN ring_carrier f /\
      ring_pow f y2 2 =
      ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
      ==> weierstrass_curve (f,a,b)
          (if x1 = x2
           then if y1 = y2 /\ ~(y1 = ring_0 f)
                then let m =
                         ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                         a)
                         (ring_mul f (ring_of_num f 2) y2) in
                     let x3 =
                         ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) x2) in
                     let y3 = ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 in
                     SOME (x3,y3)
                else NONE
           else let m = ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
                let x3 = ring_sub f (ring_pow f m 2) (ring_add f x1 x2) in
                let y3 = ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
                SOME (x3,y3))
      proof
        now [branch]
          assume x1 = x2 [hyp];
          assume y1 = y2 /\ ~(y1 = ring_0 f) [hyp2];
          thus field f /\
          ~(ring_char f divides 2) /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          x2 IN ring_carrier f /\
          y2 IN ring_carrier f /\
          ring_pow f y2 2 =
          ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
          ==> weierstrass_curve (f,a,b)
              (let m =
                   ring_div f
                   (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                   a)
                   (ring_mul f (ring_of_num f 2) y2) in
               let x3 =
                   ring_sub f (ring_pow f m 2) (ring_mul f (ring_of_num f 2) x2) in
               let y3 = ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 in
               SOME (x3,y3))
          proof
            now [sufficient4]
              assume y1 = y2 [hyp3];
              assume ~(y1 = ring_0 f) [hyp4];
              thus field f /\
              ~(ring_char f divides 2) /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              x2 IN ring_carrier f /\
              y2 IN ring_carrier f /\
              ring_pow f y2 2 =
              ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_curve (f,a,b)
                  (let m =
                       ring_div f
                       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                       a)
                       (ring_mul f (ring_of_num f 2) y2) in
                   let x3 =
                       ring_sub f (ring_pow f m 2) (ring_mul f (ring_of_num f 2) x2) in
                   let y3 = ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 in
                   SOME (x3,y3))
              proof
                now [sufficient5]
                  assume ~(y2 = ring_0 f) [hyp5];
                  thus field f /\
                  ~(ring_char f divides 2) /\
                  a IN ring_carrier f /\
                  b IN ring_carrier f /\
                  x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
                  ==> weierstrass_curve (f,a,b)
                      (let m =
                           ring_div f
                           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                           a)
                           (ring_mul f (ring_of_num f 2) y2) in
                       let x3 =
                           ring_sub f (ring_pow f m 2) (ring_mul f (ring_of_num f 2) x2) in
                       let y3 = ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 in
                       SOME (x3,y3))
                  proof
                    now [branch2]
                      assume field f [hyp6];
                      assume ~(ring_char f divides 2) [hyp7];
                      assume a IN ring_carrier f [hyp8];
                      assume b IN ring_carrier f [hyp9];
                      assume x2 IN ring_carrier f [hyp10];
                      assume y2 IN ring_carrier f [hyp11];
                      assume ring_pow f y2 2 =
                      ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b) [hyp12];
                      thus ring_sub f
                      (ring_pow f
                       (ring_div f
                        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                       (ring_mul f (ring_of_num f 2) y2))
                      2)
                      (ring_mul f (ring_of_num f 2) x2) IN
                      ring_carrier f by TRY RING_CARRIER_TAC, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12;
                    end;
                    now [branch3]
                      assume field f [hyp13];
                      assume ~(ring_char f divides 2) [hyp14];
                      assume a IN ring_carrier f [hyp15];
                      assume b IN ring_carrier f [hyp16];
                      assume x2 IN ring_carrier f [hyp17];
                      assume y2 IN ring_carrier f [hyp18];
                      assume ring_pow f y2 2 =
                      ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b) [hyp19];
                      thus ring_sub f
                      (ring_mul f
                       (ring_div f
                        (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                       (ring_mul f (ring_of_num f 2) y2))
                      (ring_sub f x2
                      (ring_sub f
                       (ring_pow f
                        (ring_div f
                         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                        (ring_mul f (ring_of_num f 2) y2))
                       2)
                      (ring_mul f (ring_of_num f 2) x2))))
                      y2 IN
                      ring_carrier f by TRY RING_CARRIER_TAC, hyp5, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19;
                    end;
                    now [branch4]
                      assume field f [hyp20];
                      assume ~(ring_char f divides 2) [hyp21];
                      assume a IN ring_carrier f [hyp22];
                      assume b IN ring_carrier f [hyp23];
                      assume x2 IN ring_carrier f [hyp24];
                      assume y2 IN ring_carrier f [hyp25];
                      assume ring_pow f y2 2 =
                      ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b) [hyp26];
                      thus ring_pow f
                      (ring_sub f
                       (ring_mul f
                        (ring_div f
                         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                        (ring_mul f (ring_of_num f 2) y2))
                       (ring_sub f x2
                       (ring_sub f
                        (ring_pow f
                         (ring_div f
                          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                         (ring_mul f (ring_of_num f 2) y2))
                        2)
                       (ring_mul f (ring_of_num f 2) x2))))
                      y2)
                      2 =
                      ring_add f
                      (ring_pow f
                       (ring_sub f
                        (ring_pow f
                         (ring_div f
                          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                         (ring_mul f (ring_of_num f 2) y2))
                        2)
                       (ring_mul f (ring_of_num f 2) x2))
                      3)
                      (ring_add f
                       (ring_mul f a
                       (ring_sub f
                        (ring_pow f
                         (ring_div f
                          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                         (ring_mul f (ring_of_num f 2) y2))
                        2)
                       (ring_mul f (ring_of_num f 2) x2)))
                      b)
                      proof
                        ~(ring_of_num f 2 = ring_0 f) [fact] by FIELD_TAC, hyp5, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, hyp26;
                      qed by (RING_PULL_DIV_TAC THEN RING_TAC), hyp5, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, hyp26, fact;
                    end;
                    field f /\
                    ~(ring_char f divides 2) /\
                    a IN ring_carrier f /\
                    b IN ring_carrier f /\
                    x2 IN ring_carrier f /\
                    y2 IN ring_carrier f /\
                    ring_pow f y2 2 =
                    ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
                    ==> ring_sub f
                        (ring_pow f
                         (ring_div f
                          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                         (ring_mul f (ring_of_num f 2) y2))
                        2)
                        (ring_mul f (ring_of_num f 2) x2) IN
                        ring_carrier f /\
                        ring_sub f
                        (ring_mul f
                         (ring_div f
                          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                         (ring_mul f (ring_of_num f 2) y2))
                        (ring_sub f x2
                        (ring_sub f
                         (ring_pow f
                          (ring_div f
                           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                          (ring_mul f (ring_of_num f 2) y2))
                         2)
                        (ring_mul f (ring_of_num f 2) x2))))
                        y2 IN
                        ring_carrier f /\
                        ring_pow f
                        (ring_sub f
                         (ring_mul f
                          (ring_div f
                           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                          (ring_mul f (ring_of_num f 2) y2))
                         (ring_sub f x2
                         (ring_sub f
                          (ring_pow f
                           (ring_div f
                            (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                           (ring_mul f (ring_of_num f 2) y2))
                          2)
                         (ring_mul f (ring_of_num f 2) x2))))
                        y2)
                        2 =
                        ring_add f
                        (ring_pow f
                         (ring_sub f
                          (ring_pow f
                           (ring_div f
                            (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                           (ring_mul f (ring_of_num f 2) y2))
                          2)
                         (ring_mul f (ring_of_num f 2) x2))
                        3)
                        (ring_add f
                         (ring_mul f a
                         (ring_sub f
                          (ring_pow f
                           (ring_div f
                            (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                           (ring_mul f (ring_of_num f 2) y2))
                          2)
                         (ring_mul f (ring_of_num f 2) x2)))
                        b) [sufficient7] by REPEAT STRIP_TAC, hyp5, branch2, branch3, branch4;
                    field f /\
                    ~(ring_char f divides 2) /\
                    a IN ring_carrier f /\
                    b IN ring_carrier f /\
                    x2 IN ring_carrier f /\
                    y2 IN ring_carrier f /\
                    ring_pow f y2 2 =
                    ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
                    ==> weierstrass_curve (f,a,b)
                        (SOME
                        (ring_sub f
                         (ring_pow f
                          (ring_div f
                           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                          (ring_mul f (ring_of_num f 2) y2))
                         2)
                         (ring_mul f (ring_of_num f 2) x2),
                         ring_sub f
                         (ring_mul f
                          (ring_div f
                           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                          (ring_mul f (ring_of_num f 2) y2))
                         (ring_sub f x2
                         (ring_sub f
                          (ring_pow f
                           (ring_div f
                            (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
                           (ring_mul f (ring_of_num f 2) y2))
                          2)
                         (ring_mul f (ring_of_num f 2) x2))))
                         y2)) [sufficient6] by REWRITE_TAC [weierstrass_curve], sufficient7;
                  qed by CONV_TAC (TOP_DEPTH_CONV let_CONV), hyp5, sufficient6;
                end;
              qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), hyp, hyp3, hyp4, sufficient5;
            end;
          qed by REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)), hyp, hyp2, sufficient4;
        end;
        now [branch5]
          assume x1 = x2 [hyp27];
          assume ~(y1 = y2 /\ ~(y1 = ring_0 f)) [hyp28];
          thus field f /\
          ~(ring_char f divides 2) /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          (x2 IN ring_carrier f /\
           y1 IN ring_carrier f /\
           ring_pow f y1 2 =
           ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)) /\
          x2 IN ring_carrier f /\
          y2 IN ring_carrier f /\
          ring_pow f y2 2 =
          ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
          ==> weierstrass_curve (f,a,b) NONE
          proof
            now [sufficient8]
              assume ~(y1 = y2) \/ y1 = ring_0 f [hyp29];
              thus field f /\
              ~(ring_char f divides 2) /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              (x2 IN ring_carrier f /\
               y1 IN ring_carrier f /\
               ring_pow f y1 2 =
               ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)) /\
              x2 IN ring_carrier f /\
              y2 IN ring_carrier f /\
              ring_pow f y2 2 =
              ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_curve (f,a,b) NONE
              proof
                now [first]
                  assume ~(y1 = y2) [hyp30];
                  thus field f /\
                  ~(ring_char f divides 2) /\
                  a IN ring_carrier f /\
                  b IN ring_carrier f /\
                  (x2 IN ring_carrier f /\
                   y1 IN ring_carrier f /\
                   ring_pow f y1 2 =
                   ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)) /\
                  x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
                  ==> weierstrass_curve (f,a,b) NONE
                  proof
                    field f /\
                    ~(ring_char f divides 2) /\
                    a IN ring_carrier f /\
                    b IN ring_carrier f /\
                    (x2 IN ring_carrier f /\
                     y1 IN ring_carrier f /\
                     ring_pow f y1 2 =
                     ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)) /\
                    x2 IN ring_carrier f /\
                    y2 IN ring_carrier f /\
                    ring_pow f y2 2 =
                    ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
                    ==> weierstrass_curve (f,a,b) NONE [sufficient9] by REWRITE_TAC [weierstrass_curve];
                  qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), hyp27, hyp30, sufficient9;
                end;
                now [second]
                  assume y1 = ring_0 f [hyp31];
                  thus field f /\
                  ~(ring_char f divides 2) /\
                  a IN ring_carrier f /\
                  b IN ring_carrier f /\
                  (x2 IN ring_carrier f /\
                   y1 IN ring_carrier f /\
                   ring_pow f y1 2 =
                   ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)) /\
                  x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
                  ==> weierstrass_curve (f,a,b) NONE
                  proof
                    field f /\
                    ~(ring_char f divides 2) /\
                    a IN ring_carrier f /\
                    b IN ring_carrier f /\
                    (x2 IN ring_carrier f /\
                     ring_0 f IN ring_carrier f /\
                     ring_pow f (ring_0 f) 2 =
                     ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)) /\
                    x2 IN ring_carrier f /\
                    y2 IN ring_carrier f /\
                    ring_pow f y2 2 =
                    ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
                    ==> weierstrass_curve (f,a,b) NONE [sufficient10] by REWRITE_TAC [weierstrass_curve];
                  qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), hyp27, hyp31, sufficient10;
                end;
              qed by REPEAT (FIRST_X_ASSUM (DISJ_CASES_THEN ASSUME_TAC)), hyp27, hyp29, first, second;
            end;
          qed by RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM]), hyp27, hyp28, sufficient8;
        end;
        now [branch6]
          assume ~(x1 = x2) [hyp32];
          thus field f /\
          ~(ring_char f divides 2) /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          (x1 IN ring_carrier f /\
           y1 IN ring_carrier f /\
           ring_pow f y1 2 =
           ring_add f (ring_pow f x1 3) (ring_add f (ring_mul f a x1) b)) /\
          x2 IN ring_carrier f /\
          y2 IN ring_carrier f /\
          ring_pow f y2 2 =
          ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
          ==> weierstrass_curve (f,a,b)
              (let m = ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
               let x3 = ring_sub f (ring_pow f m 2) (ring_add f x1 x2) in
               let y3 = ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
               SOME (x3,y3))
          proof
            now [sufficient11]
              let m x3 y3 be A;
              assume ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) = m [hyp33];
              assume ring_sub f (ring_pow f m 2) (ring_add f x1 x2) = x3 [hyp34];
              assume ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 = y3 [hyp35];
              thus field f /\
              ~(ring_char f divides 2) /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              (x1 IN ring_carrier f /\
               y1 IN ring_carrier f /\
               ring_pow f y1 2 =
               ring_add f (ring_pow f x1 3) (ring_add f (ring_mul f a x1) b)) /\
              x2 IN ring_carrier f /\
              y2 IN ring_carrier f /\
              ring_pow f y2 2 =
              ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_curve (f,a,b) (SOME (x3,y3))
              proof
                now [branch7]
                  assume field f [hyp36];
                  assume ~(ring_char f divides 2) [hyp37];
                  assume a IN ring_carrier f [hyp38];
                  assume b IN ring_carrier f [hyp39];
                  assume x1 IN ring_carrier f [hyp40];
                  assume y1 IN ring_carrier f [hyp41];
                  assume ring_pow f y1 2 =
                  ring_add f (ring_pow f x1 3) (ring_add f (ring_mul f a x1) b) [hyp42];
                  assume x2 IN ring_carrier f [hyp43];
                  assume y2 IN ring_carrier f [hyp44];
                  assume ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b) [hyp45];
                  thus x3 IN ring_carrier f by TRY RING_CARRIER_TAC, hyp32, hyp33, hyp34, hyp35, hyp36, hyp37, hyp38, hyp39, hyp40, hyp41, hyp42, hyp43, hyp44, hyp45;
                end;
                now [branch8]
                  assume field f [hyp46];
                  assume ~(ring_char f divides 2) [hyp47];
                  assume a IN ring_carrier f [hyp48];
                  assume b IN ring_carrier f [hyp49];
                  assume x1 IN ring_carrier f [hyp50];
                  assume y1 IN ring_carrier f [hyp51];
                  assume ring_pow f y1 2 =
                  ring_add f (ring_pow f x1 3) (ring_add f (ring_mul f a x1) b) [hyp52];
                  assume x2 IN ring_carrier f [hyp53];
                  assume y2 IN ring_carrier f [hyp54];
                  assume ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b) [hyp55];
                  thus y3 IN ring_carrier f by TRY RING_CARRIER_TAC, hyp32, hyp33, hyp34, hyp35, hyp46, hyp47, hyp48, hyp49, hyp50, hyp51, hyp52, hyp53, hyp54, hyp55;
                end;
                now [branch9]
                  assume field f [hyp56];
                  assume ~(ring_char f divides 2) [hyp57];
                  assume a IN ring_carrier f [hyp58];
                  assume b IN ring_carrier f [hyp59];
                  assume x1 IN ring_carrier f [hyp60];
                  assume y1 IN ring_carrier f [hyp61];
                  assume ring_pow f y1 2 =
                  ring_add f (ring_pow f x1 3) (ring_add f (ring_mul f a x1) b) [hyp62];
                  assume x2 IN ring_carrier f [hyp63];
                  assume y2 IN ring_carrier f [hyp64];
                  assume ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b) [hyp65];
                  thus ring_pow f y3 2 =
                  ring_add f (ring_pow f x3 3) (ring_add f (ring_mul f a x3) b) by FIELD_TAC, hyp32, hyp33, hyp34, hyp35, hyp56, hyp57, hyp58, hyp59, hyp60, hyp61, hyp62, hyp63, hyp64, hyp65;
                end;
                field f /\
                ~(ring_char f divides 2) /\
                a IN ring_carrier f /\
                b IN ring_carrier f /\
                (x1 IN ring_carrier f /\
                 y1 IN ring_carrier f /\
                 ring_pow f y1 2 =
                 ring_add f (ring_pow f x1 3) (ring_add f (ring_mul f a x1) b)) /\
                x2 IN ring_carrier f /\
                y2 IN ring_carrier f /\
                ring_pow f y2 2 =
                ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
                ==> x3 IN ring_carrier f /\
                    y3 IN ring_carrier f /\
                    ring_pow f y3 2 =
                    ring_add f (ring_pow f x3 3) (ring_add f (ring_mul f a x3) b) [sufficient12] by REPEAT STRIP_TAC, hyp32, hyp33, hyp34, hyp35, branch7, branch8, branch9;
              qed by REWRITE_TAC [weierstrass_curve], sufficient12;
            end;
          qed by REPEAT LET_TAC, hyp32, sufficient11;
        end;
      qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [])), branch, branch5, branch6;
    end;
    forall p1 p2 p1' p2'.
        field f /\
        ~(ring_char f divides 2) /\
        a IN ring_carrier f /\
        b IN ring_carrier f /\
        (p1 IN ring_carrier f /\
         p2 IN ring_carrier f /\
         ring_pow f p2 2 =
         ring_add f (ring_pow f p1 3) (ring_add f (ring_mul f a p1) b)) /\
        p1' IN ring_carrier f /\
        p2' IN ring_carrier f /\
        ring_pow f p2' 2 =
        ring_add f (ring_pow f p1' 3) (ring_add f (ring_mul f a p1') b)
        ==> weierstrass_curve (f,a,b)
            (if p1 = p1'
             then if p2 = p2' /\ ~(p2 = ring_0 f)
                  then let m =
                           ring_div f
                           (ring_add f
                            (ring_mul f (ring_of_num f 3)
                            (ring_pow f p1' 2))
                           a)
                           (ring_mul f (ring_of_num f 2) p2') in
                       let x3 =
                           ring_sub f (ring_pow f m 2)
                           (ring_mul f (ring_of_num f 2) p1') in
                       let y3 =
                           ring_sub f (ring_mul f m (ring_sub f p1' x3))
                           p2' in
                       SOME (x3,y3)
                  else NONE
             else let m =
                      ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
                  let x3 = ring_sub f (ring_pow f m 2) (ring_add f p1 p1') in
                  let y3 = ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 in
                  SOME (x3,y3)) [sufficient2] by MAP_EVERY X_GEN_TAC
      [`x1:A`;
      `y1:A`;
      `x2:A`;
      `y2:A`], sufficient3;
  qed by SIMP_TAC
    [FORALL_OPTION_THM;
    FORALL_PAIR_THM;
    RING_ADD;
    weierstrass_curve;
    weierstrass_add], sufficient2;
qed by REWRITE_TAC [FIELD_CHAR_NOT2], sufficient;
|miz}));;

let WEIERSTRASS_ADD_LNEG = Miz3_inline.prove
 (`!f a (b:A) p.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_curve(f,a,b) p
        ==> weierstrass_add(f,a,b) (weierstrass_neg (f,a,b) p) p = NONE`,
  ("@binding:EC/weierstrass.ml:162:4:WEIERSTRASS_ADD_LNEG:0", {miz|!(f:(A)ring) a b p. (field f /\
~(ring_char f = 2) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_curve (f,a,b) p
==> weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) p) p = NONE)
proof
  forall (f :(A)ring) a b p.
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) divides 2) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      weierstrass_curve ((f :(A)ring),a,b) p
      ==> weierstrass_add ((f :(A)ring),a,b)
          (weierstrass_neg ((f :(A)ring),a,b) p)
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
      ring_pow f y 2 =
      ring_add f (ring_pow f x 3) (ring_add f (ring_mul f a x) b)
      ==> (if ring_neg f y = y /\ ~(ring_neg f y = ring_0 f)
           then let m =
                    ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                    a)
                    (ring_mul f (ring_of_num f 2) y) in
                let x3 =
                    ring_sub f (ring_pow f m 2)
                    (ring_mul f (ring_of_num f 2) x) in
                let y3 = ring_sub f (ring_mul f m (ring_sub f x x3)) y in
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
          ring_pow f y 2 =
          ring_add f (ring_pow f x 3) (ring_add f (ring_mul f a x) b)
          ==> (let m =
                   ring_div f
                   (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2)) a)
                   (ring_mul f (ring_of_num f 2) y) in
               let x3 =
                   ring_sub f (ring_pow f m 2) (ring_mul f (ring_of_num f 2) x) in
               let y3 = ring_sub f (ring_mul f m (ring_sub f x x3)) y in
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
              ring_pow f y 2 =
              ring_add f (ring_pow f x 3) (ring_add f (ring_mul f a x) b)
              ==> (let m =
                       ring_div f
                       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2)) a)
                       (ring_mul f (ring_of_num f 2) y) in
                   let x3 =
                       ring_sub f (ring_pow f m 2) (ring_mul f (ring_of_num f 2) x) in
                   let y3 = ring_sub f (ring_mul f m (ring_sub f x x3)) y in
                   SOME (x3,y3)) =
                  NONE
              proof
                now [sufficient6]
                  let m x3 y3 be A;
                  assume ring_div f
                  (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2)) a)
                  (ring_mul f (ring_of_num f 2) y) =
                  m [hyp4];
                  assume ring_sub f (ring_pow f m 2) (ring_mul f (ring_of_num f 2) x) = x3 [hyp5];
                  assume ring_sub f (ring_mul f m (ring_sub f x x3)) y = y3 [hyp6];
                  thus field f /\
                  ~(ring_char f divides 2) /\
                  a IN ring_carrier f /\
                  b IN ring_carrier f /\
                  x IN ring_carrier f /\
                  y IN ring_carrier f /\
                  ring_pow f y 2 =
                  ring_add f (ring_pow f x 3) (ring_add f (ring_mul f a x) b)
                  ==> SOME (x3,y3) = NONE
                  proof
                    now [sufficient8]
                      assume field f [hyp7];
                      assume ~(ring_char f divides 2) [hyp8];
                      assume a IN ring_carrier f [hyp9];
                      assume b IN ring_carrier f [hyp10];
                      assume x IN ring_carrier f [hyp11];
                      assume y IN ring_carrier f [hyp12];
                      assume ring_pow f y 2 =
                      ring_add f (ring_pow f x 3) (ring_add f (ring_mul f a x) b) [hyp13];
                      thus false by FIELD_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13;
                    end;
                    ~(field f /\
                      ~(ring_char f divides 2) /\
                      a IN ring_carrier f /\
                      b IN ring_carrier f /\
                      x IN ring_carrier f /\
                      y IN ring_carrier f /\
                      ring_pow f y 2 =
                      ring_add f (ring_pow f x 3) (ring_add f (ring_mul f a x) b)) [sufficient7] by REPEAT STRIP_TAC, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient8;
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
        ring_pow f p2 2 =
        ring_add f (ring_pow f p1 3) (ring_add f (ring_mul f a p1) b)
        ==> (if ring_neg f p2 = p2 /\ ~(ring_neg f p2 = ring_0 f)
             then let m =
                      ring_div f
                      (ring_add f
                       (ring_mul f (ring_of_num f 3) (ring_pow f p1 2))
                      a)
                      (ring_mul f (ring_of_num f 2) p2) in
                  let x3 =
                      ring_sub f (ring_pow f m 2)
                      (ring_mul f (ring_of_num f 2) p1) in
                  let y3 = ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 in
                  SOME (x3,y3)
             else NONE) =
            NONE [sufficient2] by MAP_EVERY X_GEN_TAC [`x:A`; `y:A`], sufficient3;
  qed by SIMP_TAC
    [FORALL_OPTION_THM;
    FORALL_PAIR_THM;
    RING_ADD;
    weierstrass_curve;
    weierstrass_neg;
    weierstrass_add], sufficient2;
qed by REWRITE_TAC [FIELD_CHAR_NOT2], sufficient;
|miz}));;

let WEIERSTRASS_ADD_SYM = Miz3_inline.prove
 (`!f a (b:A) p q.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_curve(f,a,b) p /\ weierstrass_curve(f,a,b) q
        ==> weierstrass_add (f,a,b) p q = weierstrass_add (f,a,b) q p`,
  ("@binding:EC/weierstrass.ml:180:4:WEIERSTRASS_ADD_SYM:0", {miz|!(f :(A)ring) a b p q.
    field (f :(A)ring) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    weierstrass_curve ((f :(A)ring),a,b) p /\
    weierstrass_curve ((f :(A)ring),a,b) q
    ==> weierstrass_add ((f :(A)ring),a,b) p q =
        weierstrass_add ((f :(A)ring),a,b) q p [1]
proof
  let f be (A)ring;
  let a b be A;
  !y1 y2 x1 x2.
      field f /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_pow f y1 2 =
       ring_add f (ring_pow f x1 3) (ring_add f (ring_mul f a x1) b)) /\
      x2 IN ring_carrier f /\
      y2 IN ring_carrier f /\
      ring_pow f y2 2 =
      ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
      ==> (if x1 = x2
           then if y1 = y2 /\ ~(y1 = ring_0 f)
                then let m =
                         ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x2 2))
                         a)
                         (ring_mul f (ring_of_num f 2) y2) in
                     let x3 =
                         ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) x2) in
                     let y3 =
                         ring_sub f (ring_mul f m (ring_sub f x2 x3))
                         y2 in
                     SOME (x3,y3)
                else NONE
           else let m =
                    ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
                let x3 = ring_sub f (ring_pow f m 2) (ring_add f x1 x2) in
                let y3 =
                    ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
                SOME (x3,y3)) =
          (if x2 = x1
           then if y2 = y1 /\ ~(y2 = ring_0 f)
                then let m =
                         ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x1 2))
                         a)
                         (ring_mul f (ring_of_num f 2) y1) in
                     let x3 =
                         ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) x1) in
                     let y3 =
                         ring_sub f (ring_mul f m (ring_sub f x1 x3))
                         y1 in
                     SOME (x3,y3)
                else NONE
           else let m =
                    ring_div f (ring_sub f y1 y2) (ring_sub f x1 x2) in
                let x3 = ring_sub f (ring_pow f m 2) (ring_add f x2 x1) in
                let y3 =
                    ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 in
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
    ring_pow f (ring_0 f) 2 =
    ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
    ==> (let m =
    ring_div f
    (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
    (ring_mul f (ring_of_num f 2) (ring_0 f)) in
    let x3 = ring_sub f (ring_pow f m 2) (ring_mul f (ring_of_num f 2) x2) in
    let y3 = ring_sub f (ring_mul f m (ring_sub f x2 x3)) (ring_0 f) in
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
          ring_pow f (ring_0 f) 2 =
          ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
      ==> (let m =
               ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
               a)
               (ring_mul f (ring_of_num f 2) (ring_0 f)) in
           let x3 =
               ring_sub f (ring_pow f m 2)
               (ring_mul f (ring_of_num f 2) x2) in
           let y3 =
               ring_sub f (ring_mul f m (ring_sub f x2 x3)) (ring_0 f) in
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
            ring_pow f (ring_0 f) 2 =
            ring_add f (ring_pow f x2 3)
            (ring_add f (ring_mul f a x2) b)
        ==> (let m =
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                 a)
                 (ring_mul f (ring_of_num f 2) (ring_0 f)) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_mul f (ring_of_num f 2) x2) in
             let y3 =
                 ring_sub f (ring_mul f m (ring_sub f x2 x3))
                 (ring_0 f) in
             SOME (x3,y3)) =
            NONE [10]
        proof
          assume ~(ring_0 f = ring_0 f) [11];
          !m x3 y3.
              ring_sub f (ring_mul f m (ring_sub f x2 x3)) (ring_0 f) =
              y3
              ==> ring_sub f (ring_pow f m 2)
                  (ring_mul f (ring_of_num f 2) x2) =
                  x3
              ==> ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                  a)
                  (ring_mul f (ring_of_num f 2) (ring_0 f)) =
                  m
              ==> field f /\
                  a IN ring_carrier f /\
                  b IN ring_carrier f /\
                  x2 IN ring_carrier f /\
                  ring_0 f IN ring_carrier f /\
                  ring_pow f (ring_0 f) 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> SOME (x3,y3) = NONE [12]
          proof
            let m x3 y3 be A;
            assume ring_sub f (ring_mul f m (ring_sub f x2 x3))
                   (ring_0 f) =
                   y3 [13];
            assume ring_sub f (ring_pow f m 2)
                   (ring_mul f (ring_of_num f 2) x2) =
                   x3 [14];
            assume ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                   a)
                   (ring_mul f (ring_of_num f 2) (ring_0 f)) =
                   m [15];
            ring_pow f (ring_0 f) 2 =
            ring_add f (ring_pow f x2 3)
            (ring_add f (ring_mul f a x2) b)
            ==> ring_0 f IN ring_carrier f
            ==> x2 IN ring_carrier f
            ==> b IN ring_carrier f
            ==> a IN ring_carrier f
            ==> field f
            ==> F [16]
            proof
              assume ring_pow f (ring_0 f) 2 =
                     ring_add f (ring_pow f x2 3)
                     (ring_add f (ring_mul f a x2) b) [17];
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
              ring_pow f (ring_0 f) 2 =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a x2) b)) [23]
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
    ring_pow f y1 2 =
    ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
    ==> NONE =
    (let m =
    ring_div f
    (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a)
    (ring_mul f (ring_of_num f 2) y1) in
    let x3 = ring_sub f (ring_pow f m 2) (ring_mul f (ring_of_num f 2) x2) in
    let y3 = ring_sub f (ring_mul f m (ring_sub f x2 x3)) y1 in SOME (x3,y3)) [24]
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
          ring_pow f y1 2 =
          ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
      ==> NONE =
          (let m =
               ring_div f
               (ring_add f
                (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
               a)
               (ring_mul f (ring_of_num f 2) y1) in
           let x3 =
               ring_sub f (ring_pow f m 2)
               (ring_mul f (ring_of_num f 2) x2) in
           let y3 = ring_sub f (ring_mul f m (ring_sub f x2 x3)) y1 in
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
            ring_pow f y1 2 =
            ring_add f (ring_pow f x2 3)
            (ring_add f (ring_mul f a x2) b)
        ==> NONE =
            (let m =
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                 a)
                 (ring_mul f (ring_of_num f 2) y1) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_mul f (ring_of_num f 2) x2) in
             let y3 = ring_sub f (ring_mul f m (ring_sub f x2 x3)) y1 in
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
              ring_pow f y1 2 =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a x2) b)
          ==> NONE =
              (let m =
                   ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                   a)
                   (ring_mul f (ring_of_num f 2) y1) in
               let x3 =
                   ring_sub f (ring_pow f m 2)
                   (ring_mul f (ring_of_num f 2) x2) in
               let y3 = ring_sub f (ring_mul f m (ring_sub f x2 x3)) y1 in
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
                ring_pow f y1 2 =
                ring_add f (ring_pow f x2 3)
                (ring_add f (ring_mul f a x2) b)
            ==> NONE =
                (let m =
                     ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                     a)
                     (ring_mul f (ring_of_num f 2) y1) in
                 let x3 =
                     ring_sub f (ring_pow f m 2)
                     (ring_mul f (ring_of_num f 2) x2) in
                 let y3 =
                     ring_sub f (ring_mul f m (ring_sub f x2 x3)) y1 in
                 SOME (x3,y3)) [36]
            proof
              assume ~(y1 = ring_0 f) [37];
              assume ~(y1 = y1) [38];
              !m x3 y3.
                  ring_sub f (ring_mul f m (ring_sub f x2 x3)) y1 = y3
                  ==> ring_sub f (ring_pow f m 2)
                      (ring_mul f (ring_of_num f 2) x2) =
                      x3
                  ==> ring_div f
                      (ring_add f
                       (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                      a)
                      (ring_mul f (ring_of_num f 2) y1) =
                      m
                  ==> field f /\
                      a IN ring_carrier f /\
                      b IN ring_carrier f /\
                      x2 IN ring_carrier f /\
                      y1 IN ring_carrier f /\
                      ring_pow f y1 2 =
                      ring_add f (ring_pow f x2 3)
                      (ring_add f (ring_mul f a x2) b)
                  ==> NONE = SOME (x3,y3) [39]
              proof
                let m x3 y3 be A;
                assume ring_sub f (ring_mul f m (ring_sub f x2 x3)) y1 =
                       y3 [40];
                assume ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2) x2) =
                       x3 [41];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f x2 2))
                       a)
                       (ring_mul f (ring_of_num f 2) y1) =
                       m [42];
                ring_pow f y1 2 =
                ring_add f (ring_pow f x2 3)
                (ring_add f (ring_mul f a x2) b)
                ==> y1 IN ring_carrier f
                ==> x2 IN ring_carrier f
                ==> b IN ring_carrier f
                ==> a IN ring_carrier f
                ==> field f
                ==> F [43]
                proof
                  assume ring_pow f y1 2 =
                         ring_add f (ring_pow f x2 3)
                         (ring_add f (ring_mul f a x2) b) [44];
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
                  ring_pow f y1 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)) [50]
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
            ring_pow f y1 2 =
            ring_add f (ring_pow f x2 3)
            (ring_add f (ring_mul f a x2) b)
        ==> NONE =
            (let m =
                 ring_div f
                 (ring_add f
                  (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                 a)
                 (ring_mul f (ring_of_num f 2) y1) in
             let x3 =
                 ring_sub f (ring_pow f m 2)
                 (ring_mul f (ring_of_num f 2) x2) in
             let y3 = ring_sub f (ring_mul f m (ring_sub f x2 x3)) y1 in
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
              ring_pow f y1 2 =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a x2) b)
          ==> NONE =
              (let m =
                   ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                   a)
                   (ring_mul f (ring_of_num f 2) y1) in
               let x3 =
                   ring_sub f (ring_pow f m 2)
                   (ring_mul f (ring_of_num f 2) x2) in
               let y3 = ring_sub f (ring_mul f m (ring_sub f x2 x3)) y1 in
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
                ring_pow f (ring_0 f) 2 =
                ring_add f (ring_pow f x2 3)
                (ring_add f (ring_mul f a x2) b)
            ==> NONE =
                (let m =
                     ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                     a)
                     (ring_mul f (ring_of_num f 2) (ring_0 f)) in
                 let x3 =
                     ring_sub f (ring_pow f m 2)
                     (ring_mul f (ring_of_num f 2) x2) in
                 let y3 =
                     ring_sub f (ring_mul f m (ring_sub f x2 x3))
                     (ring_0 f) in
                 SOME (x3,y3)) [56]
            proof
              assume ~(ring_0 f = ring_0 f) [57];
              !m x3 y3.
                  ring_sub f (ring_mul f m (ring_sub f x2 x3))
                  (ring_0 f) =
                  y3
                  ==> ring_sub f (ring_pow f m 2)
                      (ring_mul f (ring_of_num f 2) x2) =
                      x3
                  ==> ring_div f
                      (ring_add f
                       (ring_mul f (ring_of_num f 3) (ring_pow f x2 2))
                      a)
                      (ring_mul f (ring_of_num f 2) (ring_0 f)) =
                      m
                  ==> field f /\
                      a IN ring_carrier f /\
                      b IN ring_carrier f /\
                      x2 IN ring_carrier f /\
                      ring_0 f IN ring_carrier f /\
                      ring_pow f (ring_0 f) 2 =
                      ring_add f (ring_pow f x2 3)
                      (ring_add f (ring_mul f a x2) b)
                  ==> NONE = SOME (x3,y3) [58]
              proof
                let m x3 y3 be A;
                assume ring_sub f (ring_mul f m (ring_sub f x2 x3))
                       (ring_0 f) =
                       y3 [59];
                assume ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2) x2) =
                       x3 [60];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f x2 2))
                       a)
                       (ring_mul f (ring_of_num f 2) (ring_0 f)) =
                       m [61];
                ring_pow f (ring_0 f) 2 =
                ring_add f (ring_pow f x2 3)
                (ring_add f (ring_mul f a x2) b)
                ==> ring_0 f IN ring_carrier f
                ==> x2 IN ring_carrier f
                ==> b IN ring_carrier f
                ==> a IN ring_carrier f
                ==> field f
                ==> F [62]
                proof
                  assume ring_pow f (ring_0 f) 2 =
                         ring_add f (ring_pow f x2 3)
                         (ring_add f (ring_mul f a x2) b) [63];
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
                  ring_pow f (ring_0 f) 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)) [69]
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
    ring_pow f y1 2 =
    ring_add f (ring_pow f x1 3) (ring_add f (ring_mul f a x1) b)) /\
    x2 IN ring_carrier f /\
    y2 IN ring_carrier f /\
    ring_pow f y2 2 =
    ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
    ==> (let m = ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
    let x3 = ring_sub f (ring_pow f m 2) (ring_add f x1 x2) in
    let y3 = ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in SOME (x3,y3)) =
    (let m = ring_div f (ring_sub f y1 y2) (ring_sub f x1 x2) in
    let x3 = ring_sub f (ring_pow f m 2) (ring_add f x2 x1) in
    let y3 = ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 in SOME (x3,y3)) [70]
    proof
      assume ~(x1 = x2) [71];
      !m' m x3' y3' x3 y3.
          ring_sub f (ring_mul f m' (ring_sub f x1 x3')) y1 = y3'
          ==> ring_sub f (ring_pow f m' 2) (ring_add f x1 x2) = x3'
          ==> ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) = m'
          ==> ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 = y3
          ==> ring_sub f (ring_pow f m 2) (ring_add f x2 x1) = x3
          ==> ring_div f (ring_sub f y1 y2) (ring_sub f x1 x2) = m
          ==> field f /\
              a IN ring_carrier f /\
              b IN ring_carrier f /\
              (x1 IN ring_carrier f /\
               y1 IN ring_carrier f /\
               ring_pow f y1 2 =
               ring_add f (ring_pow f x1 3)
               (ring_add f (ring_mul f a x1) b)) /\
              x2 IN ring_carrier f /\
              y2 IN ring_carrier f /\
              ring_pow f y2 2 =
              ring_add f (ring_pow f x2 3)
              (ring_add f (ring_mul f a x2) b)
          ==> SOME (x3',y3') = SOME (x3,y3) [72]
      proof
        let m' m x3' y3' x3 y3 be A;
        assume ring_sub f (ring_mul f m' (ring_sub f x1 x3')) y1 = y3' [73];
        assume ring_sub f (ring_pow f m' 2) (ring_add f x1 x2) = x3' [74];
        assume ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) = m' [75];
        assume ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 = y3 [76];
        assume ring_sub f (ring_pow f m 2) (ring_add f x2 x1) = x3 [77];
        assume ring_div f (ring_sub f y1 y2) (ring_sub f x1 x2) = m [78];
        ring_pow f y2 2 =
        ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
        ==> y2 IN ring_carrier f
        ==> x2 IN ring_carrier f
        ==> ring_pow f y1 2 =
            ring_add f (ring_pow f x1 3)
            (ring_add f (ring_mul f a x1) b)
        ==> y1 IN ring_carrier f
        ==> x1 IN ring_carrier f
        ==> b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> field f
        ==> x3' = x3 [79]
        proof
          assume ring_pow f y2 2 =
                 ring_add f (ring_pow f x2 3)
                 (ring_add f (ring_mul f a x2) b) [80];
          assume y2 IN ring_carrier f [81];
          assume x2 IN ring_carrier f [82];
          assume ring_pow f y1 2 =
                 ring_add f (ring_pow f x1 3)
                 (ring_add f (ring_mul f a x1) b) [83];
          assume y1 IN ring_carrier f [84];
          assume x1 IN ring_carrier f [85];
          assume b IN ring_carrier f [86];
          assume a IN ring_carrier f [87];
          assume field f [88];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),71,78,77,76,75,74,73,88,87,86,85,84,83,82,81,80;
        ring_pow f y2 2 =
        ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
        ==> y2 IN ring_carrier f
        ==> x2 IN ring_carrier f
        ==> ring_pow f y1 2 =
            ring_add f (ring_pow f x1 3)
            (ring_add f (ring_mul f a x1) b)
        ==> y1 IN ring_carrier f
        ==> x1 IN ring_carrier f
        ==> b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> field f
        ==> y3' = y3 [89]
        proof
          assume ring_pow f y2 2 =
                 ring_add f (ring_pow f x2 3)
                 (ring_add f (ring_mul f a x2) b) [90];
          assume y2 IN ring_carrier f [91];
          assume x2 IN ring_carrier f [92];
          assume ring_pow f y1 2 =
                 ring_add f (ring_pow f x1 3)
                 (ring_add f (ring_mul f a x1) b) [93];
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
         ring_pow f y1 2 =
         ring_add f (ring_pow f x1 3) (ring_add f (ring_mul f a x1) b)) /\
        x2 IN ring_carrier f /\
        y2 IN ring_carrier f /\
        ring_pow f y2 2 =
        ring_add f (ring_pow f x2 3) (ring_add f (ring_mul f a x2) b)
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
       ring_pow f p2 2 =
       ring_add f (ring_pow f p1 3) (ring_add f (ring_mul f a p1) b)) /\
      p1' IN ring_carrier f /\
      p2' IN ring_carrier f /\
      ring_pow f p2' 2 =
      ring_add f (ring_pow f p1' 3) (ring_add f (ring_mul f a p1') b)
      ==> (if p1 = p1'
           then if p2 = p2' /\ ~(p2 = ring_0 f)
                then let m =
                         ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f p1' 2))
                         a)
                         (ring_mul f (ring_of_num f 2) p2') in
                     let x3 =
                         ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) p1') in
                     let y3 =
                         ring_sub f (ring_mul f m (ring_sub f p1' x3))
                         p2' in
                     SOME (x3,y3)
                else NONE
           else let m =
                    ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
                let x3 =
                    ring_sub f (ring_pow f m 2) (ring_add f p1 p1') in
                let y3 =
                    ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 in
                SOME (x3,y3)) =
          (if p1' = p1
           then if p2' = p2 /\ ~(p2' = ring_0 f)
                then let m =
                         ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f p1 2))
                         a)
                         (ring_mul f (ring_of_num f 2) p2) in
                     let x3 =
                         ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) p1) in
                     let y3 =
                         ring_sub f (ring_mul f m (ring_sub f p1 x3))
                         p2 in
                     SOME (x3,y3)
                else NONE
           else let m =
                    ring_div f (ring_sub f p2 p2') (ring_sub f p1 p1') in
                let x3 =
                    ring_sub f (ring_pow f m 2) (ring_add f p1' p1) in
                let y3 =
                    ring_sub f (ring_mul f m (ring_sub f p1' x3)) p2' in
                SOME (x3,y3)) [100] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x1:A";
  parse_term "y1:A";
  parse_term "x2:A";
  parse_term "y2:A"]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [FORALL_OPTION_THM;
  FORALL_PAIR_THM;
  RING_ADD;
  weierstrass_curve;
  weierstrass_add]),100;
|miz}));;

let WEIERSTRASS_ADD_ASSOC = prove
 (`!f a (b:A) p q r.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        weierstrass_nonsingular(f,a,b) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_curve(f,a,b) p /\
        weierstrass_curve(f,a,b) q /\
        weierstrass_curve(f,a,b) r
        ==> weierstrass_add (f,a,b) p (weierstrass_add (f,a,b) q r) =
            weierstrass_add (f,a,b) (weierstrass_add (f,a,b) p q) r`,
  let assoclemma = prove
   (`!f (a:A) b x1 y1 x2 y2.
          field f /\
          a IN ring_carrier f /\ b IN ring_carrier f /\
          weierstrass_curve(f,a,b) (SOME(x1,y1)) /\
          weierstrass_curve(f,a,b) (SOME(x2,y2))
          ==> (~(SOME(x2,y2) = SOME(x1,y1)) /\
               ~(SOME(x2,y2) = weierstrass_neg (f,a,b) (SOME(x1,y1))) <=>
               ~(x1 = x2))`,
    REWRITE_TAC[weierstrass_curve; weierstrass_neg; option_INJ; PAIR_EQ] THEN
    FIELD_TAC) in
  REWRITE_TAC[FIELD_CHAR_NOT23] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `f:A ring` THEN REPEAT DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC; RIGHT_IMP_FORALL_THM] THEN
  MATCH_MP_TAC ASSOCIATIVITY_LEMMA THEN
  MAP_EVERY EXISTS_TAC [`weierstrass_neg(f,a:A,b)`; `NONE:(A#A)option`] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC(CONJUNCT1 weierstrass_curve :: CONJUNCT1 weierstrass_neg ::
              fst(chop_list 2 (CONJUNCTS weierstrass_add))) THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC] THENL
   [REPEAT CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`] THEN
    TRY(MAP_EVERY X_GEN_TAC [`x2:A`; `y2:A`]) THEN
    TRY(MAP_EVERY X_GEN_TAC [`x3:A`; `y3:A`]);
    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`] THEN
    ASM_SIMP_TAC[assoclemma; DE_MORGAN_THM] THEN
    REWRITE_TAC[option_DISTINCT] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[weierstrass_curve] THEN
    STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[weierstrass_add]] THEN
  REWRITE_TAC[weierstrass_curve; weierstrass_add; weierstrass_neg] THEN
  REPEAT(GEN_TAC ORELSE CONJ_TAC) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REPEAT LET_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[weierstrass_curve; weierstrass_add; weierstrass_neg] THEN
  REPEAT(GEN_TAC ORELSE CONJ_TAC) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REPEAT LET_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
    (fun th -> is_eq(concl th) && is_var(lhand(concl th)) &&
               is_var(rand(concl th))))) THEN
  TRY RING_CARRIER_TAC THEN
  (FIELD_TAC ORELSE
   (RULE_ASSUM_TAC(REWRITE_RULE[weierstrass_nonsingular]) THEN FIELD_TAC)) THEN
  NOT_RING_CHAR_DIVIDES_TAC);;

let WEIERSTRASS_GROUP = Miz3_inline.prove
 (`!f a (b:A).
      field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
      a IN ring_carrier f /\ b IN ring_carrier f /\
      weierstrass_nonsingular(f,a,b)
      ==> group_carrier(weierstrass_group(f,a,b)) = weierstrass_curve(f,a,b) /\
          group_id(weierstrass_group(f,a,b)) = NONE /\
          group_inv(weierstrass_group(f,a,b)) = weierstrass_neg(f,a,b) /\
          group_mul(weierstrass_group(f,a,b)) = weierstrass_add(f,a,b)`,
  ("@binding:EC/weierstrass.ml:263:4:WEIERSTRASS_GROUP:0", {miz|!(f:(A)ring) a b. (field f /\
~(ring_char f = 2) /\
~(ring_char f = 3) /\
a IN ring_carrier f /\
b IN ring_carrier f /\
weierstrass_nonsingular (f,a,b)
==> group_carrier (weierstrass_group (f,a,b)) =
    weierstrass_curve (f,a,b) /\
    group_id (weierstrass_group (f,a,b)) = NONE /\
    group_inv (weierstrass_group (f,a,b)) = weierstrass_neg (f,a,b) /\
    group_mul (weierstrass_group (f,a,b)) = weierstrass_add (f,a,b))
proof
  let f be (A)ring;
  let a b be A;
  assume field f /\
  ~(ring_char f = 2) /\
  ~(ring_char f = 3) /\
  a IN ring_carrier f /\
  b IN ring_carrier f /\
  weierstrass_nonsingular (f,a,b) [hyp];
  NONE IN weierstrass_curve (f,a,b) [branch] by REWRITE_TAC [IN; weierstrass_curve];
  forall x.
      x IN weierstrass_curve (f,a,b)
      ==> weierstrass_neg (f,a,b) x IN weierstrass_curve (f,a,b) [branch2] by (REWRITE_TAC [IN] THEN ASM_SIMP_TAC [WEIERSTRASS_CURVE_NEG; FIELD_IMP_INTEGRAL_DOMAIN]), hyp;
  forall x y.
      x IN weierstrass_curve (f,a,b) /\ y IN weierstrass_curve (f,a,b)
      ==> weierstrass_add (f,a,b) x y IN weierstrass_curve (f,a,b) [branch3] by (REWRITE_TAC [IN] THEN ASM_SIMP_TAC [WEIERSTRASS_CURVE_ADD]), hyp;
  forall x y z.
      x IN weierstrass_curve (f,a,b) /\
      y IN weierstrass_curve (f,a,b) /\
      z IN weierstrass_curve (f,a,b)
      ==> weierstrass_add (f,a,b) x (weierstrass_add (f,a,b) y z) =
          weierstrass_add (f,a,b) (weierstrass_add (f,a,b) x y) z [branch4] by (REWRITE_TAC [IN] THEN ASM_SIMP_TAC [WEIERSTRASS_ADD_ASSOC]), hyp;
  forall x.
      x IN weierstrass_curve (f,a,b)
      ==> weierstrass_add (f,a,b) NONE x = x /\
          weierstrass_add (f,a,b) x NONE = x [branch5] by REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM; weierstrass_add];
  forall x.
      x IN weierstrass_curve (f,a,b)
      ==> weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) x) x = NONE /\
          weierstrass_add (f,a,b) x (weierstrass_neg (f,a,b) x) = NONE [branch6]
  proof
    forall x.
        weierstrass_curve (f,a,b) x
        ==> weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) x) x = NONE /\
            weierstrass_add (f,a,b) x (weierstrass_neg (f,a,b) x) = NONE [sufficient3]
    proof
      let x be (A#A)option;
      assume weierstrass_curve (f,a,b) x [hyp2];
      weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) x) x = NONE /\
      weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) x) x =
      weierstrass_add (f,a,b) x (weierstrass_neg (f,a,b) x) [sufficient4]
      proof
        thus weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) x) x = NONE by ASM_SIMP_TAC [WEIERSTRASS_ADD_LNEG], hyp, hyp2;
        thus weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) x) x =
        weierstrass_add (f,a,b) x (weierstrass_neg (f,a,b) x)
        proof
          field f /\
          a IN ring_carrier f /\
          b IN ring_carrier f /\
          weierstrass_curve (f,a,b) (weierstrass_neg (f,a,b) x) /\
          weierstrass_curve (f,a,b) x [sufficient5] by ASM_SIMP_TAC [WEIERSTRASS_CURVE_NEG; FIELD_IMP_INTEGRAL_DOMAIN], hyp, hyp2;
        qed by MATCH_MP_TAC WEIERSTRASS_ADD_SYM, sufficient5;
      end;
    qed by MATCH_MP_TAC (MESON [] `x = a /\ x = y ==> x = a /\ y = a`), sufficient4;
  qed by REWRITE_TAC [IN], sufficient3;
  NONE IN weierstrass_curve (f,a,b) /\
  (forall x.
       x IN weierstrass_curve (f,a,b)
       ==> weierstrass_neg (f,a,b) x IN weierstrass_curve (f,a,b)) /\
  (forall x y.
       x IN weierstrass_curve (f,a,b) /\ y IN weierstrass_curve (f,a,b)
       ==> weierstrass_add (f,a,b) x y IN weierstrass_curve (f,a,b)) /\
  (forall x y z.
       x IN weierstrass_curve (f,a,b) /\
       y IN weierstrass_curve (f,a,b) /\
       z IN weierstrass_curve (f,a,b)
       ==> weierstrass_add (f,a,b) x (weierstrass_add (f,a,b) y z) =
           weierstrass_add (f,a,b) (weierstrass_add (f,a,b) x y) z) /\
  (forall x.
       x IN weierstrass_curve (f,a,b)
       ==> weierstrass_add (f,a,b) NONE x = x /\
           weierstrass_add (f,a,b) x NONE = x) /\
  (forall x.
       x IN weierstrass_curve (f,a,b)
       ==> weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) x) x = NONE /\
           weierstrass_add (f,a,b) x (weierstrass_neg (f,a,b) x) = NONE) [sufficient2] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3, branch4, branch5, branch6;
  group_operations (weierstrass_group (f,a,b)) =
  weierstrass_curve (f,a,b),
  NONE,
  weierstrass_neg (f,a,b),
  weierstrass_add (f,a,b) [sufficient] by REWRITE_TAC [weierstrass_group; GSYM (CONJUNCT2 group_tybij)], sufficient2;
qed by REWRITE_TAC [group_carrier; group_id; group_inv; group_mul; GSYM PAIR_EQ], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Easily computable endomorphisms in some special Weierstrass curves.       *)
(* (x,y) |-> (c * x,y) where c^3 = 1 for curves y^2 = x^3 + b.               *)
(* (x,y) |-> (-x, c * y) where c^4 = 1 for curves y^2 = x^3 + a * x.         *)
(* ------------------------------------------------------------------------- *)

let weierstrass_triplex = define
 `weierstrass_triplex f (c:A) NONE = NONE /\
  weierstrass_triplex f c (SOME(x:A,y:A)) = SOME(ring_mul f c x,y)`;;

let GROUP_ENDOMORPHISM_TRIPLEX = Miz3_inline.prove
 (`!f a b c:A.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_nonsingular (f,a,b) /\
        c IN ring_carrier f /\ ring_pow f c 3 = ring_1 f /\ a = ring_0 f
        ==> group_endomorphism (weierstrass_group(f,a,b))
                               (weierstrass_triplex f c)`,
  ("@binding:EC/weierstrass.ml:299:4:GROUP_ENDOMORPHISM_TRIPLEX:0", {miz|!(f :(A)ring) a b c.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    ~(ring_char (f :(A)ring) = 3) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    weierstrass_nonsingular ((f :(A)ring),a,b) /\
    c IN ring_carrier (f :(A)ring) /\
    ring_pow (f :(A)ring) c 3 = ring_1 (f :(A)ring) /\
    a = ring_0 (f :(A)ring)
    ==> group_endomorphism (weierstrass_group ((f :(A)ring),a,b))
        (weierstrass_triplex (f :(A)ring) c) [1]
proof
  !a b c (f :(A)ring).
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      ~(ring_char (f :(A)ring) = 3) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      weierstrass_nonsingular ((f :(A)ring),a,b) /\
      c IN ring_carrier (f :(A)ring) /\
      ring_pow (f :(A)ring) c 3 = ring_1 (f :(A)ring) /\
      a = ring_0 (f :(A)ring)
      ==> group_endomorphism (weierstrass_group ((f :(A)ring),a,b))
          (weierstrass_triplex (f :(A)ring) c) [2]
  proof
    let a b c be A;
    let f be (A)ring;
    a = ring_0 f
    ==> field f /\
    ~(ring_char f = 2) /\
    ~(ring_char f = 3) /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    weierstrass_nonsingular (f,a,b) /\
    c IN ring_carrier f /\
    ring_pow f c 3 = ring_1 f /\
    a = ring_0 f
    ==> group_endomorphism (weierstrass_group (f,a,b)) (weierstrass_triplex f c) [3]
    proof
      assume a = ring_0 f [4];
      ring_pow f c 3 = ring_1 f
      ==> c IN ring_carrier f
      ==> weierstrass_nonsingular (f,ring_0 f,b)
      ==> b IN ring_carrier f
      ==> ring_0 f IN ring_carrier f
      ==> ~num_divides (ring_char f) 3
      ==> ~num_divides (ring_char f) 2
      ==> field f
      ==> (!x.
               x IN weierstrass_curve (f,ring_0 f,b)
               ==> weierstrass_triplex f c x IN
                   weierstrass_curve (f,ring_0 f,b)) /\
          (!x y.
               x IN weierstrass_curve (f,ring_0 f,b) /\
               y IN weierstrass_curve (f,ring_0 f,b)
               ==> weierstrass_triplex f c
                   (weierstrass_add (f,ring_0 f,b) x y) =
                   weierstrass_add (f,ring_0 f,b)
                   (weierstrass_triplex f c x)
                   (weierstrass_triplex f c y)) [5]
      proof
        assume ring_pow f c 3 = ring_1 f [6];
        assume c IN ring_carrier f [7];
        assume weierstrass_nonsingular (f,ring_0 f,b) [8];
        assume b IN ring_carrier f [9];
        assume ring_0 f IN ring_carrier f [10];
        assume ~num_divides (ring_char f) 3 [11];
        assume ~num_divides (ring_char f) 2 [12];
        assume field f [13];
        !p2 p1.
            ring_pow f p2 2 =
            ring_add f (ring_pow f p1 3)
            (ring_add f (ring_mul f (ring_0 f) p1) b)
            ==> p2 IN ring_carrier f
            ==> p1 IN ring_carrier f
            ==> ring_mul f c p1 IN ring_carrier f [14]
        proof
          let p2 p1 be A;
          assume ring_pow f p2 2 =
                 ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f (ring_0 f) p1) b) [15];
          assume p2 IN ring_carrier f [16];
          assume p1 IN ring_carrier f [17];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),13,12,11,10,9,8,7,6,17,16,15;
        !p1 p2.
            ring_pow f p2 2 =
            ring_add f (ring_pow f p1 3)
            (ring_add f (ring_mul f (ring_0 f) p1) b)
            ==> p2 IN ring_carrier f
            ==> p1 IN ring_carrier f
            ==> p2 IN ring_carrier f [18]
        proof
          let p1 p2 be A;
          assume ring_pow f p2 2 =
                 ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f (ring_0 f) p1) b) [19];
          assume p2 IN ring_carrier f [20];
          assume p1 IN ring_carrier f [21];
        qed by ACCEPT_TAC,20;
        !p2 p1.
            ring_pow f p2 2 =
            ring_add f (ring_pow f p1 3)
            (ring_add f (ring_mul f (ring_0 f) p1) b)
            ==> p2 IN ring_carrier f
            ==> p1 IN ring_carrier f
            ==> ring_pow f p2 2 =
                ring_add f (ring_pow f (ring_mul f c p1) 3)
                (ring_add f (ring_mul f (ring_0 f) (ring_mul f c p1))
                b) [22]
        proof
          let p2 p1 be A;
          assume ring_pow f p2 2 =
                 ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f (ring_0 f) p1) b) [23];
          assume p2 IN ring_carrier f [24];
          assume p1 IN ring_carrier f [25];
          ring_pow f p2 2 =
          ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f (ring_0 f) p1) b)
          ==> p2 IN ring_carrier f
          ==> p1 IN ring_carrier f
          ==> ring_pow f c 3 = ring_1 f
          ==> c IN ring_carrier f
          ==> ~(ring_add f
                (ring_mul f (ring_of_num f 4)
                (ring_pow f (ring_0 f) 3))
                (ring_mul f (ring_of_num f 27) (ring_pow f b 2)) =
                ring_0 f)
          ==> ring_pow f p2 2 =
              ring_add f (ring_pow f (ring_mul f c p1) 3)
              (ring_add f (ring_mul f (ring_0 f) (ring_mul f c p1)) b) [26]
          proof
            assume ring_pow f p2 2 =
                   ring_add f (ring_pow f p1 3)
                   (ring_add f (ring_mul f (ring_0 f) p1) b) [27];
            assume p2 IN ring_carrier f [28];
            assume p1 IN ring_carrier f [29];
            assume ring_pow f c 3 = ring_1 f [30];
            assume c IN ring_carrier f [31];
            assume ~(ring_add f
                     (ring_mul f (ring_of_num f 4)
                     (ring_pow f (ring_0 f) 3))
                     (ring_mul f (ring_of_num f 27) (ring_pow f b 2)) =
                     ring_0 f) [32];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),13,12,11,10,9,32,31,30,29,28,27;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])),13,12,11,10,9,8,7,6,25,24,23,26;
        !p2' p2 p1' p1.
            ring_pow f p2' 2 =
            ring_add f (ring_pow f p1' 3)
            (ring_add f (ring_mul f (ring_0 f) p1') b)
            ==> p2' IN ring_carrier f
            ==> p1' IN ring_carrier f
            ==> ring_pow f p2 2 =
                ring_add f (ring_pow f p1 3)
                (ring_add f (ring_mul f (ring_0 f) p1) b)
            ==> p2 IN ring_carrier f
            ==> p1 IN ring_carrier f
            ==> weierstrass_triplex f c
                (if p1 = p1'
                 then if p2 = p2' /\ ~(p2 = ring_0 f)
                      then let m =
                               ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f p1 2))
                               (ring_0 f))
                               (ring_mul f (ring_of_num f 2) p2) in
                           let x3 =
                               ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) p1) in
                           let y3 =
                               ring_sub f
                               (ring_mul f m (ring_sub f p1 x3))
                               p2 in
                           SOME (x3,y3)
                      else NONE
                 else let m =
                          ring_div f (ring_sub f p2' p2)
                          (ring_sub f p1' p1) in
                      let x3 =
                          ring_sub f (ring_pow f m 2)
                          (ring_add f p1 p1') in
                      let y3 =
                          ring_sub f (ring_mul f m (ring_sub f p1 x3))
                          p2 in
                      SOME (x3,y3)) =
                (if ring_mul f c p1 = ring_mul f c p1'
                 then if p2 = p2' /\ ~(p2 = ring_0 f)
                      then let m =
                               ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f (ring_mul f c p1) 2))
                               (ring_0 f))
                               (ring_mul f (ring_of_num f 2) p2) in
                           let x3 =
                               ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2)
                               (ring_mul f c p1)) in
                           let y3 =
                               ring_sub f
                               (ring_mul f m
                               (ring_sub f (ring_mul f c p1) x3))
                               p2 in
                           SOME (x3,y3)
                      else NONE
                 else let m =
                          ring_div f (ring_sub f p2' p2)
                          (ring_sub f (ring_mul f c p1')
                          (ring_mul f c p1)) in
                      let x3 =
                          ring_sub f (ring_pow f m 2)
                          (ring_add f (ring_mul f c p1)
                          (ring_mul f c p1')) in
                      let y3 =
                          ring_sub f
                          (ring_mul f m
                          (ring_sub f (ring_mul f c p1) x3))
                          p2 in
                      SOME (x3,y3)) [33]
        proof
          let p2' p2 p1' p1 be A;
          assume ring_pow f p2' 2 =
                 ring_add f (ring_pow f p1' 3)
                 (ring_add f (ring_mul f (ring_0 f) p1') b) [34];
          assume p2' IN ring_carrier f [35];
          assume p1' IN ring_carrier f [36];
          assume ring_pow f p2 2 =
                 ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f (ring_0 f) p1) b) [37];
          assume p2 IN ring_carrier f [38];
          assume p1 IN ring_carrier f [39];
          p2 = p2' /\ ~(p2 = ring_0 f)
          ==> p1 = p1'
          ==> weierstrass_triplex f c
              (let m =
                   ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                   (ring_0 f))
                   (ring_mul f (ring_of_num f 2) p2') in
               let x3 =
                   ring_sub f (ring_pow f m 2)
                   (ring_mul f (ring_of_num f 2) p1') in
               let y3 =
                   ring_sub f (ring_mul f m (ring_sub f p1' x3)) p2' in
               SOME (x3,y3)) =
              (let m =
                   ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3)
                    (ring_pow f (ring_mul f c p1') 2))
                   (ring_0 f))
                   (ring_mul f (ring_of_num f 2) p2') in
               let x3 =
                   ring_sub f (ring_pow f m 2)
                   (ring_mul f (ring_of_num f 2) (ring_mul f c p1')) in
               let y3 =
                   ring_sub f
                   (ring_mul f m (ring_sub f (ring_mul f c p1') x3))
                   p2' in
               SOME (x3,y3)) [40]
          proof
            assume p2 = p2' /\ ~(p2 = ring_0 f) [41];
            assume p1 = p1' [42];
            !m' m x3' y3' x3 y3.
                ring_sub f (ring_mul f m' (ring_sub f p1' x3')) p2' =
                y3'
                ==> ring_sub f (ring_pow f m' 2)
                    (ring_mul f (ring_of_num f 2) p1') =
                    x3'
                ==> ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                    (ring_0 f))
                    (ring_mul f (ring_of_num f 2) p2') =
                    m'
                ==> ring_sub f
                    (ring_mul f m (ring_sub f (ring_mul f c p1') x3))
                    p2' =
                    y3
                ==> ring_sub f (ring_pow f m 2)
                    (ring_mul f (ring_of_num f 2) (ring_mul f c p1')) =
                    x3
                ==> ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_mul f c p1') 2))
                    (ring_0 f))
                    (ring_mul f (ring_of_num f 2) p2') =
                    m
                ==> weierstrass_triplex f c (SOME (x3',y3')) =
                    SOME (x3,y3) [43]
            proof
              let m' m x3' y3' x3 y3 be A;
              assume ring_sub f (ring_mul f m' (ring_sub f p1' x3'))
                     p2' =
                     y3' [44];
              assume ring_sub f (ring_pow f m' 2)
                     (ring_mul f (ring_of_num f 2) p1') =
                     x3' [45];
              assume ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                     (ring_0 f))
                     (ring_mul f (ring_of_num f 2) p2') =
                     m' [46];
              assume ring_sub f
                     (ring_mul f m (ring_sub f (ring_mul f c p1') x3))
                     p2' =
                     y3 [47];
              assume ring_sub f (ring_pow f m 2)
                     (ring_mul f (ring_of_num f 2) (ring_mul f c p1')) =
                     x3 [48];
              assume ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f (ring_mul f c p1') 2))
                     (ring_0 f))
                     (ring_mul f (ring_of_num f 2) p2') =
                     m [49];
              ring_sub f (ring_mul f m' (ring_sub f p1' x3')) p2' = y3'
              ==> ring_sub f (ring_pow f m' 2)
                  (ring_mul f (ring_of_num f 2) p1') =
                  x3'
              ==> ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                  (ring_0 f))
                  (ring_mul f (ring_of_num f 2) p2') =
                  m'
              ==> ring_sub f
                  (ring_mul f m (ring_sub f (ring_mul f c p1') x3))
                  p2' =
                  y3
              ==> ring_sub f (ring_pow f m 2)
                  (ring_mul f (ring_of_num f 2) (ring_mul f c p1')) =
                  x3
              ==> ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_mul f c p1') 2))
                  (ring_0 f))
                  (ring_mul f (ring_of_num f 2) p2') =
                  m
              ==> p2 = p2' /\ ~(p2 = ring_0 f)
              ==> p1 = p1'
              ==> ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f (ring_0 f) p1') b)
              ==> p2' IN ring_carrier f
              ==> p1' IN ring_carrier f
              ==> ring_pow f p2 2 =
                  ring_add f (ring_pow f p1 3)
                  (ring_add f (ring_mul f (ring_0 f) p1) b)
              ==> p2 IN ring_carrier f
              ==> p1 IN ring_carrier f
              ==> ring_pow f c 3 = ring_1 f
              ==> c IN ring_carrier f
              ==> ~(ring_add f
                    (ring_mul f (ring_of_num f 4)
                    (ring_pow f (ring_0 f) 3))
                    (ring_mul f (ring_of_num f 27) (ring_pow f b 2)) =
                    ring_0 f)
              ==> ring_mul f c x3' = x3 /\ y3' = y3 [50]
              proof
                assume ring_sub f (ring_mul f m' (ring_sub f p1' x3'))
                       p2' =
                       y3' [51];
                assume ring_sub f (ring_pow f m' 2)
                       (ring_mul f (ring_of_num f 2) p1') =
                       x3' [52];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f p1' 2))
                       (ring_0 f))
                       (ring_mul f (ring_of_num f 2) p2') =
                       m' [53];
                assume ring_sub f
                       (ring_mul f m
                       (ring_sub f (ring_mul f c p1') x3))
                       p2' =
                       y3 [54];
                assume ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f c p1')) =
                       x3 [55];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f (ring_mul f c p1') 2))
                       (ring_0 f))
                       (ring_mul f (ring_of_num f 2) p2') =
                       m [56];
                assume p2 = p2' /\ ~(p2 = ring_0 f) [57];
                assume p1 = p1' [58];
                assume ring_pow f p2' 2 =
                       ring_add f (ring_pow f p1' 3)
                       (ring_add f (ring_mul f (ring_0 f) p1') b) [59];
                assume p2' IN ring_carrier f [60];
                assume p1' IN ring_carrier f [61];
                assume ring_pow f p2 2 =
                       ring_add f (ring_pow f p1 3)
                       (ring_add f (ring_mul f (ring_0 f) p1) b) [62];
                assume p2 IN ring_carrier f [63];
                assume p1 IN ring_carrier f [64];
                assume ring_pow f c 3 = ring_1 f [65];
                assume c IN ring_carrier f [66];
                assume ~(ring_add f
                         (ring_mul f (ring_of_num f 4)
                         (ring_pow f (ring_0 f) 3))
                         (ring_mul f (ring_of_num f 27)
                         (ring_pow f b 2)) =
                         ring_0 f) [67];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),13,12,11,10,9,67,66,65,64,63,62,61,60,59,58,57,56,55,54,53,52,51;
              ring_mul f c x3' = x3 /\ y3' = y3 [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])),13,12,11,10,9,8,7,6,39,38,37,36,35,34,42,41,49,48,47,46,45,44,50;
              SOME (ring_mul f c x3',y3') = SOME (x3,y3) [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),13,12,11,10,9,8,7,6,39,38,37,36,35,34,42,41,49,48,47,46,45,44,68;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_triplex]),13,12,11,10,9,8,7,6,39,38,37,36,35,34,42,41,49,48,47,46,45,44,69;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),13,12,11,10,9,8,7,6,39,38,37,36,35,34,42,41,43;
          ~(p2 = p2' /\ ~(p2 = ring_0 f))
          ==> p1 = p1'
          ==> weierstrass_triplex f c NONE = NONE [70]
          proof
            assume ~(p2 = p2' /\ ~(p2 = ring_0 f)) [71];
            assume p1 = p1' [72];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [weierstrass_triplex]),13,12,11,10,9,8,7,6,39,38,37,36,35,34,72,71;
          p2 = p2' /\ ~(p2 = ring_0 f)
          ==> ring_mul f c p1 = ring_mul f c p1'
          ==> ~(p1 = p1')
          ==> weierstrass_triplex f c
              (let m =
                   ring_div f (ring_sub f p2' p2') (ring_sub f p1' p1) in
               let x3 = ring_sub f (ring_pow f m 2) (ring_add f p1 p1') in
               let y3 =
                   ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2' in
               SOME (x3,y3)) =
              (let m =
                   ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3)
                    (ring_pow f (ring_mul f c p1') 2))
                   (ring_0 f))
                   (ring_mul f (ring_of_num f 2) p2') in
               let x3 =
                   ring_sub f (ring_pow f m 2)
                   (ring_mul f (ring_of_num f 2) (ring_mul f c p1')) in
               let y3 =
                   ring_sub f
                   (ring_mul f m (ring_sub f (ring_mul f c p1') x3))
                   p2' in
               SOME (x3,y3)) [73]
          proof
            assume p2 = p2' /\ ~(p2 = ring_0 f) [74];
            assume ring_mul f c p1 = ring_mul f c p1' [75];
            assume ~(p1 = p1') [76];
            !m' m x3' y3' x3 y3.
                ring_sub f (ring_mul f m' (ring_sub f p1 x3')) p2' =
                y3'
                ==> ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                    x3'
                ==> ring_div f (ring_sub f p2' p2') (ring_sub f p1' p1) =
                    m'
                ==> ring_sub f
                    (ring_mul f m (ring_sub f (ring_mul f c p1') x3))
                    p2' =
                    y3
                ==> ring_sub f (ring_pow f m 2)
                    (ring_mul f (ring_of_num f 2) (ring_mul f c p1')) =
                    x3
                ==> ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_mul f c p1') 2))
                    (ring_0 f))
                    (ring_mul f (ring_of_num f 2) p2') =
                    m
                ==> weierstrass_triplex f c (SOME (x3',y3')) =
                    SOME (x3,y3) [77]
            proof
              let m' m x3' y3' x3 y3 be A;
              assume ring_sub f (ring_mul f m' (ring_sub f p1 x3')) p2' =
                     y3' [78];
              assume ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                     x3' [79];
              assume ring_div f (ring_sub f p2' p2')
                     (ring_sub f p1' p1) =
                     m' [80];
              assume ring_sub f
                     (ring_mul f m (ring_sub f (ring_mul f c p1') x3))
                     p2' =
                     y3 [81];
              assume ring_sub f (ring_pow f m 2)
                     (ring_mul f (ring_of_num f 2) (ring_mul f c p1')) =
                     x3 [82];
              assume ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f (ring_mul f c p1') 2))
                     (ring_0 f))
                     (ring_mul f (ring_of_num f 2) p2') =
                     m [83];
              ring_sub f (ring_mul f m' (ring_sub f p1 x3')) p2' = y3'
              ==> ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                  x3'
              ==> ring_div f (ring_sub f p2' p2') (ring_sub f p1' p1) =
                  m'
              ==> ring_sub f
                  (ring_mul f m (ring_sub f (ring_mul f c p1') x3))
                  p2' =
                  y3
              ==> ring_sub f (ring_pow f m 2)
                  (ring_mul f (ring_of_num f 2) (ring_mul f c p1')) =
                  x3
              ==> ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_mul f c p1') 2))
                  (ring_0 f))
                  (ring_mul f (ring_of_num f 2) p2') =
                  m
              ==> p2 = p2' /\ ~(p2 = ring_0 f)
              ==> ring_mul f c p1 = ring_mul f c p1'
              ==> ~(p1 = p1')
              ==> ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f (ring_0 f) p1') b)
              ==> p2' IN ring_carrier f
              ==> p1' IN ring_carrier f
              ==> ring_pow f p2 2 =
                  ring_add f (ring_pow f p1 3)
                  (ring_add f (ring_mul f (ring_0 f) p1) b)
              ==> p2 IN ring_carrier f
              ==> p1 IN ring_carrier f
              ==> ring_pow f c 3 = ring_1 f
              ==> c IN ring_carrier f
              ==> ~(ring_add f
                    (ring_mul f (ring_of_num f 4)
                    (ring_pow f (ring_0 f) 3))
                    (ring_mul f (ring_of_num f 27) (ring_pow f b 2)) =
                    ring_0 f)
              ==> ring_mul f c x3' = x3 /\ y3' = y3 [84]
              proof
                assume ring_sub f (ring_mul f m' (ring_sub f p1 x3'))
                       p2' =
                       y3' [85];
                assume ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                       x3' [86];
                assume ring_div f (ring_sub f p2' p2')
                       (ring_sub f p1' p1) =
                       m' [87];
                assume ring_sub f
                       (ring_mul f m
                       (ring_sub f (ring_mul f c p1') x3))
                       p2' =
                       y3 [88];
                assume ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f c p1')) =
                       x3 [89];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f (ring_mul f c p1') 2))
                       (ring_0 f))
                       (ring_mul f (ring_of_num f 2) p2') =
                       m [90];
                assume p2 = p2' /\ ~(p2 = ring_0 f) [91];
                assume ring_mul f c p1 = ring_mul f c p1' [92];
                assume ~(p1 = p1') [93];
                assume ring_pow f p2' 2 =
                       ring_add f (ring_pow f p1' 3)
                       (ring_add f (ring_mul f (ring_0 f) p1') b) [94];
                assume p2' IN ring_carrier f [95];
                assume p1' IN ring_carrier f [96];
                assume ring_pow f p2 2 =
                       ring_add f (ring_pow f p1 3)
                       (ring_add f (ring_mul f (ring_0 f) p1) b) [97];
                assume p2 IN ring_carrier f [98];
                assume p1 IN ring_carrier f [99];
                assume ring_pow f c 3 = ring_1 f [100];
                assume c IN ring_carrier f [101];
                assume ~(ring_add f
                         (ring_mul f (ring_of_num f 4)
                         (ring_pow f (ring_0 f) 3))
                         (ring_mul f (ring_of_num f 27)
                         (ring_pow f b 2)) =
                         ring_0 f) [102];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),13,12,11,10,9,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85;
              ring_mul f c x3' = x3 /\ y3' = y3 [103]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])),13,12,11,10,9,8,7,6,39,38,37,36,35,34,76,75,74,83,82,81,80,79,78,84;
              SOME (ring_mul f c x3',y3') = SOME (x3,y3) [104]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),13,12,11,10,9,8,7,6,39,38,37,36,35,34,76,75,74,83,82,81,80,79,78,103;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_triplex]),13,12,11,10,9,8,7,6,39,38,37,36,35,34,76,75,74,83,82,81,80,79,78,104;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),13,12,11,10,9,8,7,6,39,38,37,36,35,34,76,75,74,77;
          ~(p2 = p2' /\ ~(p2 = ring_0 f))
          ==> ring_mul f c p1 = ring_mul f c p1'
          ==> ~(p1 = p1')
          ==> weierstrass_triplex f c
              (let m =
                   ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
               let x3 = ring_sub f (ring_pow f m 2) (ring_add f p1 p1') in
               let y3 = ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 in
               SOME (x3,y3)) =
              NONE [105]
          proof
            assume ~(p2 = p2' /\ ~(p2 = ring_0 f)) [106];
            assume ring_mul f c p1 = ring_mul f c p1' [107];
            assume ~(p1 = p1') [108];
            !m x3 y3.
                ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 = y3
                ==> ring_sub f (ring_pow f m 2) (ring_add f p1 p1') =
                    x3
                ==> ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                    m
                ==> weierstrass_triplex f c (SOME (x3,y3)) = NONE [109]
            proof
              let m x3 y3 be A;
              assume ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 =
                     y3 [110];
              assume ring_sub f (ring_pow f m 2) (ring_add f p1 p1') =
                     x3 [111];
              assume ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                     m [112];
              ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 = y3
              ==> ring_sub f (ring_pow f m 2) (ring_add f p1 p1') = x3
              ==> ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                  m
              ==> ~(p2 = p2' /\ ~(p2 = ring_0 f))
              ==> ring_mul f c p1 = ring_mul f c p1'
              ==> ~(p1 = p1')
              ==> ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f (ring_0 f) p1') b)
              ==> p2' IN ring_carrier f
              ==> p1' IN ring_carrier f
              ==> ring_pow f p2 2 =
                  ring_add f (ring_pow f p1 3)
                  (ring_add f (ring_mul f (ring_0 f) p1) b)
              ==> p2 IN ring_carrier f
              ==> p1 IN ring_carrier f
              ==> ring_pow f c 3 = ring_1 f
              ==> c IN ring_carrier f
              ==> ~(ring_add f
                    (ring_mul f (ring_of_num f 4)
                    (ring_pow f (ring_0 f) 3))
                    (ring_mul f (ring_of_num f 27) (ring_pow f b 2)) =
                    ring_0 f)
              ==> F [113]
              proof
                assume ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 =
                       y3 [114];
                assume ring_sub f (ring_pow f m 2) (ring_add f p1 p1') =
                       x3 [115];
                assume ring_div f (ring_sub f p2' p2)
                       (ring_sub f p1' p1) =
                       m [116];
                assume ~(p2 = p2' /\ ~(p2 = ring_0 f)) [117];
                assume ring_mul f c p1 = ring_mul f c p1' [118];
                assume ~(p1 = p1') [119];
                assume ring_pow f p2' 2 =
                       ring_add f (ring_pow f p1' 3)
                       (ring_add f (ring_mul f (ring_0 f) p1') b) [120];
                assume p2' IN ring_carrier f [121];
                assume p1' IN ring_carrier f [122];
                assume ring_pow f p2 2 =
                       ring_add f (ring_pow f p1 3)
                       (ring_add f (ring_mul f (ring_0 f) p1) b) [123];
                assume p2 IN ring_carrier f [124];
                assume p1 IN ring_carrier f [125];
                assume ring_pow f c 3 = ring_1 f [126];
                assume c IN ring_carrier f [127];
                assume ~(ring_add f
                         (ring_mul f (ring_of_num f 4)
                         (ring_pow f (ring_0 f) 3))
                         (ring_mul f (ring_of_num f 27)
                         (ring_pow f b 2)) =
                         ring_0 f) [128];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),13,12,11,10,9,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114;
              F [129]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])),13,12,11,10,9,8,7,6,39,38,37,36,35,34,108,107,106,112,111,110,113;
              SOME (ring_mul f c x3,y3) = NONE [130]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),13,12,11,10,9,8,7,6,39,38,37,36,35,34,108,107,106,112,111,110,129;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_triplex]),13,12,11,10,9,8,7,6,39,38,37,36,35,34,108,107,106,112,111,110,130;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),13,12,11,10,9,8,7,6,39,38,37,36,35,34,108,107,106,109;
          ~(ring_mul f c p1 = ring_mul f c p1')
          ==> ~(p1 = p1')
          ==> weierstrass_triplex f c
              (let m =
                   ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
               let x3 = ring_sub f (ring_pow f m 2) (ring_add f p1 p1') in
               let y3 = ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 in
               SOME (x3,y3)) =
              (let m =
                   ring_div f (ring_sub f p2' p2)
                   (ring_sub f (ring_mul f c p1') (ring_mul f c p1)) in
               let x3 =
                   ring_sub f (ring_pow f m 2)
                   (ring_add f (ring_mul f c p1) (ring_mul f c p1')) in
               let y3 =
                   ring_sub f
                   (ring_mul f m (ring_sub f (ring_mul f c p1) x3))
                   p2 in
               SOME (x3,y3)) [131]
          proof
            assume ~(ring_mul f c p1 = ring_mul f c p1') [132];
            assume ~(p1 = p1') [133];
            !m' m x3' y3' x3 y3.
                ring_sub f (ring_mul f m' (ring_sub f p1 x3')) p2 = y3'
                ==> ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                    x3'
                ==> ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                    m'
                ==> ring_sub f
                    (ring_mul f m (ring_sub f (ring_mul f c p1) x3))
                    p2 =
                    y3
                ==> ring_sub f (ring_pow f m 2)
                    (ring_add f (ring_mul f c p1) (ring_mul f c p1')) =
                    x3
                ==> ring_div f (ring_sub f p2' p2)
                    (ring_sub f (ring_mul f c p1') (ring_mul f c p1)) =
                    m
                ==> weierstrass_triplex f c (SOME (x3',y3')) =
                    SOME (x3,y3) [134]
            proof
              let m' m x3' y3' x3 y3 be A;
              assume ring_sub f (ring_mul f m' (ring_sub f p1 x3')) p2 =
                     y3' [135];
              assume ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                     x3' [136];
              assume ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                     m' [137];
              assume ring_sub f
                     (ring_mul f m (ring_sub f (ring_mul f c p1) x3))
                     p2 =
                     y3 [138];
              assume ring_sub f (ring_pow f m 2)
                     (ring_add f (ring_mul f c p1) (ring_mul f c p1')) =
                     x3 [139];
              assume ring_div f (ring_sub f p2' p2)
                     (ring_sub f (ring_mul f c p1') (ring_mul f c p1)) =
                     m [140];
              ring_sub f (ring_mul f m' (ring_sub f p1 x3')) p2 = y3'
              ==> ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                  x3'
              ==> ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                  m'
              ==> ring_sub f
                  (ring_mul f m (ring_sub f (ring_mul f c p1) x3))
                  p2 =
                  y3
              ==> ring_sub f (ring_pow f m 2)
                  (ring_add f (ring_mul f c p1) (ring_mul f c p1')) =
                  x3
              ==> ring_div f (ring_sub f p2' p2)
                  (ring_sub f (ring_mul f c p1') (ring_mul f c p1)) =
                  m
              ==> ~(ring_mul f c p1 = ring_mul f c p1')
              ==> ~(p1 = p1')
              ==> ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f (ring_0 f) p1') b)
              ==> p2' IN ring_carrier f
              ==> p1' IN ring_carrier f
              ==> ring_pow f p2 2 =
                  ring_add f (ring_pow f p1 3)
                  (ring_add f (ring_mul f (ring_0 f) p1) b)
              ==> p2 IN ring_carrier f
              ==> p1 IN ring_carrier f
              ==> ring_pow f c 3 = ring_1 f
              ==> c IN ring_carrier f
              ==> ~(ring_add f
                    (ring_mul f (ring_of_num f 4)
                    (ring_pow f (ring_0 f) 3))
                    (ring_mul f (ring_of_num f 27) (ring_pow f b 2)) =
                    ring_0 f)
              ==> ring_mul f c x3' = x3 /\ y3' = y3 [141]
              proof
                assume ring_sub f (ring_mul f m' (ring_sub f p1 x3'))
                       p2 =
                       y3' [142];
                assume ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                       x3' [143];
                assume ring_div f (ring_sub f p2' p2)
                       (ring_sub f p1' p1) =
                       m' [144];
                assume ring_sub f
                       (ring_mul f m (ring_sub f (ring_mul f c p1) x3))
                       p2 =
                       y3 [145];
                assume ring_sub f (ring_pow f m 2)
                       (ring_add f (ring_mul f c p1)
                       (ring_mul f c p1')) =
                       x3 [146];
                assume ring_div f (ring_sub f p2' p2)
                       (ring_sub f (ring_mul f c p1')
                       (ring_mul f c p1)) =
                       m [147];
                assume ~(ring_mul f c p1 = ring_mul f c p1') [148];
                assume ~(p1 = p1') [149];
                assume ring_pow f p2' 2 =
                       ring_add f (ring_pow f p1' 3)
                       (ring_add f (ring_mul f (ring_0 f) p1') b) [150];
                assume p2' IN ring_carrier f [151];
                assume p1' IN ring_carrier f [152];
                assume ring_pow f p2 2 =
                       ring_add f (ring_pow f p1 3)
                       (ring_add f (ring_mul f (ring_0 f) p1) b) [153];
                assume p2 IN ring_carrier f [154];
                assume p1 IN ring_carrier f [155];
                assume ring_pow f c 3 = ring_1 f [156];
                assume c IN ring_carrier f [157];
                assume ~(ring_add f
                         (ring_mul f (ring_of_num f 4)
                         (ring_pow f (ring_0 f) 3))
                         (ring_mul f (ring_of_num f 27)
                         (ring_pow f b 2)) =
                         ring_0 f) [158];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),13,12,11,10,9,158,157,156,155,154,153,152,151,150,149,148,147,146,145,144,143,142;
              ring_mul f c x3' = x3 /\ y3' = y3 [159]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])),13,12,11,10,9,8,7,6,39,38,37,36,35,34,133,132,140,139,138,137,136,135,141;
              SOME (ring_mul f c x3',y3') = SOME (x3,y3) [160]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),13,12,11,10,9,8,7,6,39,38,37,36,35,34,133,132,140,139,138,137,136,135,159;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_triplex]),13,12,11,10,9,8,7,6,39,38,37,36,35,34,133,132,140,139,138,137,136,135,160;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),13,12,11,10,9,8,7,6,39,38,37,36,35,34,133,132,134;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 5 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),13,12,11,10,9,8,7,6,39,38,37,36,35,34,40,70,73,105,131;
        (!p1 p2.
             p1 IN ring_carrier f /\
             p2 IN ring_carrier f /\
             ring_pow f p2 2 =
             ring_add f (ring_pow f p1 3)
             (ring_add f (ring_mul f (ring_0 f) p1) b)
             ==> ring_mul f c p1 IN ring_carrier f /\
                 p2 IN ring_carrier f /\
                 ring_pow f p2 2 =
                 ring_add f (ring_pow f (ring_mul f c p1) 3)
                 (ring_add f (ring_mul f (ring_0 f) (ring_mul f c p1))
                 b)) /\
        (!p1 p2 p1' p2'.
             (p1 IN ring_carrier f /\
              p2 IN ring_carrier f /\
              ring_pow f p2 2 =
              ring_add f (ring_pow f p1 3)
              (ring_add f (ring_mul f (ring_0 f) p1) b)) /\
             p1' IN ring_carrier f /\
             p2' IN ring_carrier f /\
             ring_pow f p2' 2 =
             ring_add f (ring_pow f p1' 3)
             (ring_add f (ring_mul f (ring_0 f) p1') b)
             ==> weierstrass_triplex f c
                 (if p1 = p1'
                  then if p2 = p2' /\ ~(p2 = ring_0 f)
                       then let m =
                                ring_div f
                                (ring_add f
                                 (ring_mul f (ring_of_num f 3)
                                 (ring_pow f p1 2))
                                (ring_0 f))
                                (ring_mul f (ring_of_num f 2) p2) in
                            let x3 =
                                ring_sub f (ring_pow f m 2)
                                (ring_mul f (ring_of_num f 2) p1) in
                            let y3 =
                                ring_sub f
                                (ring_mul f m (ring_sub f p1 x3))
                                p2 in
                            SOME (x3,y3)
                       else NONE
                  else let m =
                           ring_div f (ring_sub f p2' p2)
                           (ring_sub f p1' p1) in
                       let x3 =
                           ring_sub f (ring_pow f m 2)
                           (ring_add f p1 p1') in
                       let y3 =
                           ring_sub f (ring_mul f m (ring_sub f p1 x3))
                           p2 in
                       SOME (x3,y3)) =
                 (if ring_mul f c p1 = ring_mul f c p1'
                  then if p2 = p2' /\ ~(p2 = ring_0 f)
                       then let m =
                                ring_div f
                                (ring_add f
                                 (ring_mul f (ring_of_num f 3)
                                 (ring_pow f (ring_mul f c p1) 2))
                                (ring_0 f))
                                (ring_mul f (ring_of_num f 2) p2) in
                            let x3 =
                                ring_sub f (ring_pow f m 2)
                                (ring_mul f (ring_of_num f 2)
                                (ring_mul f c p1)) in
                            let y3 =
                                ring_sub f
                                (ring_mul f m
                                (ring_sub f (ring_mul f c p1) x3))
                                p2 in
                            SOME (x3,y3)
                       else NONE
                  else let m =
                           ring_div f (ring_sub f p2' p2)
                           (ring_sub f (ring_mul f c p1')
                           (ring_mul f c p1)) in
                       let x3 =
                           ring_sub f (ring_pow f m 2)
                           (ring_add f (ring_mul f c p1)
                           (ring_mul f c p1')) in
                       let y3 =
                           ring_sub f
                           (ring_mul f m
                           (ring_sub f (ring_mul f c p1) x3))
                           p2 in
                       SOME (x3,y3))) [161]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT STRIP_TAC),13,12,11,10,9,8,7,6,14,18,22,33;
        ((weierstrass_curve (f,ring_0 f,b) NONE
          ==> weierstrass_curve (f,ring_0 f,b)
              (weierstrass_triplex f c NONE)) /\
         (!p1 p2.
              weierstrass_curve (f,ring_0 f,b) (SOME (p1,p2))
              ==> weierstrass_curve (f,ring_0 f,b)
                  (weierstrass_triplex f c (SOME (p1,p2))))) /\
        ((weierstrass_curve (f,ring_0 f,b) NONE
          ==> weierstrass_triplex f c
              (weierstrass_add (f,ring_0 f,b) NONE NONE) =
              weierstrass_add (f,ring_0 f,b)
              (weierstrass_triplex f c NONE)
              (weierstrass_triplex f c NONE)) /\
         (!p1 p2.
              weierstrass_curve (f,ring_0 f,b) NONE /\
              weierstrass_curve (f,ring_0 f,b) (SOME (p1,p2))
              ==> weierstrass_triplex f c
                  (weierstrass_add (f,ring_0 f,b) NONE (SOME (p1,p2))) =
                  weierstrass_add (f,ring_0 f,b)
                  (weierstrass_triplex f c NONE)
                  (weierstrass_triplex f c (SOME (p1,p2))))) /\
        (!p1 p2.
             (weierstrass_curve (f,ring_0 f,b) (SOME (p1,p2)) /\
              weierstrass_curve (f,ring_0 f,b) NONE
              ==> weierstrass_triplex f c
                  (weierstrass_add (f,ring_0 f,b) (SOME (p1,p2)) NONE) =
                  weierstrass_add (f,ring_0 f,b)
                  (weierstrass_triplex f c (SOME (p1,p2)))
                  (weierstrass_triplex f c NONE)) /\
             (!p1' p2'.
                  weierstrass_curve (f,ring_0 f,b) (SOME (p1,p2)) /\
                  weierstrass_curve (f,ring_0 f,b) (SOME (p1',p2'))
                  ==> weierstrass_triplex f c
                      (weierstrass_add (f,ring_0 f,b) (SOME (p1,p2))
                      (SOME (p1',p2'))) =
                      weierstrass_add (f,ring_0 f,b)
                      (weierstrass_triplex f c (SOME (p1,p2)))
                      (weierstrass_triplex f c (SOME (p1',p2'))))) [162]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_triplex; weierstrass_add]),13,12,11,10,9,8,7,6,161;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM; IN]),13,12,11,10,9,8,7,6,162;
      field f /\
      ~num_divides (ring_char f) 2 /\
      ~num_divides (ring_char f) 3 /\
      ring_0 f IN ring_carrier f /\
      b IN ring_carrier f /\
      weierstrass_nonsingular (f,ring_0 f,b) /\
      c IN ring_carrier f /\
      ring_pow f c 3 = ring_1 f
      ==> (!x.
               x IN weierstrass_curve (f,ring_0 f,b)
               ==> weierstrass_triplex f c x IN
                   weierstrass_curve (f,ring_0 f,b)) /\
          (!x y.
               x IN weierstrass_curve (f,ring_0 f,b) /\
               y IN weierstrass_curve (f,ring_0 f,b)
               ==> weierstrass_triplex f c
                   (weierstrass_add (f,ring_0 f,b) x y) =
                   weierstrass_add (f,ring_0 f,b)
                   (weierstrass_triplex f c x)
                   (weierstrass_triplex f c y)) [163]
        by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
      field f /\
      ~(ring_char f = 2) /\
      ~(ring_char f = 3) /\
      ring_0 f IN ring_carrier f /\
      b IN ring_carrier f /\
      weierstrass_nonsingular (f,ring_0 f,b) /\
      c IN ring_carrier f /\
      ring_pow f c 3 = ring_1 f
      ==> (!x.
               x IN weierstrass_curve (f,ring_0 f,b)
               ==> weierstrass_triplex f c x IN
                   weierstrass_curve (f,ring_0 f,b)) /\
          (!x y.
               x IN weierstrass_curve (f,ring_0 f,b) /\
               y IN weierstrass_curve (f,ring_0 f,b)
               ==> weierstrass_triplex f c
                   (weierstrass_add (f,ring_0 f,b) x y) =
                   weierstrass_add (f,ring_0 f,b)
                   (weierstrass_triplex f c x)
                   (weierstrass_triplex f c y)) [164]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FIELD_CHAR_NOT23]),163;
      field f /\
      ~(ring_char f = 2) /\
      ~(ring_char f = 3) /\
      ring_0 f IN ring_carrier f /\
      b IN ring_carrier f /\
      weierstrass_nonsingular (f,ring_0 f,b) /\
      c IN ring_carrier f /\
      ring_pow f c 3 = ring_1 f
      ==> IMAGE (weierstrass_triplex f c)
          (group_carrier (weierstrass_group (f,ring_0 f,b))) SUBSET
          group_carrier (weierstrass_group (f,ring_0 f,b)) /\
          (!x y.
               x IN group_carrier (weierstrass_group (f,ring_0 f,b)) /\
               y IN group_carrier (weierstrass_group (f,ring_0 f,b))
               ==> weierstrass_triplex f c
                   (group_mul (weierstrass_group (f,ring_0 f,b)) x y) =
                   group_mul (weierstrass_group (f,ring_0 f,b))
                   (weierstrass_triplex f c x)
                   (weierstrass_triplex f c y)) [165]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [SUBSET; FORALL_IN_IMAGE; WEIERSTRASS_GROUP; GROUP_ID]),4,164;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [group_endomorphism; GROUP_HOMOMORPHISM]),4,165;
    ~(a = ring_0 f)
    ==> field f /\
    ~(ring_char f = 2) /\
    ~(ring_char f = 3) /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    weierstrass_nonsingular (f,a,b) /\
    c IN ring_carrier f /\
    ring_pow f c 3 = ring_1 f /\
    a = ring_0 f
    ==> group_endomorphism (weierstrass_group (f,a,b)) (weierstrass_triplex f c) [166]
    proof
      assume ~(a = ring_0 f) [167];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [group_endomorphism; GROUP_HOMOMORPHISM]),167;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "a:A = ring_0 f")),3,166;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let weierstrass_quady = define
 `weierstrass_quady f (c:A) NONE = NONE /\
  weierstrass_quady f c (SOME(x:A,y:A)) = SOME(ring_neg f x,ring_mul f c y)`;;

let GROUP_ENDOMORPHISM_QUADY = Miz3_inline.prove
 (`!f a b c:A.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_nonsingular (f,a,b) /\
        c IN ring_carrier f /\ b = ring_0 f /\
        ring_pow f c 4 = ring_1 f /\ ~(ring_pow f c 2 = ring_1 f)
        ==> group_endomorphism (weierstrass_group(f,a,b))
                               (weierstrass_quady f c)`,
  ("@binding:EC/weierstrass.ml:323:4:GROUP_ENDOMORPHISM_QUADY:0", {miz|!(f :(A)ring) a b c.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    ~(ring_char (f :(A)ring) = 3) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    weierstrass_nonsingular ((f :(A)ring),a,b) /\
    c IN ring_carrier (f :(A)ring) /\
    b = ring_0 (f :(A)ring) /\
    ring_pow (f :(A)ring) c 4 = ring_1 (f :(A)ring) /\
    ~(ring_pow (f :(A)ring) c 2 = ring_1 (f :(A)ring))
    ==> group_endomorphism (weierstrass_group ((f :(A)ring),a,b))
        (weierstrass_quady (f :(A)ring) c) [1]
proof
  !a b c (f :(A)ring).
      field (f :(A)ring) /\
      ~(ring_char (f :(A)ring) = 2) /\
      ~(ring_char (f :(A)ring) = 3) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      weierstrass_nonsingular ((f :(A)ring),a,b) /\
      c IN ring_carrier (f :(A)ring) /\
      b = ring_0 (f :(A)ring) /\
      ring_pow (f :(A)ring) c 4 = ring_1 (f :(A)ring) /\
      ~(ring_pow (f :(A)ring) c 2 = ring_1 (f :(A)ring))
      ==> group_endomorphism (weierstrass_group ((f :(A)ring),a,b))
          (weierstrass_quady (f :(A)ring) c) [2]
  proof
    let a b c be A;
    let f be (A)ring;
    b = ring_0 f
    ==> field f /\
    ~(ring_char f = 2) /\
    ~(ring_char f = 3) /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    weierstrass_nonsingular (f,a,b) /\
    c IN ring_carrier f /\
    b = ring_0 f /\
    ring_pow f c 4 = ring_1 f /\
    ~(ring_pow f c 2 = ring_1 f)
    ==> group_endomorphism (weierstrass_group (f,a,b)) (weierstrass_quady f c) [3]
    proof
      assume b = ring_0 f [4];
      ~(ring_pow f c 2 = ring_1 f)
      ==> ring_pow f c 4 = ring_1 f
      ==> c IN ring_carrier f
      ==> weierstrass_nonsingular (f,a,ring_0 f)
      ==> ring_0 f IN ring_carrier f
      ==> a IN ring_carrier f
      ==> ~num_divides (ring_char f) 3
      ==> ~num_divides (ring_char f) 2
      ==> field f
      ==> (!x.
               x IN weierstrass_curve (f,a,ring_0 f)
               ==> weierstrass_quady f c x IN
                   weierstrass_curve (f,a,ring_0 f)) /\
          (!x y.
               x IN weierstrass_curve (f,a,ring_0 f) /\
               y IN weierstrass_curve (f,a,ring_0 f)
               ==> weierstrass_quady f c
                   (weierstrass_add (f,a,ring_0 f) x y) =
                   weierstrass_add (f,a,ring_0 f)
                   (weierstrass_quady f c x)
                   (weierstrass_quady f c y)) [5]
      proof
        assume ~(ring_pow f c 2 = ring_1 f) [6];
        assume ring_pow f c 4 = ring_1 f [7];
        assume c IN ring_carrier f [8];
        assume weierstrass_nonsingular (f,a,ring_0 f) [9];
        assume ring_0 f IN ring_carrier f [10];
        assume a IN ring_carrier f [11];
        assume ~num_divides (ring_char f) 3 [12];
        assume ~num_divides (ring_char f) 2 [13];
        assume field f [14];
        !p2 p1.
            ring_pow f p2 2 =
            ring_add f (ring_pow f p1 3)
            (ring_add f (ring_mul f a p1) (ring_0 f))
            ==> p2 IN ring_carrier f
            ==> p1 IN ring_carrier f
            ==> ring_neg f p1 IN ring_carrier f [15]
        proof
          let p2 p1 be A;
          assume ring_pow f p2 2 =
                 ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f a p1) (ring_0 f)) [16];
          assume p2 IN ring_carrier f [17];
          assume p1 IN ring_carrier f [18];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),14,13,12,11,10,9,8,7,6,18,17,16;
        !p1 p2.
            ring_pow f p2 2 =
            ring_add f (ring_pow f p1 3)
            (ring_add f (ring_mul f a p1) (ring_0 f))
            ==> p2 IN ring_carrier f
            ==> p1 IN ring_carrier f
            ==> ring_mul f c p2 IN ring_carrier f [19]
        proof
          let p1 p2 be A;
          assume ring_pow f p2 2 =
                 ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f a p1) (ring_0 f)) [20];
          assume p2 IN ring_carrier f [21];
          assume p1 IN ring_carrier f [22];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),14,13,12,11,10,9,8,7,6,22,21,20;
        !p2 p1.
            ring_pow f p2 2 =
            ring_add f (ring_pow f p1 3)
            (ring_add f (ring_mul f a p1) (ring_0 f))
            ==> p2 IN ring_carrier f
            ==> p1 IN ring_carrier f
            ==> ring_pow f (ring_mul f c p2) 2 =
                ring_add f (ring_pow f (ring_neg f p1) 3)
                (ring_add f (ring_mul f a (ring_neg f p1)) (ring_0 f)) [23]
        proof
          let p2 p1 be A;
          assume ring_pow f p2 2 =
                 ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f a p1) (ring_0 f)) [24];
          assume p2 IN ring_carrier f [25];
          assume p1 IN ring_carrier f [26];
          ring_pow f p2 2 =
          ring_add f (ring_pow f p1 3)
          (ring_add f (ring_mul f a p1) (ring_0 f))
          ==> p2 IN ring_carrier f
          ==> p1 IN ring_carrier f
          ==> ~(ring_pow f c 2 = ring_1 f)
          ==> ring_pow f c 4 = ring_1 f
          ==> c IN ring_carrier f
          ==> ~(ring_add f
                (ring_mul f (ring_of_num f 4) (ring_pow f a 3))
                (ring_mul f (ring_of_num f 27)
                (ring_pow f (ring_0 f) 2)) =
                ring_0 f)
          ==> ring_pow f (ring_mul f c p2) 2 =
              ring_add f (ring_pow f (ring_neg f p1) 3)
              (ring_add f (ring_mul f a (ring_neg f p1)) (ring_0 f)) [27]
          proof
            assume ring_pow f p2 2 =
                   ring_add f (ring_pow f p1 3)
                   (ring_add f (ring_mul f a p1) (ring_0 f)) [28];
            assume p2 IN ring_carrier f [29];
            assume p1 IN ring_carrier f [30];
            assume ~(ring_pow f c 2 = ring_1 f) [31];
            assume ring_pow f c 4 = ring_1 f [32];
            assume c IN ring_carrier f [33];
            assume ~(ring_add f
                     (ring_mul f (ring_of_num f 4) (ring_pow f a 3))
                     (ring_mul f (ring_of_num f 27)
                     (ring_pow f (ring_0 f) 2)) =
                     ring_0 f) [34];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,34,33,32,31,30,29,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])),14,13,12,11,10,9,8,7,6,26,25,24,27;
        !p2' p2 p1' p1.
            ring_pow f p2' 2 =
            ring_add f (ring_pow f p1' 3)
            (ring_add f (ring_mul f a p1') (ring_0 f))
            ==> p2' IN ring_carrier f
            ==> p1' IN ring_carrier f
            ==> ring_pow f p2 2 =
                ring_add f (ring_pow f p1 3)
                (ring_add f (ring_mul f a p1) (ring_0 f))
            ==> p2 IN ring_carrier f
            ==> p1 IN ring_carrier f
            ==> weierstrass_quady f c
                (if p1 = p1'
                 then if p2 = p2' /\ ~(p2 = ring_0 f)
                      then let m =
                               ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f p1 2))
                               a)
                               (ring_mul f (ring_of_num f 2) p2) in
                           let x3 =
                               ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) p1) in
                           let y3 =
                               ring_sub f
                               (ring_mul f m (ring_sub f p1 x3))
                               p2 in
                           SOME (x3,y3)
                      else NONE
                 else let m =
                          ring_div f (ring_sub f p2' p2)
                          (ring_sub f p1' p1) in
                      let x3 =
                          ring_sub f (ring_pow f m 2)
                          (ring_add f p1 p1') in
                      let y3 =
                          ring_sub f (ring_mul f m (ring_sub f p1 x3))
                          p2 in
                      SOME (x3,y3)) =
                (if ring_neg f p1 = ring_neg f p1'
                 then if ring_mul f c p2 = ring_mul f c p2' /\
                         ~(ring_mul f c p2 = ring_0 f)
                      then let m =
                               ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f (ring_neg f p1) 2))
                               a)
                               (ring_mul f (ring_of_num f 2)
                               (ring_mul f c p2)) in
                           let x3 =
                               ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2)
                               (ring_neg f p1)) in
                           let y3 =
                               ring_sub f
                               (ring_mul f m
                               (ring_sub f (ring_neg f p1) x3))
                               (ring_mul f c p2) in
                           SOME (x3,y3)
                      else NONE
                 else let m =
                          ring_div f
                          (ring_sub f (ring_mul f c p2')
                          (ring_mul f c p2))
                          (ring_sub f (ring_neg f p1') (ring_neg f p1)) in
                      let x3 =
                          ring_sub f (ring_pow f m 2)
                          (ring_add f (ring_neg f p1) (ring_neg f p1')) in
                      let y3 =
                          ring_sub f
                          (ring_mul f m
                          (ring_sub f (ring_neg f p1) x3))
                          (ring_mul f c p2) in
                      SOME (x3,y3)) [35]
        proof
          let p2' p2 p1' p1 be A;
          assume ring_pow f p2' 2 =
                 ring_add f (ring_pow f p1' 3)
                 (ring_add f (ring_mul f a p1') (ring_0 f)) [36];
          assume p2' IN ring_carrier f [37];
          assume p1' IN ring_carrier f [38];
          assume ring_pow f p2 2 =
                 ring_add f (ring_pow f p1 3)
                 (ring_add f (ring_mul f a p1) (ring_0 f)) [39];
          assume p2 IN ring_carrier f [40];
          assume p1 IN ring_carrier f [41];
          ~(ring_mul f c p2' = ring_0 f)
          ==> p2 = p2' /\ ~(p2 = ring_0 f)
          ==> p1 = p1'
          ==> weierstrass_quady f c
              (let m =
                   ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                   a)
                   (ring_mul f (ring_of_num f 2) p2') in
               let x3 =
                   ring_sub f (ring_pow f m 2)
                   (ring_mul f (ring_of_num f 2) p1') in
               let y3 =
                   ring_sub f (ring_mul f m (ring_sub f p1' x3)) p2' in
               SOME (x3,y3)) =
              (let m =
                   ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3)
                    (ring_pow f (ring_neg f p1') 2))
                   a)
                   (ring_mul f (ring_of_num f 2) (ring_mul f c p2')) in
               let x3 =
                   ring_sub f (ring_pow f m 2)
                   (ring_mul f (ring_of_num f 2) (ring_neg f p1')) in
               let y3 =
                   ring_sub f
                   (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                   (ring_mul f c p2') in
               SOME (x3,y3)) [42]
          proof
            assume ~(ring_mul f c p2' = ring_0 f) [43];
            assume p2 = p2' /\ ~(p2 = ring_0 f) [44];
            assume p1 = p1' [45];
            !m' m x3' y3' x3 y3.
                ring_sub f (ring_mul f m' (ring_sub f p1' x3')) p2' =
                y3'
                ==> ring_sub f (ring_pow f m' 2)
                    (ring_mul f (ring_of_num f 2) p1') =
                    x3'
                ==> ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                    a)
                    (ring_mul f (ring_of_num f 2) p2') =
                    m'
                ==> ring_sub f
                    (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                    (ring_mul f c p2') =
                    y3
                ==> ring_sub f (ring_pow f m 2)
                    (ring_mul f (ring_of_num f 2) (ring_neg f p1')) =
                    x3
                ==> ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_neg f p1') 2))
                    a)
                    (ring_mul f (ring_of_num f 2) (ring_mul f c p2')) =
                    m
                ==> weierstrass_quady f c (SOME (x3',y3')) =
                    SOME (x3,y3) [46]
            proof
              let m' m x3' y3' x3 y3 be A;
              assume ring_sub f (ring_mul f m' (ring_sub f p1' x3'))
                     p2' =
                     y3' [47];
              assume ring_sub f (ring_pow f m' 2)
                     (ring_mul f (ring_of_num f 2) p1') =
                     x3' [48];
              assume ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                     a)
                     (ring_mul f (ring_of_num f 2) p2') =
                     m' [49];
              assume ring_sub f
                     (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                     (ring_mul f c p2') =
                     y3 [50];
              assume ring_sub f (ring_pow f m 2)
                     (ring_mul f (ring_of_num f 2) (ring_neg f p1')) =
                     x3 [51];
              assume ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f (ring_neg f p1') 2))
                     a)
                     (ring_mul f (ring_of_num f 2) (ring_mul f c p2')) =
                     m [52];
              ring_sub f (ring_mul f m' (ring_sub f p1' x3')) p2' = y3'
              ==> ring_sub f (ring_pow f m' 2)
                  (ring_mul f (ring_of_num f 2) p1') =
                  x3'
              ==> ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                  a)
                  (ring_mul f (ring_of_num f 2) p2') =
                  m'
              ==> ring_sub f
                  (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                  (ring_mul f c p2') =
                  y3
              ==> ring_sub f (ring_pow f m 2)
                  (ring_mul f (ring_of_num f 2) (ring_neg f p1')) =
                  x3
              ==> ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_neg f p1') 2))
                  a)
                  (ring_mul f (ring_of_num f 2) (ring_mul f c p2')) =
                  m
              ==> ~(ring_mul f c p2' = ring_0 f)
              ==> p2 = p2' /\ ~(p2 = ring_0 f)
              ==> p1 = p1'
              ==> ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f a p1') (ring_0 f))
              ==> p2' IN ring_carrier f
              ==> p1' IN ring_carrier f
              ==> ring_pow f p2 2 =
                  ring_add f (ring_pow f p1 3)
                  (ring_add f (ring_mul f a p1) (ring_0 f))
              ==> p2 IN ring_carrier f
              ==> p1 IN ring_carrier f
              ==> ~(ring_pow f c 2 = ring_1 f)
              ==> ring_pow f c 4 = ring_1 f
              ==> c IN ring_carrier f
              ==> ~(ring_add f
                    (ring_mul f (ring_of_num f 4) (ring_pow f a 3))
                    (ring_mul f (ring_of_num f 27)
                    (ring_pow f (ring_0 f) 2)) =
                    ring_0 f)
              ==> ring_neg f x3' = x3 /\ ring_mul f c y3' = y3 [53]
              proof
                assume ring_sub f (ring_mul f m' (ring_sub f p1' x3'))
                       p2' =
                       y3' [54];
                assume ring_sub f (ring_pow f m' 2)
                       (ring_mul f (ring_of_num f 2) p1') =
                       x3' [55];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f p1' 2))
                       a)
                       (ring_mul f (ring_of_num f 2) p2') =
                       m' [56];
                assume ring_sub f
                       (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                       (ring_mul f c p2') =
                       y3 [57];
                assume ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2) (ring_neg f p1')) =
                       x3 [58];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f (ring_neg f p1') 2))
                       a)
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f c p2')) =
                       m [59];
                assume ~(ring_mul f c p2' = ring_0 f) [60];
                assume p2 = p2' /\ ~(p2 = ring_0 f) [61];
                assume p1 = p1' [62];
                assume ring_pow f p2' 2 =
                       ring_add f (ring_pow f p1' 3)
                       (ring_add f (ring_mul f a p1') (ring_0 f)) [63];
                assume p2' IN ring_carrier f [64];
                assume p1' IN ring_carrier f [65];
                assume ring_pow f p2 2 =
                       ring_add f (ring_pow f p1 3)
                       (ring_add f (ring_mul f a p1) (ring_0 f)) [66];
                assume p2 IN ring_carrier f [67];
                assume p1 IN ring_carrier f [68];
                assume ~(ring_pow f c 2 = ring_1 f) [69];
                assume ring_pow f c 4 = ring_1 f [70];
                assume c IN ring_carrier f [71];
                assume ~(ring_add f
                         (ring_mul f (ring_of_num f 4)
                         (ring_pow f a 3))
                         (ring_mul f (ring_of_num f 27)
                         (ring_pow f (ring_0 f) 2)) =
                         ring_0 f) [72];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,57,56,55,54;
              ring_neg f x3' = x3 /\ ring_mul f c y3' = y3 [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,45,44,43,52,51,50,49,48,47,53;
              SOME (ring_neg f x3',ring_mul f c y3') = SOME (x3,y3) [74]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,45,44,43,52,51,50,49,48,47,73;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_quady]),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,45,44,43,52,51,50,49,48,47,74;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,45,44,43,46;
          ring_mul f c p2' = ring_0 f
          ==> p2 = p2' /\ ~(p2 = ring_0 f)
          ==> p1 = p1'
          ==> weierstrass_quady f c
              (let m =
                   ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                   a)
                   (ring_mul f (ring_of_num f 2) p2') in
               let x3 =
                   ring_sub f (ring_pow f m 2)
                   (ring_mul f (ring_of_num f 2) p1') in
               let y3 =
                   ring_sub f (ring_mul f m (ring_sub f p1' x3)) p2' in
               SOME (x3,y3)) =
              NONE [75]
          proof
            assume ring_mul f c p2' = ring_0 f [76];
            assume p2 = p2' /\ ~(p2 = ring_0 f) [77];
            assume p1 = p1' [78];
            !m x3 y3.
                ring_sub f (ring_mul f m (ring_sub f p1' x3)) p2' = y3
                ==> ring_sub f (ring_pow f m 2)
                    (ring_mul f (ring_of_num f 2) p1') =
                    x3
                ==> ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                    a)
                    (ring_mul f (ring_of_num f 2) p2') =
                    m
                ==> weierstrass_quady f c (SOME (x3,y3)) = NONE [79]
            proof
              let m x3 y3 be A;
              assume ring_sub f (ring_mul f m (ring_sub f p1' x3)) p2' =
                     y3 [80];
              assume ring_sub f (ring_pow f m 2)
                     (ring_mul f (ring_of_num f 2) p1') =
                     x3 [81];
              assume ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                     a)
                     (ring_mul f (ring_of_num f 2) p2') =
                     m [82];
              ring_sub f (ring_mul f m (ring_sub f p1' x3)) p2' = y3
              ==> ring_sub f (ring_pow f m 2)
                  (ring_mul f (ring_of_num f 2) p1') =
                  x3
              ==> ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f p1' 2))
                  a)
                  (ring_mul f (ring_of_num f 2) p2') =
                  m
              ==> ring_mul f c p2' = ring_0 f
              ==> p2 = p2' /\ ~(p2 = ring_0 f)
              ==> p1 = p1'
              ==> ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f a p1') (ring_0 f))
              ==> p2' IN ring_carrier f
              ==> p1' IN ring_carrier f
              ==> ring_pow f p2 2 =
                  ring_add f (ring_pow f p1 3)
                  (ring_add f (ring_mul f a p1) (ring_0 f))
              ==> p2 IN ring_carrier f
              ==> p1 IN ring_carrier f
              ==> ~(ring_pow f c 2 = ring_1 f)
              ==> ring_pow f c 4 = ring_1 f
              ==> c IN ring_carrier f
              ==> ~(ring_add f
                    (ring_mul f (ring_of_num f 4) (ring_pow f a 3))
                    (ring_mul f (ring_of_num f 27)
                    (ring_pow f (ring_0 f) 2)) =
                    ring_0 f)
              ==> F [83]
              proof
                assume ring_sub f (ring_mul f m (ring_sub f p1' x3))
                       p2' =
                       y3 [84];
                assume ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2) p1') =
                       x3 [85];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f p1' 2))
                       a)
                       (ring_mul f (ring_of_num f 2) p2') =
                       m [86];
                assume ring_mul f c p2' = ring_0 f [87];
                assume p2 = p2' /\ ~(p2 = ring_0 f) [88];
                assume p1 = p1' [89];
                assume ring_pow f p2' 2 =
                       ring_add f (ring_pow f p1' 3)
                       (ring_add f (ring_mul f a p1') (ring_0 f)) [90];
                assume p2' IN ring_carrier f [91];
                assume p1' IN ring_carrier f [92];
                assume ring_pow f p2 2 =
                       ring_add f (ring_pow f p1 3)
                       (ring_add f (ring_mul f a p1) (ring_0 f)) [93];
                assume p2 IN ring_carrier f [94];
                assume p1 IN ring_carrier f [95];
                assume ~(ring_pow f c 2 = ring_1 f) [96];
                assume ring_pow f c 4 = ring_1 f [97];
                assume c IN ring_carrier f [98];
                assume ~(ring_add f
                         (ring_mul f (ring_of_num f 4)
                         (ring_pow f a 3))
                         (ring_mul f (ring_of_num f 27)
                         (ring_pow f (ring_0 f) 2)) =
                         ring_0 f) [99];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84;
              F [100]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,78,77,76,82,81,80,83;
              SOME (ring_neg f x3,ring_mul f c y3) = NONE [101]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,78,77,76,82,81,80,100;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_quady]),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,78,77,76,82,81,80,101;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,78,77,76,79;
          ring_mul f c p2 = ring_mul f c p2' /\
          ~(ring_mul f c p2 = ring_0 f)
          ==> ~(p2 = p2' /\ ~(p2 = ring_0 f))
          ==> p1 = p1'
          ==> weierstrass_quady f c NONE =
              (let m =
                   ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3)
                    (ring_pow f (ring_neg f p1') 2))
                   a)
                   (ring_mul f (ring_of_num f 2) (ring_mul f c p2')) in
               let x3 =
                   ring_sub f (ring_pow f m 2)
                   (ring_mul f (ring_of_num f 2) (ring_neg f p1')) in
               let y3 =
                   ring_sub f
                   (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                   (ring_mul f c p2') in
               SOME (x3,y3)) [102]
          proof
            assume ring_mul f c p2 = ring_mul f c p2' /\
                   ~(ring_mul f c p2 = ring_0 f) [103];
            assume ~(p2 = p2' /\ ~(p2 = ring_0 f)) [104];
            assume p1 = p1' [105];
            !m x3 y3.
                ring_sub f
                (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                (ring_mul f c p2') =
                y3
                ==> ring_sub f (ring_pow f m 2)
                    (ring_mul f (ring_of_num f 2) (ring_neg f p1')) =
                    x3
                ==> ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_neg f p1') 2))
                    a)
                    (ring_mul f (ring_of_num f 2) (ring_mul f c p2')) =
                    m
                ==> weierstrass_quady f c NONE = SOME (x3,y3) [106]
            proof
              let m x3 y3 be A;
              assume ring_sub f
                     (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                     (ring_mul f c p2') =
                     y3 [107];
              assume ring_sub f (ring_pow f m 2)
                     (ring_mul f (ring_of_num f 2) (ring_neg f p1')) =
                     x3 [108];
              assume ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f (ring_neg f p1') 2))
                     a)
                     (ring_mul f (ring_of_num f 2) (ring_mul f c p2')) =
                     m [109];
              ring_sub f
              (ring_mul f m (ring_sub f (ring_neg f p1') x3))
              (ring_mul f c p2') =
              y3
              ==> ring_sub f (ring_pow f m 2)
                  (ring_mul f (ring_of_num f 2) (ring_neg f p1')) =
                  x3
              ==> ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_neg f p1') 2))
                  a)
                  (ring_mul f (ring_of_num f 2) (ring_mul f c p2')) =
                  m
              ==> ring_mul f c p2 = ring_mul f c p2' /\
                  ~(ring_mul f c p2 = ring_0 f)
              ==> ~(p2 = p2' /\ ~(p2 = ring_0 f))
              ==> p1 = p1'
              ==> ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f a p1') (ring_0 f))
              ==> p2' IN ring_carrier f
              ==> p1' IN ring_carrier f
              ==> ring_pow f p2 2 =
                  ring_add f (ring_pow f p1 3)
                  (ring_add f (ring_mul f a p1) (ring_0 f))
              ==> p2 IN ring_carrier f
              ==> p1 IN ring_carrier f
              ==> ~(ring_pow f c 2 = ring_1 f)
              ==> ring_pow f c 4 = ring_1 f
              ==> c IN ring_carrier f
              ==> ~(ring_add f
                    (ring_mul f (ring_of_num f 4) (ring_pow f a 3))
                    (ring_mul f (ring_of_num f 27)
                    (ring_pow f (ring_0 f) 2)) =
                    ring_0 f)
              ==> F [110]
              proof
                assume ring_sub f
                       (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                       (ring_mul f c p2') =
                       y3 [111];
                assume ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2) (ring_neg f p1')) =
                       x3 [112];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f (ring_neg f p1') 2))
                       a)
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f c p2')) =
                       m [113];
                assume ring_mul f c p2 = ring_mul f c p2' /\
                       ~(ring_mul f c p2 = ring_0 f) [114];
                assume ~(p2 = p2' /\ ~(p2 = ring_0 f)) [115];
                assume p1 = p1' [116];
                assume ring_pow f p2' 2 =
                       ring_add f (ring_pow f p1' 3)
                       (ring_add f (ring_mul f a p1') (ring_0 f)) [117];
                assume p2' IN ring_carrier f [118];
                assume p1' IN ring_carrier f [119];
                assume ring_pow f p2 2 =
                       ring_add f (ring_pow f p1 3)
                       (ring_add f (ring_mul f a p1) (ring_0 f)) [120];
                assume p2 IN ring_carrier f [121];
                assume p1 IN ring_carrier f [122];
                assume ~(ring_pow f c 2 = ring_1 f) [123];
                assume ring_pow f c 4 = ring_1 f [124];
                assume c IN ring_carrier f [125];
                assume ~(ring_add f
                         (ring_mul f (ring_of_num f 4)
                         (ring_pow f a 3))
                         (ring_mul f (ring_of_num f 27)
                         (ring_pow f (ring_0 f) 2)) =
                         ring_0 f) [126];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,126,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111;
              F [127]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,105,104,103,109,108,107,110;
              NONE = SOME (x3,y3) [128]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,105,104,103,109,108,107,127;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_quady]),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,105,104,103,109,108,107,128;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,105,104,103,106;
          ~(ring_mul f c p2 = ring_mul f c p2' /\
            ~(ring_mul f c p2 = ring_0 f))
          ==> ~(p2 = p2' /\ ~(p2 = ring_0 f))
          ==> p1 = p1'
          ==> weierstrass_quady f c NONE = NONE [129]
          proof
            assume ~(ring_mul f c p2 = ring_mul f c p2' /\
                     ~(ring_mul f c p2 = ring_0 f)) [130];
            assume ~(p2 = p2' /\ ~(p2 = ring_0 f)) [131];
            assume p1 = p1' [132];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [weierstrass_quady]),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,132,131,130;
          ring_mul f c p2 = ring_mul f c p2' /\
          ~(ring_mul f c p2 = ring_0 f)
          ==> ring_neg f p1 = ring_neg f p1'
          ==> ~(p1 = p1')
          ==> weierstrass_quady f c
              (let m =
                   ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
               let x3 = ring_sub f (ring_pow f m 2) (ring_add f p1 p1') in
               let y3 = ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 in
               SOME (x3,y3)) =
              (let m =
                   ring_div f
                   (ring_add f
                    (ring_mul f (ring_of_num f 3)
                    (ring_pow f (ring_neg f p1') 2))
                   a)
                   (ring_mul f (ring_of_num f 2) (ring_mul f c p2')) in
               let x3 =
                   ring_sub f (ring_pow f m 2)
                   (ring_mul f (ring_of_num f 2) (ring_neg f p1')) in
               let y3 =
                   ring_sub f
                   (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                   (ring_mul f c p2') in
               SOME (x3,y3)) [133]
          proof
            assume ring_mul f c p2 = ring_mul f c p2' /\
                   ~(ring_mul f c p2 = ring_0 f) [134];
            assume ring_neg f p1 = ring_neg f p1' [135];
            assume ~(p1 = p1') [136];
            !m' m x3' y3' x3 y3.
                ring_sub f (ring_mul f m' (ring_sub f p1 x3')) p2 = y3'
                ==> ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                    x3'
                ==> ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                    m'
                ==> ring_sub f
                    (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                    (ring_mul f c p2') =
                    y3
                ==> ring_sub f (ring_pow f m 2)
                    (ring_mul f (ring_of_num f 2) (ring_neg f p1')) =
                    x3
                ==> ring_div f
                    (ring_add f
                     (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_neg f p1') 2))
                    a)
                    (ring_mul f (ring_of_num f 2) (ring_mul f c p2')) =
                    m
                ==> weierstrass_quady f c (SOME (x3',y3')) =
                    SOME (x3,y3) [137]
            proof
              let m' m x3' y3' x3 y3 be A;
              assume ring_sub f (ring_mul f m' (ring_sub f p1 x3')) p2 =
                     y3' [138];
              assume ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                     x3' [139];
              assume ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                     m' [140];
              assume ring_sub f
                     (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                     (ring_mul f c p2') =
                     y3 [141];
              assume ring_sub f (ring_pow f m 2)
                     (ring_mul f (ring_of_num f 2) (ring_neg f p1')) =
                     x3 [142];
              assume ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3)
                      (ring_pow f (ring_neg f p1') 2))
                     a)
                     (ring_mul f (ring_of_num f 2) (ring_mul f c p2')) =
                     m [143];
              ring_sub f (ring_mul f m' (ring_sub f p1 x3')) p2 = y3'
              ==> ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                  x3'
              ==> ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                  m'
              ==> ring_sub f
                  (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                  (ring_mul f c p2') =
                  y3
              ==> ring_sub f (ring_pow f m 2)
                  (ring_mul f (ring_of_num f 2) (ring_neg f p1')) =
                  x3
              ==> ring_div f
                  (ring_add f
                   (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_neg f p1') 2))
                  a)
                  (ring_mul f (ring_of_num f 2) (ring_mul f c p2')) =
                  m
              ==> ring_mul f c p2 = ring_mul f c p2' /\
                  ~(ring_mul f c p2 = ring_0 f)
              ==> ring_neg f p1 = ring_neg f p1'
              ==> ~(p1 = p1')
              ==> ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f a p1') (ring_0 f))
              ==> p2' IN ring_carrier f
              ==> p1' IN ring_carrier f
              ==> ring_pow f p2 2 =
                  ring_add f (ring_pow f p1 3)
                  (ring_add f (ring_mul f a p1) (ring_0 f))
              ==> p2 IN ring_carrier f
              ==> p1 IN ring_carrier f
              ==> ~(ring_pow f c 2 = ring_1 f)
              ==> ring_pow f c 4 = ring_1 f
              ==> c IN ring_carrier f
              ==> ~(ring_add f
                    (ring_mul f (ring_of_num f 4) (ring_pow f a 3))
                    (ring_mul f (ring_of_num f 27)
                    (ring_pow f (ring_0 f) 2)) =
                    ring_0 f)
              ==> ring_neg f x3' = x3 /\ ring_mul f c y3' = y3 [144]
              proof
                assume ring_sub f (ring_mul f m' (ring_sub f p1 x3'))
                       p2 =
                       y3' [145];
                assume ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                       x3' [146];
                assume ring_div f (ring_sub f p2' p2)
                       (ring_sub f p1' p1) =
                       m' [147];
                assume ring_sub f
                       (ring_mul f m (ring_sub f (ring_neg f p1') x3))
                       (ring_mul f c p2') =
                       y3 [148];
                assume ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2) (ring_neg f p1')) =
                       x3 [149];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f (ring_neg f p1') 2))
                       a)
                       (ring_mul f (ring_of_num f 2)
                       (ring_mul f c p2')) =
                       m [150];
                assume ring_mul f c p2 = ring_mul f c p2' /\
                       ~(ring_mul f c p2 = ring_0 f) [151];
                assume ring_neg f p1 = ring_neg f p1' [152];
                assume ~(p1 = p1') [153];
                assume ring_pow f p2' 2 =
                       ring_add f (ring_pow f p1' 3)
                       (ring_add f (ring_mul f a p1') (ring_0 f)) [154];
                assume p2' IN ring_carrier f [155];
                assume p1' IN ring_carrier f [156];
                assume ring_pow f p2 2 =
                       ring_add f (ring_pow f p1 3)
                       (ring_add f (ring_mul f a p1) (ring_0 f)) [157];
                assume p2 IN ring_carrier f [158];
                assume p1 IN ring_carrier f [159];
                assume ~(ring_pow f c 2 = ring_1 f) [160];
                assume ring_pow f c 4 = ring_1 f [161];
                assume c IN ring_carrier f [162];
                assume ~(ring_add f
                         (ring_mul f (ring_of_num f 4)
                         (ring_pow f a 3))
                         (ring_mul f (ring_of_num f 27)
                         (ring_pow f (ring_0 f) 2)) =
                         ring_0 f) [163];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,163,162,161,160,159,158,157,156,155,154,153,152,151,150,149,148,147,146,145;
              ring_neg f x3' = x3 /\ ring_mul f c y3' = y3 [164]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,136,135,134,143,142,141,140,139,138,144;
              SOME (ring_neg f x3',ring_mul f c y3') = SOME (x3,y3) [165]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,136,135,134,143,142,141,140,139,138,164;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_quady]),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,136,135,134,143,142,141,140,139,138,165;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,136,135,134,137;
          ~(ring_mul f c p2 = ring_mul f c p2' /\
            ~(ring_mul f c p2 = ring_0 f))
          ==> ring_neg f p1 = ring_neg f p1'
          ==> ~(p1 = p1')
          ==> weierstrass_quady f c
              (let m =
                   ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
               let x3 = ring_sub f (ring_pow f m 2) (ring_add f p1 p1') in
               let y3 = ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 in
               SOME (x3,y3)) =
              NONE [166]
          proof
            assume ~(ring_mul f c p2 = ring_mul f c p2' /\
                     ~(ring_mul f c p2 = ring_0 f)) [167];
            assume ring_neg f p1 = ring_neg f p1' [168];
            assume ~(p1 = p1') [169];
            !m x3 y3.
                ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 = y3
                ==> ring_sub f (ring_pow f m 2) (ring_add f p1 p1') =
                    x3
                ==> ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                    m
                ==> weierstrass_quady f c (SOME (x3,y3)) = NONE [170]
            proof
              let m x3 y3 be A;
              assume ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 =
                     y3 [171];
              assume ring_sub f (ring_pow f m 2) (ring_add f p1 p1') =
                     x3 [172];
              assume ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                     m [173];
              ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 = y3
              ==> ring_sub f (ring_pow f m 2) (ring_add f p1 p1') = x3
              ==> ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                  m
              ==> ~(ring_mul f c p2 = ring_mul f c p2' /\
                    ~(ring_mul f c p2 = ring_0 f))
              ==> ring_neg f p1 = ring_neg f p1'
              ==> ~(p1 = p1')
              ==> ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f a p1') (ring_0 f))
              ==> p2' IN ring_carrier f
              ==> p1' IN ring_carrier f
              ==> ring_pow f p2 2 =
                  ring_add f (ring_pow f p1 3)
                  (ring_add f (ring_mul f a p1) (ring_0 f))
              ==> p2 IN ring_carrier f
              ==> p1 IN ring_carrier f
              ==> ~(ring_pow f c 2 = ring_1 f)
              ==> ring_pow f c 4 = ring_1 f
              ==> c IN ring_carrier f
              ==> ~(ring_add f
                    (ring_mul f (ring_of_num f 4) (ring_pow f a 3))
                    (ring_mul f (ring_of_num f 27)
                    (ring_pow f (ring_0 f) 2)) =
                    ring_0 f)
              ==> F [174]
              proof
                assume ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 =
                       y3 [175];
                assume ring_sub f (ring_pow f m 2) (ring_add f p1 p1') =
                       x3 [176];
                assume ring_div f (ring_sub f p2' p2)
                       (ring_sub f p1' p1) =
                       m [177];
                assume ~(ring_mul f c p2 = ring_mul f c p2' /\
                         ~(ring_mul f c p2 = ring_0 f)) [178];
                assume ring_neg f p1 = ring_neg f p1' [179];
                assume ~(p1 = p1') [180];
                assume ring_pow f p2' 2 =
                       ring_add f (ring_pow f p1' 3)
                       (ring_add f (ring_mul f a p1') (ring_0 f)) [181];
                assume p2' IN ring_carrier f [182];
                assume p1' IN ring_carrier f [183];
                assume ring_pow f p2 2 =
                       ring_add f (ring_pow f p1 3)
                       (ring_add f (ring_mul f a p1) (ring_0 f)) [184];
                assume p2 IN ring_carrier f [185];
                assume p1 IN ring_carrier f [186];
                assume ~(ring_pow f c 2 = ring_1 f) [187];
                assume ring_pow f c 4 = ring_1 f [188];
                assume c IN ring_carrier f [189];
                assume ~(ring_add f
                         (ring_mul f (ring_of_num f 4)
                         (ring_pow f a 3))
                         (ring_mul f (ring_of_num f 27)
                         (ring_pow f (ring_0 f) 2)) =
                         ring_0 f) [190];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),14,13,12,11,10,190,189,188,187,186,185,184,183,182,181,180,179,178,177,176,175;
              F [191]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,169,168,167,173,172,171,174;
              SOME (ring_neg f x3,ring_mul f c y3) = NONE [192]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,169,168,167,173,172,171,191;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_quady]),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,169,168,167,173,172,171,192;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,169,168,167,170;
          ~(ring_neg f p1 = ring_neg f p1')
          ==> ~(p1 = p1')
          ==> weierstrass_quady f c
              (let m =
                   ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) in
               let x3 = ring_sub f (ring_pow f m 2) (ring_add f p1 p1') in
               let y3 = ring_sub f (ring_mul f m (ring_sub f p1 x3)) p2 in
               SOME (x3,y3)) =
              (let m =
                   ring_div f
                   (ring_sub f (ring_mul f c p2') (ring_mul f c p2))
                   (ring_sub f (ring_neg f p1') (ring_neg f p1)) in
               let x3 =
                   ring_sub f (ring_pow f m 2)
                   (ring_add f (ring_neg f p1) (ring_neg f p1')) in
               let y3 =
                   ring_sub f
                   (ring_mul f m (ring_sub f (ring_neg f p1) x3))
                   (ring_mul f c p2) in
               SOME (x3,y3)) [193]
          proof
            assume ~(ring_neg f p1 = ring_neg f p1') [194];
            assume ~(p1 = p1') [195];
            !m' m x3' y3' x3 y3.
                ring_sub f (ring_mul f m' (ring_sub f p1 x3')) p2 = y3'
                ==> ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                    x3'
                ==> ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                    m'
                ==> ring_sub f
                    (ring_mul f m (ring_sub f (ring_neg f p1) x3))
                    (ring_mul f c p2) =
                    y3
                ==> ring_sub f (ring_pow f m 2)
                    (ring_add f (ring_neg f p1) (ring_neg f p1')) =
                    x3
                ==> ring_div f
                    (ring_sub f (ring_mul f c p2') (ring_mul f c p2))
                    (ring_sub f (ring_neg f p1') (ring_neg f p1)) =
                    m
                ==> weierstrass_quady f c (SOME (x3',y3')) =
                    SOME (x3,y3) [196]
            proof
              let m' m x3' y3' x3 y3 be A;
              assume ring_sub f (ring_mul f m' (ring_sub f p1 x3')) p2 =
                     y3' [197];
              assume ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                     x3' [198];
              assume ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                     m' [199];
              assume ring_sub f
                     (ring_mul f m (ring_sub f (ring_neg f p1) x3))
                     (ring_mul f c p2) =
                     y3 [200];
              assume ring_sub f (ring_pow f m 2)
                     (ring_add f (ring_neg f p1) (ring_neg f p1')) =
                     x3 [201];
              assume ring_div f
                     (ring_sub f (ring_mul f c p2') (ring_mul f c p2))
                     (ring_sub f (ring_neg f p1') (ring_neg f p1)) =
                     m [202];
              ring_sub f (ring_mul f m' (ring_sub f p1 x3')) p2 = y3'
              ==> ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                  x3'
              ==> ring_div f (ring_sub f p2' p2) (ring_sub f p1' p1) =
                  m'
              ==> ring_sub f
                  (ring_mul f m (ring_sub f (ring_neg f p1) x3))
                  (ring_mul f c p2) =
                  y3
              ==> ring_sub f (ring_pow f m 2)
                  (ring_add f (ring_neg f p1) (ring_neg f p1')) =
                  x3
              ==> ring_div f
                  (ring_sub f (ring_mul f c p2') (ring_mul f c p2))
                  (ring_sub f (ring_neg f p1') (ring_neg f p1)) =
                  m
              ==> ~(ring_neg f p1 = ring_neg f p1')
              ==> ~(p1 = p1')
              ==> ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f a p1') (ring_0 f))
              ==> p2' IN ring_carrier f
              ==> p1' IN ring_carrier f
              ==> ring_pow f p2 2 =
                  ring_add f (ring_pow f p1 3)
                  (ring_add f (ring_mul f a p1) (ring_0 f))
              ==> p2 IN ring_carrier f
              ==> p1 IN ring_carrier f
              ==> ~(ring_pow f c 2 = ring_1 f)
              ==> ring_pow f c 4 = ring_1 f
              ==> c IN ring_carrier f
              ==> ~(ring_add f
                    (ring_mul f (ring_of_num f 4) (ring_pow f a 3))
                    (ring_mul f (ring_of_num f 27)
                    (ring_pow f (ring_0 f) 2)) =
                    ring_0 f)
              ==> ring_neg f x3' = x3 /\ ring_mul f c y3' = y3 [203]
              proof
                assume ring_sub f (ring_mul f m' (ring_sub f p1 x3'))
                       p2 =
                       y3' [204];
                assume ring_sub f (ring_pow f m' 2) (ring_add f p1 p1') =
                       x3' [205];
                assume ring_div f (ring_sub f p2' p2)
                       (ring_sub f p1' p1) =
                       m' [206];
                assume ring_sub f
                       (ring_mul f m (ring_sub f (ring_neg f p1) x3))
                       (ring_mul f c p2) =
                       y3 [207];
                assume ring_sub f (ring_pow f m 2)
                       (ring_add f (ring_neg f p1) (ring_neg f p1')) =
                       x3 [208];
                assume ring_div f
                       (ring_sub f (ring_mul f c p2')
                       (ring_mul f c p2))
                       (ring_sub f (ring_neg f p1') (ring_neg f p1)) =
                       m [209];
                assume ~(ring_neg f p1 = ring_neg f p1') [210];
                assume ~(p1 = p1') [211];
                assume ring_pow f p2' 2 =
                       ring_add f (ring_pow f p1' 3)
                       (ring_add f (ring_mul f a p1') (ring_0 f)) [212];
                assume p2' IN ring_carrier f [213];
                assume p1' IN ring_carrier f [214];
                assume ring_pow f p2 2 =
                       ring_add f (ring_pow f p1 3)
                       (ring_add f (ring_mul f a p1) (ring_0 f)) [215];
                assume p2 IN ring_carrier f [216];
                assume p1 IN ring_carrier f [217];
                assume ~(ring_pow f c 2 = ring_1 f) [218];
                assume ring_pow f c 4 = ring_1 f [219];
                assume c IN ring_carrier f [220];
                assume ~(ring_add f
                         (ring_mul f (ring_of_num f 4)
                         (ring_pow f a 3))
                         (ring_mul f (ring_of_num f 27)
                         (ring_pow f (ring_0 f) 2)) =
                         ring_0 f) [221];
                !z'''''' z''''' z'''' z''' z'' z' z.
                    z'''''' IN ring_carrier f
                    ==> z''''' IN ring_carrier f
                    ==> z'''' IN ring_carrier f
                    ==> z''' IN ring_carrier f
                    ==> z'' IN ring_carrier f
                    ==> z' IN ring_carrier f
                    ==> z IN ring_carrier f
                    ==> m IN ring_carrier f
                    ==> x3 IN ring_carrier f
                    ==> y3 IN ring_carrier f
                    ==> m' IN ring_carrier f
                    ==> x3' IN ring_carrier f
                    ==> y3' IN ring_carrier f
                    ==> ~num_divides (ring_char f) 6 [222]
                proof
                  let z'''''' z''''' z'''' z''' z'' z' z be A;
                  assume z'''''' IN ring_carrier f [223];
                  assume z''''' IN ring_carrier f [224];
                  assume z'''' IN ring_carrier f [225];
                  assume z''' IN ring_carrier f [226];
                  assume z'' IN ring_carrier f [227];
                  assume z' IN ring_carrier f [228];
                  assume z IN ring_carrier f [229];
                  assume m IN ring_carrier f [230];
                  assume x3 IN ring_carrier f [231];
                  assume y3 IN ring_carrier f [232];
                  assume m' IN ring_carrier f [233];
                  assume x3' IN ring_carrier f [234];
                  assume y3' IN ring_carrier f [235];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),14,13,12,11,10,220,217,216,214,213,235,234,233,232,231,230,229,228,227,226,225,224,223;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIELD_TAC),14,13,12,11,10,221,220,219,218,217,216,215,214,213,212,211,210,209,208,207,206,205,204,222;
              ring_neg f x3' = x3 /\ ring_mul f c y3' = y3 [236]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,195,194,202,201,200,199,198,197,203;
              SOME (ring_neg f x3',ring_mul f c y3') = SOME (x3,y3) [237]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,195,194,202,201,200,199,198,197,236;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_quady]),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,195,194,202,201,200,199,198,197,237;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,195,194,196;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 7 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),14,13,12,11,10,9,8,7,6,41,40,39,38,37,36,42,75,102,129,133,166,193;
        (!p1 p2.
             p1 IN ring_carrier f /\
             p2 IN ring_carrier f /\
             ring_pow f p2 2 =
             ring_add f (ring_pow f p1 3)
             (ring_add f (ring_mul f a p1) (ring_0 f))
             ==> ring_neg f p1 IN ring_carrier f /\
                 ring_mul f c p2 IN ring_carrier f /\
                 ring_pow f (ring_mul f c p2) 2 =
                 ring_add f (ring_pow f (ring_neg f p1) 3)
                 (ring_add f (ring_mul f a (ring_neg f p1)) (ring_0 f))) /\
        (!p1 p2 p1' p2'.
             (p1 IN ring_carrier f /\
              p2 IN ring_carrier f /\
              ring_pow f p2 2 =
              ring_add f (ring_pow f p1 3)
              (ring_add f (ring_mul f a p1) (ring_0 f))) /\
             p1' IN ring_carrier f /\
             p2' IN ring_carrier f /\
             ring_pow f p2' 2 =
             ring_add f (ring_pow f p1' 3)
             (ring_add f (ring_mul f a p1') (ring_0 f))
             ==> weierstrass_quady f c
                 (if p1 = p1'
                  then if p2 = p2' /\ ~(p2 = ring_0 f)
                       then let m =
                                ring_div f
                                (ring_add f
                                 (ring_mul f (ring_of_num f 3)
                                 (ring_pow f p1 2))
                                a)
                                (ring_mul f (ring_of_num f 2) p2) in
                            let x3 =
                                ring_sub f (ring_pow f m 2)
                                (ring_mul f (ring_of_num f 2) p1) in
                            let y3 =
                                ring_sub f
                                (ring_mul f m (ring_sub f p1 x3))
                                p2 in
                            SOME (x3,y3)
                       else NONE
                  else let m =
                           ring_div f (ring_sub f p2' p2)
                           (ring_sub f p1' p1) in
                       let x3 =
                           ring_sub f (ring_pow f m 2)
                           (ring_add f p1 p1') in
                       let y3 =
                           ring_sub f (ring_mul f m (ring_sub f p1 x3))
                           p2 in
                       SOME (x3,y3)) =
                 (if ring_neg f p1 = ring_neg f p1'
                  then if ring_mul f c p2 = ring_mul f c p2' /\
                          ~(ring_mul f c p2 = ring_0 f)
                       then let m =
                                ring_div f
                                (ring_add f
                                 (ring_mul f (ring_of_num f 3)
                                 (ring_pow f (ring_neg f p1) 2))
                                a)
                                (ring_mul f (ring_of_num f 2)
                                (ring_mul f c p2)) in
                            let x3 =
                                ring_sub f (ring_pow f m 2)
                                (ring_mul f (ring_of_num f 2)
                                (ring_neg f p1)) in
                            let y3 =
                                ring_sub f
                                (ring_mul f m
                                (ring_sub f (ring_neg f p1) x3))
                                (ring_mul f c p2) in
                            SOME (x3,y3)
                       else NONE
                  else let m =
                           ring_div f
                           (ring_sub f (ring_mul f c p2')
                           (ring_mul f c p2))
                           (ring_sub f (ring_neg f p1')
                           (ring_neg f p1)) in
                       let x3 =
                           ring_sub f (ring_pow f m 2)
                           (ring_add f (ring_neg f p1)
                           (ring_neg f p1')) in
                       let y3 =
                           ring_sub f
                           (ring_mul f m
                           (ring_sub f (ring_neg f p1) x3))
                           (ring_mul f c p2) in
                       SOME (x3,y3))) [238]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT STRIP_TAC),14,13,12,11,10,9,8,7,6,15,19,23,35;
        ((weierstrass_curve (f,a,ring_0 f) NONE
          ==> weierstrass_curve (f,a,ring_0 f)
              (weierstrass_quady f c NONE)) /\
         (!p1 p2.
              weierstrass_curve (f,a,ring_0 f) (SOME (p1,p2))
              ==> weierstrass_curve (f,a,ring_0 f)
                  (weierstrass_quady f c (SOME (p1,p2))))) /\
        ((weierstrass_curve (f,a,ring_0 f) NONE
          ==> weierstrass_quady f c
              (weierstrass_add (f,a,ring_0 f) NONE NONE) =
              weierstrass_add (f,a,ring_0 f)
              (weierstrass_quady f c NONE)
              (weierstrass_quady f c NONE)) /\
         (!p1 p2.
              weierstrass_curve (f,a,ring_0 f) NONE /\
              weierstrass_curve (f,a,ring_0 f) (SOME (p1,p2))
              ==> weierstrass_quady f c
                  (weierstrass_add (f,a,ring_0 f) NONE (SOME (p1,p2))) =
                  weierstrass_add (f,a,ring_0 f)
                  (weierstrass_quady f c NONE)
                  (weierstrass_quady f c (SOME (p1,p2))))) /\
        (!p1 p2.
             (weierstrass_curve (f,a,ring_0 f) (SOME (p1,p2)) /\
              weierstrass_curve (f,a,ring_0 f) NONE
              ==> weierstrass_quady f c
                  (weierstrass_add (f,a,ring_0 f) (SOME (p1,p2)) NONE) =
                  weierstrass_add (f,a,ring_0 f)
                  (weierstrass_quady f c (SOME (p1,p2)))
                  (weierstrass_quady f c NONE)) /\
             (!p1' p2'.
                  weierstrass_curve (f,a,ring_0 f) (SOME (p1,p2)) /\
                  weierstrass_curve (f,a,ring_0 f) (SOME (p1',p2'))
                  ==> weierstrass_quady f c
                      (weierstrass_add (f,a,ring_0 f) (SOME (p1,p2))
                      (SOME (p1',p2'))) =
                      weierstrass_add (f,a,ring_0 f)
                      (weierstrass_quady f c (SOME (p1,p2)))
                      (weierstrass_quady f c (SOME (p1',p2'))))) [239]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_quady; weierstrass_add]),14,13,12,11,10,9,8,7,6,238;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM; IN]),14,13,12,11,10,9,8,7,6,239;
      field f /\
      ~num_divides (ring_char f) 2 /\
      ~num_divides (ring_char f) 3 /\
      a IN ring_carrier f /\
      ring_0 f IN ring_carrier f /\
      weierstrass_nonsingular (f,a,ring_0 f) /\
      c IN ring_carrier f /\
      ring_pow f c 4 = ring_1 f /\
      ~(ring_pow f c 2 = ring_1 f)
      ==> (!x.
               x IN weierstrass_curve (f,a,ring_0 f)
               ==> weierstrass_quady f c x IN
                   weierstrass_curve (f,a,ring_0 f)) /\
          (!x y.
               x IN weierstrass_curve (f,a,ring_0 f) /\
               y IN weierstrass_curve (f,a,ring_0 f)
               ==> weierstrass_quady f c
                   (weierstrass_add (f,a,ring_0 f) x y) =
                   weierstrass_add (f,a,ring_0 f)
                   (weierstrass_quady f c x)
                   (weierstrass_quady f c y)) [240]
        by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
      field f /\
      ~(ring_char f = 2) /\
      ~(ring_char f = 3) /\
      a IN ring_carrier f /\
      ring_0 f IN ring_carrier f /\
      weierstrass_nonsingular (f,a,ring_0 f) /\
      c IN ring_carrier f /\
      ring_pow f c 4 = ring_1 f /\
      ~(ring_pow f c 2 = ring_1 f)
      ==> (!x.
               x IN weierstrass_curve (f,a,ring_0 f)
               ==> weierstrass_quady f c x IN
                   weierstrass_curve (f,a,ring_0 f)) /\
          (!x y.
               x IN weierstrass_curve (f,a,ring_0 f) /\
               y IN weierstrass_curve (f,a,ring_0 f)
               ==> weierstrass_quady f c
                   (weierstrass_add (f,a,ring_0 f) x y) =
                   weierstrass_add (f,a,ring_0 f)
                   (weierstrass_quady f c x)
                   (weierstrass_quady f c y)) [241]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FIELD_CHAR_NOT23]),240;
      field f /\
      ~(ring_char f = 2) /\
      ~(ring_char f = 3) /\
      a IN ring_carrier f /\
      ring_0 f IN ring_carrier f /\
      weierstrass_nonsingular (f,a,ring_0 f) /\
      c IN ring_carrier f /\
      ring_pow f c 4 = ring_1 f /\
      ~(ring_pow f c 2 = ring_1 f)
      ==> IMAGE (weierstrass_quady f c)
          (group_carrier (weierstrass_group (f,a,ring_0 f))) SUBSET
          group_carrier (weierstrass_group (f,a,ring_0 f)) /\
          (!x y.
               x IN group_carrier (weierstrass_group (f,a,ring_0 f)) /\
               y IN group_carrier (weierstrass_group (f,a,ring_0 f))
               ==> weierstrass_quady f c
                   (group_mul (weierstrass_group (f,a,ring_0 f)) x y) =
                   group_mul (weierstrass_group (f,a,ring_0 f))
                   (weierstrass_quady f c x)
                   (weierstrass_quady f c y)) [242]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [SUBSET; FORALL_IN_IMAGE; WEIERSTRASS_GROUP; GROUP_ID]),4,241;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [group_endomorphism; GROUP_HOMOMORPHISM]),4,242;
    ~(b = ring_0 f)
    ==> field f /\
    ~(ring_char f = 2) /\
    ~(ring_char f = 3) /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    weierstrass_nonsingular (f,a,b) /\
    c IN ring_carrier f /\
    b = ring_0 f /\
    ring_pow f c 4 = ring_1 f /\
    ~(ring_pow f c 2 = ring_1 f)
    ==> group_endomorphism (weierstrass_group (f,a,b)) (weierstrass_quady f c) [243]
    proof
      assume ~(b = ring_0 f) [244];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [group_endomorphism; GROUP_HOMOMORPHISM]),244;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "b:A = ring_0 f")),3,243;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

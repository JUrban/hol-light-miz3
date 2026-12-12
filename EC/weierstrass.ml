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

let WEIERSTRASS_ADD_ASSOC = Miz3_inline.prove
 (`!f a (b:A) p q r.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        weierstrass_nonsingular(f,a,b) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        weierstrass_curve(f,a,b) p /\
        weierstrass_curve(f,a,b) q /\
        weierstrass_curve(f,a,b) r
        ==> weierstrass_add (f,a,b) p (weierstrass_add (f,a,b) q r) =
            weierstrass_add (f,a,b) (weierstrass_add (f,a,b) p q) r`,
  ("@binding:EC/weierstrass.ml:200:4:WEIERSTRASS_ADD_ASSOC:0", {miz|!(f :(A)ring) a b p q r.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    ~(ring_char (f :(A)ring) = 3) /\
    weierstrass_nonsingular ((f :(A)ring),a,b) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    weierstrass_curve ((f :(A)ring),a,b) p /\
    weierstrass_curve ((f :(A)ring),a,b) q /\
    weierstrass_curve ((f :(A)ring),a,b) r
    ==> weierstrass_add ((f :(A)ring),a,b) p
        (weierstrass_add ((f :(A)ring),a,b) q r) =
        weierstrass_add ((f :(A)ring),a,b)
        (weierstrass_add ((f :(A)ring),a,b) p q)
        r [1]
proof
  !(f :(A)ring).
      field (f :(A)ring)
      ==> ~num_divides (ring_char (f :(A)ring)) 2
      ==> ~num_divides (ring_char (f :(A)ring)) 3
      ==> (!a b.
               weierstrass_nonsingular ((f :(A)ring),a,b)
               ==> a IN ring_carrier (f :(A)ring)
               ==> b IN ring_carrier (f :(A)ring)
               ==> (!p.
                        weierstrass_curve ((f :(A)ring),a,b) p
                        ==> (!q.
                                 weierstrass_curve ((f :(A)ring),a,b) q
                                 ==> (!r.
                                          weierstrass_curve
                                          ((f :(A)ring),a,b)
                                          r
                                          ==> weierstrass_add
                                              ((f :(A)ring),a,b)
                                              p
                                              (weierstrass_add
                                               ((f :(A)ring),a,b)
                                               q
                                              r) =
                                              weierstrass_add
                                              ((f :(A)ring),a,b)
                                              (weierstrass_add
                                               ((f :(A)ring),a,b)
                                               p
                                              q)
                                              r)))) [2]
  proof
    let f be (A)ring;
    ~num_divides (ring_char f) 3
    ==> ~num_divides (ring_char f) 2
    ==> field f
    ==> (!a b.
    weierstrass_nonsingular (f,a,b)
    ==> a IN ring_carrier f
    ==> b IN ring_carrier f
    ==> (!p.
            weierstrass_curve (f,a,b) p
            ==> (!q.
                     weierstrass_curve (f,a,b) q
                     ==> (!r.
                              weierstrass_curve (f,a,b) r
                              ==> weierstrass_add (f,a,b) p
                                  (weierstrass_add (f,a,b) q r) =
                                  weierstrass_add (f,a,b)
                                  (weierstrass_add (f,a,b) p q)
                                  r)))) [3]
    proof
      assume ~num_divides (ring_char f) 3 [4];
      assume ~num_divides (ring_char f) 2 [5];
      assume field f [6];
      !a b.
          weierstrass_nonsingular (f,a,b)
          ==> a IN ring_carrier f
          ==> b IN ring_carrier f
          ==> (!p.
                   weierstrass_curve (f,a,b) p
                   ==> (!q.
                            weierstrass_curve (f,a,b) q
                            ==> (!r.
                                     weierstrass_curve (f,a,b) r
                                     ==> weierstrass_add (f,a,b) p
                                         (weierstrass_add (f,a,b) q r) =
                                         weierstrass_add (f,a,b)
                                         (weierstrass_add (f,a,b) p q)
                                         r))) [7]
      proof
        let a b be A;
        b IN ring_carrier f
        ==> a IN ring_carrier f
        ==> weierstrass_nonsingular (f,a,b)
        ==> (!p.
                 weierstrass_curve (f,a,b) p
                 ==> (!q.
                          weierstrass_curve (f,a,b) q
                          ==> (!r.
                                   weierstrass_curve (f,a,b) r
                                   ==> weierstrass_add (f,a,b) p
                                       (weierstrass_add (f,a,b) q r) =
                                       weierstrass_add (f,a,b)
                                       (weierstrass_add (f,a,b) p q)
                                       r))) [8]
        proof
          assume b IN ring_carrier f [9];
          assume a IN ring_carrier f [10];
          assume weierstrass_nonsingular (f,a,b) [11];
          !x1 y1.
              weierstrass_curve (f,a,b) (SOME (x1,y1))
              ==> weierstrass_curve (f,a,b)
                  (weierstrass_neg (f,a,b) (SOME (x1,y1))) [12]
          proof
            let x1 y1 be A;
            ring_pow f y1 2 =
            ring_add f (ring_pow f x1 3)
            (ring_add f (ring_mul f a x1) b)
            ==> y1 IN ring_carrier f
            ==> x1 IN ring_carrier f
            ==> x1 IN ring_carrier f [13]
            proof
              assume ring_pow f y1 2 =
                     ring_add f (ring_pow f x1 3)
                     (ring_add f (ring_mul f a x1) b) [14];
              assume y1 IN ring_carrier f [15];
              assume x1 IN ring_carrier f [16];
            qed by ACCEPT_TAC,16;
            ring_pow f y1 2 =
            ring_add f (ring_pow f x1 3)
            (ring_add f (ring_mul f a x1) b)
            ==> y1 IN ring_carrier f
            ==> x1 IN ring_carrier f
            ==> ring_neg f y1 IN ring_carrier f [17]
            proof
              assume ring_pow f y1 2 =
                     ring_add f (ring_pow f x1 3)
                     (ring_add f (ring_mul f a x1) b) [18];
              assume y1 IN ring_carrier f [19];
              assume x1 IN ring_carrier f [20];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),6,5,4,11,10,9,20,19,18;
            ring_pow f y1 2 =
            ring_add f (ring_pow f x1 3)
            (ring_add f (ring_mul f a x1) b)
            ==> y1 IN ring_carrier f
            ==> x1 IN ring_carrier f
            ==> ring_pow f (ring_neg f y1) 2 =
                ring_add f (ring_pow f x1 3)
                (ring_add f (ring_mul f a x1) b) [21]
            proof
              assume ring_pow f y1 2 =
                     ring_add f (ring_pow f x1 3)
                     (ring_add f (ring_mul f a x1) b) [22];
              assume y1 IN ring_carrier f [23];
              assume x1 IN ring_carrier f [24];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,24,23,22;
            x1 IN ring_carrier f /\
            y1 IN ring_carrier f /\
            ring_pow f y1 2 =
            ring_add f (ring_pow f x1 3)
            (ring_add f (ring_mul f a x1) b)
            ==> x1 IN ring_carrier f /\
                ring_neg f y1 IN ring_carrier f /\
                ring_pow f (ring_neg f y1) 2 =
                ring_add f (ring_pow f x1 3)
                (ring_add f (ring_mul f a x1) b) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC),6,5,4,11,10,9,13,17,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,25;
          !p1 p2.
              weierstrass_curve (f,a,b) (SOME (p1,p2))
              ==> weierstrass_curve (f,a,b)
                  (weierstrass_neg (f,a,b) (SOME (p1,p2))) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x1:A"; parse_term "y1:A"]),6,5,4,11,10,9,12;
          !x1 y1 p1' p2'.
              weierstrass_curve (f,a,b) (SOME (x1,y1)) /\
              weierstrass_curve (f,a,b) (SOME (p1',p2'))
              ==> weierstrass_curve (f,a,b)
                  (weierstrass_add (f,a,b) (SOME (x1,y1))
                  (SOME (p1',p2'))) [27]
          proof
            let x1 y1 be A;
            !x2 y2.
                weierstrass_curve (f,a,b) (SOME (x1,y1)) /\
                weierstrass_curve (f,a,b) (SOME (x2,y2))
                ==> weierstrass_curve (f,a,b)
                    (weierstrass_add (f,a,b) (SOME (x1,y1))
                    (SOME (x2,y2))) [28]
            proof
              let x2 y2 be A;
              y1 = y2 /\ ~(y1 = ring_0 f)
              ==> x1 = x2
              ==> x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_curve (f,a,b)
                  (let m =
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
                       ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 in
                   SOME (x3,y3)) [29]
              proof
                assume y1 = y2 /\ ~(y1 = ring_0 f) [30];
                assume x1 = x2 [31];
                !m x3 y3.
                    ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 =
                    y3
                    ==> ring_sub f (ring_pow f m 2)
                        (ring_mul f (ring_of_num f 2) x2) =
                        x3
                    ==> ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f x2 2))
                        a)
                        (ring_mul f (ring_of_num f 2) y2) =
                        m
                    ==> x2 IN ring_carrier f /\
                        y2 IN ring_carrier f /\
                        ring_pow f y2 2 =
                        ring_add f (ring_pow f x2 3)
                        (ring_add f (ring_mul f a x2) b)
                    ==> weierstrass_curve (f,a,b) (SOME (x3,y3)) [32]
                proof
                  let m x3 y3 be A;
                  assume ring_sub f (ring_mul f m (ring_sub f x2 x3))
                         y2 =
                         y3 [33];
                  assume ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) x2) =
                         x3 [34];
                  assume ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x2 2))
                         a)
                         (ring_mul f (ring_of_num f 2) y2) =
                         m [35];
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> y2 IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> weierstrass_curve (f,a,b) (SOME (x3,y3)) [36]
                  proof
                    assume ring_pow f y2 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [37];
                    assume y2 IN ring_carrier f [38];
                    assume x2 IN ring_carrier f [39];
                    ~(y1 = ring_0 f)
                    ==> y1 = y2
                    ==> x3 IN ring_carrier f [40]
                    proof
                      assume ~(y1 = ring_0 f) [41];
                      assume y1 = y2 [42];
                      ~(y1 = ring_0 f)
                      ==> ring_pow f y1 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> y1 IN ring_carrier f
                      ==> x1 IN ring_carrier f
                      ==> ring_sub f (ring_mul f m (ring_sub f x1 x3))
                          y1 =
                          y3
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_mul f (ring_of_num f 2) x1) =
                          x3
                      ==> ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2) y1) =
                          m
                      ==> x3 IN ring_carrier f [43]
                      proof
                        assume ~(y1 = ring_0 f) [44];
                        assume ring_pow f y1 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [45];
                        assume y1 IN ring_carrier f [46];
                        assume x1 IN ring_carrier f [47];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x1 x3))
                               y1 =
                               y3 [48];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x1) =
                               x3 [49];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x1 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y1) =
                               m [50];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),6,5,4,11,10,9,50,49,48,47,46,45,44;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,31,35,34,33,39,38,37,42,41,43;
                    x3 IN ring_carrier f [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,31,30,35,34,33,39,38,37,40;
                    ~(y1 = ring_0 f)
                    ==> y1 = y2
                    ==> y3 IN ring_carrier f [52]
                    proof
                      assume ~(y1 = ring_0 f) [53];
                      assume y1 = y2 [54];
                      ~(y1 = ring_0 f)
                      ==> ring_pow f y1 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> y1 IN ring_carrier f
                      ==> x1 IN ring_carrier f
                      ==> ring_sub f (ring_mul f m (ring_sub f x1 x3))
                          y1 =
                          y3
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_mul f (ring_of_num f 2) x1) =
                          x3
                      ==> ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2) y1) =
                          m
                      ==> y3 IN ring_carrier f [55]
                      proof
                        assume ~(y1 = ring_0 f) [56];
                        assume ring_pow f y1 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [57];
                        assume y1 IN ring_carrier f [58];
                        assume x1 IN ring_carrier f [59];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x1 x3))
                               y1 =
                               y3 [60];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x1) =
                               x3 [61];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x1 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y1) =
                               m [62];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),6,5,4,11,10,9,62,61,60,59,58,57,56;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,31,35,34,33,39,38,37,54,53,55;
                    y3 IN ring_carrier f [63]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,31,30,35,34,33,39,38,37,52;
                    ~(y1 = ring_0 f)
                    ==> y1 = y2
                    ==> ring_pow f y3 2 =
                        ring_add f (ring_pow f x3 3)
                        (ring_add f (ring_mul f a x3) b) [64]
                    proof
                      assume ~(y1 = ring_0 f) [65];
                      assume y1 = y2 [66];
                      ~(y1 = ring_0 f)
                      ==> ring_pow f y1 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> y1 IN ring_carrier f
                      ==> x1 IN ring_carrier f
                      ==> ring_sub f (ring_mul f m (ring_sub f x1 x3))
                          y1 =
                          y3
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_mul f (ring_of_num f 2) x1) =
                          x3
                      ==> ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2) y1) =
                          m
                      ==> ring_pow f y3 2 =
                          ring_add f (ring_pow f x3 3)
                          (ring_add f (ring_mul f a x3) b) [67]
                      proof
                        assume ~(y1 = ring_0 f) [68];
                        assume ring_pow f y1 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [69];
                        assume y1 IN ring_carrier f [70];
                        assume x1 IN ring_carrier f [71];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x1 x3))
                               y1 =
                               y3 [72];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x1) =
                               x3 [73];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x1 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y1) =
                               m [74];
                        !z'' z' z.
                            z'' IN ring_carrier f
                            ==> z' IN ring_carrier f
                            ==> z IN ring_carrier f
                            ==> m IN ring_carrier f
                            ==> x3 IN ring_carrier f
                            ==> y3 IN ring_carrier f
                            ==> ~num_divides (ring_char f) 108 [75]
                        proof
                          let z'' z' z be A;
                          assume z'' IN ring_carrier f [76];
                          assume z' IN ring_carrier f [77];
                          assume z IN ring_carrier f [78];
                          assume m IN ring_carrier f [79];
                          assume x3 IN ring_carrier f [80];
                          assume y3 IN ring_carrier f [81];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,71,70,81,80,79,78,77,76;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,74,73,72,71,70,69,68,75;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,31,35,34,33,39,38,37,66,65,67;
                    ring_pow f y3 2 =
                    ring_add f (ring_pow f x3 3)
                    (ring_add f (ring_mul f a x3) b) [82]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,31,30,35,34,33,39,38,37,64;
                    x3 IN ring_carrier f /\
                    y3 IN ring_carrier f /\
                    ring_pow f y3 2 =
                    ring_add f (ring_pow f x3 3)
                    (ring_add f (ring_mul f a x3) b) [83]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT (orelse_ GEN_TAC CONJ_TAC)),6,5,4,11,10,9,31,30,35,34,33,39,38,37,51,63,82;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,31,30,35,34,33,39,38,37,83;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,31,30,35,34,33,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,31,30,32;
              ~(y1 = y2 /\ ~(y1 = ring_0 f))
              ==> x1 = x2
              ==> (x2 IN ring_carrier f /\
                   y1 IN ring_carrier f /\
                   ring_pow f y1 2 =
                   ring_add f (ring_pow f x2 3)
                   (ring_add f (ring_mul f a x2) b)) /\
                  x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_curve (f,a,b) NONE [84]
              proof
                assume ~(y1 = y2 /\ ~(y1 = ring_0 f)) [85];
                assume x1 = x2 [86];
                ring_pow f y2 2 =
                ring_add f (ring_pow f x2 3)
                (ring_add f (ring_mul f a x2) b)
                ==> y2 IN ring_carrier f
                ==> ring_pow f y1 2 =
                    ring_add f (ring_pow f x2 3)
                    (ring_add f (ring_mul f a x2) b)
                ==> y1 IN ring_carrier f
                ==> x2 IN ring_carrier f
                ==> weierstrass_curve (f,a,b) NONE [87]
                proof
                  assume ring_pow f y2 2 =
                         ring_add f (ring_pow f x2 3)
                         (ring_add f (ring_mul f a x2) b) [88];
                  assume y2 IN ring_carrier f [89];
                  assume ring_pow f y1 2 =
                         ring_add f (ring_pow f x2 3)
                         (ring_add f (ring_mul f a x2) b) [90];
                  assume y1 IN ring_carrier f [91];
                  assume x2 IN ring_carrier f [92];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,86,85,92,91,90,89,88;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,86,85,87;
              ~(x1 = x2)
              ==> (x1 IN ring_carrier f /\
                   y1 IN ring_carrier f /\
                   ring_pow f y1 2 =
                   ring_add f (ring_pow f x1 3)
                   (ring_add f (ring_mul f a x1) b)) /\
                  x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_curve (f,a,b)
                  (let m =
                       ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
                   let x3 =
                       ring_sub f (ring_pow f m 2) (ring_add f x1 x2) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
                   SOME (x3,y3)) [93]
              proof
                assume ~(x1 = x2) [94];
                !m x3 y3.
                    ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 =
                    y3
                    ==> ring_sub f (ring_pow f m 2) (ring_add f x1 x2) =
                        x3
                    ==> ring_div f (ring_sub f y2 y1)
                        (ring_sub f x2 x1) =
                        m
                    ==> (x1 IN ring_carrier f /\
                         y1 IN ring_carrier f /\
                         ring_pow f y1 2 =
                         ring_add f (ring_pow f x1 3)
                         (ring_add f (ring_mul f a x1) b)) /\
                        x2 IN ring_carrier f /\
                        y2 IN ring_carrier f /\
                        ring_pow f y2 2 =
                        ring_add f (ring_pow f x2 3)
                        (ring_add f (ring_mul f a x2) b)
                    ==> weierstrass_curve (f,a,b) (SOME (x3,y3)) [95]
                proof
                  let m x3 y3 be A;
                  assume ring_sub f (ring_mul f m (ring_sub f x1 x3))
                         y1 =
                         y3 [96];
                  assume ring_sub f (ring_pow f m 2) (ring_add f x1 x2) =
                         x3 [97];
                  assume ring_div f (ring_sub f y2 y1)
                         (ring_sub f x2 x1) =
                         m [98];
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> y2 IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> ring_pow f y1 2 =
                      ring_add f (ring_pow f x1 3)
                      (ring_add f (ring_mul f a x1) b)
                  ==> y1 IN ring_carrier f
                  ==> x1 IN ring_carrier f
                  ==> weierstrass_curve (f,a,b) (SOME (x3,y3)) [99]
                  proof
                    assume ring_pow f y2 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [100];
                    assume y2 IN ring_carrier f [101];
                    assume x2 IN ring_carrier f [102];
                    assume ring_pow f y1 2 =
                           ring_add f (ring_pow f x1 3)
                           (ring_add f (ring_mul f a x1) b) [103];
                    assume y1 IN ring_carrier f [104];
                    assume x1 IN ring_carrier f [105];
                    x3 IN ring_carrier f [106]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),6,5,4,11,10,9,94,98,97,96,105,104,103,102,101,100;
                    y3 IN ring_carrier f [107]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),6,5,4,11,10,9,94,98,97,96,105,104,103,102,101,100;
                    ring_pow f y3 2 =
                    ring_add f (ring_pow f x3 3)
                    (ring_add f (ring_mul f a x3) b) [108]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,94,98,97,96,105,104,103,102,101,100;
                    x3 IN ring_carrier f /\
                    y3 IN ring_carrier f /\
                    ring_pow f y3 2 =
                    ring_add f (ring_pow f x3 3)
                    (ring_add f (ring_mul f a x3) b) [109]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT (orelse_ GEN_TAC CONJ_TAC)),6,5,4,11,10,9,94,98,97,96,105,104,103,102,101,100,106,107,108;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,94,98,97,96,105,104,103,102,101,100,109;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,94,98,97,96,99;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,94,95;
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
              ==> weierstrass_curve (f,a,b)
                  (if x1 = x2
                   then if y1 = y2 /\ ~(y1 = ring_0 f)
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
                                 ring_sub f
                                 (ring_mul f m (ring_sub f x1 x3))
                                 y1 in
                             SOME (x3,y3)
                        else NONE
                   else let m =
                            ring_div f (ring_sub f y2 y1)
                            (ring_sub f x2 x1) in
                        let x3 =
                            ring_sub f (ring_pow f m 2)
                            (ring_add f x1 x2) in
                        let y3 =
                            ring_sub f
                            (ring_mul f m (ring_sub f x1 x3))
                            y1 in
                        SOME (x3,y3)) [110]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,5,4,11,10,9,29,84,93;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,110;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRY (MAP_EVERY X_GEN_TAC [parse_term "x2:A"; parse_term "y2:A"])),6,5,4,11,10,9,28;
          !p1 p2 p1' p2'.
              weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
              weierstrass_curve (f,a,b) (SOME (p1',p2'))
              ==> weierstrass_curve (f,a,b)
                  (weierstrass_add (f,a,b) (SOME (p1,p2))
                  (SOME (p1',p2'))) [111]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x1:A"; parse_term "y1:A"]),6,5,4,11,10,9,27;
          !x1 y1.
              weierstrass_curve (f,a,b) (SOME (x1,y1))
              ==> weierstrass_add (f,a,b)
                  (weierstrass_neg (f,a,b) (SOME (x1,y1)))
                  (SOME (x1,y1)) =
                  NONE [112]
          proof
            let x1 y1 be A;
            ring_neg f y1 = y1 /\ ~(ring_neg f y1 = ring_0 f)
            ==> x1 IN ring_carrier f /\
                y1 IN ring_carrier f /\
                ring_pow f y1 2 =
                ring_add f (ring_pow f x1 3)
                (ring_add f (ring_mul f a x1) b)
            ==> (let m =
                     ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                     a)
                     (ring_mul f (ring_of_num f 2) y1) in
                 let x3 =
                     ring_sub f (ring_pow f m 2)
                     (ring_mul f (ring_of_num f 2) x1) in
                 let y3 =
                     ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
                 SOME (x3,y3)) =
                NONE [113]
            proof
              assume ring_neg f y1 = y1 /\ ~(ring_neg f y1 = ring_0 f) [114];
              !m x3 y3.
                  ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 = y3
                  ==> ring_sub f (ring_pow f m 2)
                      (ring_mul f (ring_of_num f 2) x1) =
                      x3
                  ==> ring_div f
                      (ring_add f
                       (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                      a)
                      (ring_mul f (ring_of_num f 2) y1) =
                      m
                  ==> x1 IN ring_carrier f /\
                      y1 IN ring_carrier f /\
                      ring_pow f y1 2 =
                      ring_add f (ring_pow f x1 3)
                      (ring_add f (ring_mul f a x1) b)
                  ==> SOME (x3,y3) = NONE [115]
              proof
                let m x3 y3 be A;
                assume ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 =
                       y3 [116];
                assume ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2) x1) =
                       x3 [117];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f x1 2))
                       a)
                       (ring_mul f (ring_of_num f 2) y1) =
                       m [118];
                ring_pow f y1 2 =
                ring_add f (ring_pow f x1 3)
                (ring_add f (ring_mul f a x1) b)
                ==> y1 IN ring_carrier f
                ==> x1 IN ring_carrier f
                ==> F [119]
                proof
                  assume ring_pow f y1 2 =
                         ring_add f (ring_pow f x1 3)
                         (ring_add f (ring_mul f a x1) b) [120];
                  assume y1 IN ring_carrier f [121];
                  assume x1 IN ring_carrier f [122];
                  ~(ring_neg f y1 = ring_0 f)
                  ==> ring_neg f y1 = y1
                  ==> F [123]
                  proof
                    assume ~(ring_neg f y1 = ring_0 f) [124];
                    assume ring_neg f y1 = y1 [125];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,118,117,116,122,121,120,125,124;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,114,118,117,116,122,121,120,123;
                ~(x1 IN ring_carrier f /\
                  y1 IN ring_carrier f /\
                  ring_pow f y1 2 =
                  ring_add f (ring_pow f x1 3)
                  (ring_add f (ring_mul f a x1) b)) [126]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,114,118,117,116,119;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,114,118,117,116,126;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,114,115;
            x1 IN ring_carrier f /\
            y1 IN ring_carrier f /\
            ring_pow f y1 2 =
            ring_add f (ring_pow f x1 3)
            (ring_add f (ring_mul f a x1) b)
            ==> (if ring_neg f y1 = y1 /\ ~(ring_neg f y1 = ring_0 f)
                 then let m =
                          ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2)
                          (ring_neg f y1)) in
                      let x3 =
                          ring_sub f (ring_pow f m 2)
                          (ring_mul f (ring_of_num f 2) x1) in
                      let y3 =
                          ring_sub f (ring_mul f m (ring_sub f x1 x3))
                          (ring_neg f y1) in
                      SOME (x3,y3)
                 else NONE) =
                NONE [127]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,5,4,11,10,9,113;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,127;
          !p1 p2.
              weierstrass_curve (f,a,b) (SOME (p1,p2))
              ==> weierstrass_add (f,a,b)
                  (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                  (SOME (p1,p2)) =
                  NONE [128]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x1:A"; parse_term "y1:A"]),6,5,4,11,10,9,112;
          !x1 y1 p1' p2'.
              weierstrass_curve (f,a,b) (SOME (x1,y1)) /\
              weierstrass_curve (f,a,b) (SOME (p1',p2'))
              ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                  (SOME (p1',p2')) =
                  weierstrass_add (f,a,b) (SOME (p1',p2'))
                  (SOME (x1,y1)) [129]
          proof
            let x1 y1 be A;
            !x2 y2.
                weierstrass_curve (f,a,b) (SOME (x1,y1)) /\
                weierstrass_curve (f,a,b) (SOME (x2,y2))
                ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                    (SOME (x2,y2)) =
                    weierstrass_add (f,a,b) (SOME (x2,y2))
                    (SOME (x1,y1)) [130]
            proof
              let x2 y2 be A;
              y2 = ring_0 f
              ==> y1 = y2 /\ ~(y1 = ring_0 f)
              ==> x1 = x2
              ==> x2 IN ring_carrier f /\
                  ring_0 f IN ring_carrier f /\
                  ring_pow f (ring_0 f) 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> (let m =
                       ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f x2 2))
                       a)
                       (ring_mul f (ring_of_num f 2) (ring_0 f)) in
                   let x3 =
                       ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2) x2) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x2 x3))
                       (ring_0 f) in
                   SOME (x3,y3)) =
                  NONE [131]
              proof
                assume y2 = ring_0 f [132];
                assume y1 = y2 /\ ~(y1 = ring_0 f) [133];
                assume x1 = x2 [134];
                !m x3 y3.
                    ring_sub f (ring_mul f m (ring_sub f x2 x3))
                    (ring_0 f) =
                    y3
                    ==> ring_sub f (ring_pow f m 2)
                        (ring_mul f (ring_of_num f 2) x2) =
                        x3
                    ==> ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f x2 2))
                        a)
                        (ring_mul f (ring_of_num f 2) (ring_0 f)) =
                        m
                    ==> x2 IN ring_carrier f /\
                        ring_0 f IN ring_carrier f /\
                        ring_pow f (ring_0 f) 2 =
                        ring_add f (ring_pow f x2 3)
                        (ring_add f (ring_mul f a x2) b)
                    ==> SOME (x3,y3) = NONE [135]
                proof
                  let m x3 y3 be A;
                  assume ring_sub f (ring_mul f m (ring_sub f x2 x3))
                         (ring_0 f) =
                         y3 [136];
                  assume ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) x2) =
                         x3 [137];
                  assume ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x2 2))
                         a)
                         (ring_mul f (ring_of_num f 2) (ring_0 f)) =
                         m [138];
                  ring_pow f (ring_0 f) 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> ring_0 f IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> F [139]
                  proof
                    assume ring_pow f (ring_0 f) 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [140];
                    assume ring_0 f IN ring_carrier f [141];
                    assume x2 IN ring_carrier f [142];
                    ~(y1 = ring_0 f) ==> y1 = y2 ==> F [143]
                    proof
                      assume ~(y1 = ring_0 f) [144];
                      assume y1 = y2 [145];
                      ~(y1 = ring_0 f)
                      ==> ring_pow f (ring_0 f) 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> ring_0 f IN ring_carrier f
                      ==> x1 IN ring_carrier f
                      ==> ring_sub f (ring_mul f m (ring_sub f x1 x3))
                          (ring_0 f) =
                          y3
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_mul f (ring_of_num f 2) x1) =
                          x3
                      ==> ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2) (ring_0 f)) =
                          m
                      ==> y1 = ring_0 f
                      ==> F [146]
                      proof
                        assume ~(y1 = ring_0 f) [147];
                        assume ring_pow f (ring_0 f) 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [148];
                        assume ring_0 f IN ring_carrier f [149];
                        assume x1 IN ring_carrier f [150];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x1 x3))
                               (ring_0 f) =
                               y3 [151];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x1) =
                               x3 [152];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x1 2))
                               a)
                               (ring_mul f (ring_of_num f 2)
                               (ring_0 f)) =
                               m [153];
                        assume y1 = ring_0 f [154];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,154,153,152,151,150,149,148,147;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,134,132,138,137,136,142,141,140,145,144,146;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,134,133,132,138,137,136,142,141,140,143;
                  ~(x2 IN ring_carrier f /\
                    ring_0 f IN ring_carrier f /\
                    ring_pow f (ring_0 f) 2 =
                    ring_add f (ring_pow f x2 3)
                    (ring_add f (ring_mul f a x2) b)) [155]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,134,133,132,138,137,136,139;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,134,133,132,138,137,136,155;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,134,133,132,135;
              y2 = y1 /\ ~(y2 = ring_0 f)
              ==> ~(y1 = y2 /\ ~(y1 = ring_0 f))
              ==> x1 = x2
              ==> x2 IN ring_carrier f /\
                  y1 IN ring_carrier f /\
                  ring_pow f y1 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> NONE =
                  (let m =
                       ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f x2 2))
                       a)
                       (ring_mul f (ring_of_num f 2) y1) in
                   let x3 =
                       ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2) x2) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x2 x3)) y1 in
                   SOME (x3,y3)) [156]
              proof
                assume y2 = y1 /\ ~(y2 = ring_0 f) [157];
                assume ~(y1 = y2 /\ ~(y1 = ring_0 f)) [158];
                assume x1 = x2 [159];
                !m x3 y3.
                    ring_sub f (ring_mul f m (ring_sub f x2 x3)) y1 =
                    y3
                    ==> ring_sub f (ring_pow f m 2)
                        (ring_mul f (ring_of_num f 2) x2) =
                        x3
                    ==> ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f x2 2))
                        a)
                        (ring_mul f (ring_of_num f 2) y1) =
                        m
                    ==> x2 IN ring_carrier f /\
                        y1 IN ring_carrier f /\
                        ring_pow f y1 2 =
                        ring_add f (ring_pow f x2 3)
                        (ring_add f (ring_mul f a x2) b)
                    ==> NONE = SOME (x3,y3) [160]
                proof
                  let m x3 y3 be A;
                  assume ring_sub f (ring_mul f m (ring_sub f x2 x3))
                         y1 =
                         y3 [161];
                  assume ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) x2) =
                         x3 [162];
                  assume ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x2 2))
                         a)
                         (ring_mul f (ring_of_num f 2) y1) =
                         m [163];
                  ring_pow f y1 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> y1 IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> F [164]
                  proof
                    assume ring_pow f y1 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [165];
                    assume y1 IN ring_carrier f [166];
                    assume x2 IN ring_carrier f [167];
                    ~(y2 = ring_0 f) ==> y2 = y1 ==> F [168]
                    proof
                      assume ~(y2 = ring_0 f) [169];
                      assume y2 = y1 [170];
                      ~(y2 = ring_0 f)
                      ==> ring_pow f y2 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> y2 IN ring_carrier f
                      ==> x1 IN ring_carrier f
                      ==> ring_sub f (ring_mul f m (ring_sub f x1 x3))
                          y2 =
                          y3
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_mul f (ring_of_num f 2) x1) =
                          x3
                      ==> ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2) y2) =
                          m
                      ==> ~(y2 = y2 /\ ~(y2 = ring_0 f))
                      ==> F [171]
                      proof
                        assume ~(y2 = ring_0 f) [172];
                        assume ring_pow f y2 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [173];
                        assume y2 IN ring_carrier f [174];
                        assume x1 IN ring_carrier f [175];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x1 x3))
                               y2 =
                               y3 [176];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x1) =
                               x3 [177];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x1 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y2) =
                               m [178];
                        assume ~(y2 = y2 /\ ~(y2 = ring_0 f)) [179];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,179,178,177,176,175,174,173,172;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,159,158,163,162,161,167,166,165,170,169,171;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,159,158,157,163,162,161,167,166,165,168;
                  ~(x2 IN ring_carrier f /\
                    y1 IN ring_carrier f /\
                    ring_pow f y1 2 =
                    ring_add f (ring_pow f x2 3)
                    (ring_add f (ring_mul f a x2) b)) [180]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,159,158,157,163,162,161,164;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,159,158,157,163,162,161,180;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,159,158,157,160;
              ~(x1 = x2)
              ==> (x1 IN ring_carrier f /\
                   y1 IN ring_carrier f /\
                   ring_pow f y1 2 =
                   ring_add f (ring_pow f x1 3)
                   (ring_add f (ring_mul f a x1) b)) /\
                  x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> (let m =
                       ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
                   let x3 =
                       ring_sub f (ring_pow f m 2) (ring_add f x1 x2) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
                   SOME (x3,y3)) =
                  (let m =
                       ring_div f (ring_sub f y1 y2) (ring_sub f x1 x2) in
                   let x3 =
                       ring_sub f (ring_pow f m 2) (ring_add f x2 x1) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 in
                   SOME (x3,y3)) [181]
              proof
                assume ~(x1 = x2) [182];
                !m' m x3' y3' x3 y3.
                    ring_sub f (ring_mul f m' (ring_sub f x1 x3')) y1 =
                    y3'
                    ==> ring_sub f (ring_pow f m' 2) (ring_add f x1 x2) =
                        x3'
                    ==> ring_div f (ring_sub f y2 y1)
                        (ring_sub f x2 x1) =
                        m'
                    ==> ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 =
                        y3
                    ==> ring_sub f (ring_pow f m 2) (ring_add f x2 x1) =
                        x3
                    ==> ring_div f (ring_sub f y1 y2)
                        (ring_sub f x1 x2) =
                        m
                    ==> (x1 IN ring_carrier f /\
                         y1 IN ring_carrier f /\
                         ring_pow f y1 2 =
                         ring_add f (ring_pow f x1 3)
                         (ring_add f (ring_mul f a x1) b)) /\
                        x2 IN ring_carrier f /\
                        y2 IN ring_carrier f /\
                        ring_pow f y2 2 =
                        ring_add f (ring_pow f x2 3)
                        (ring_add f (ring_mul f a x2) b)
                    ==> SOME (x3',y3') = SOME (x3,y3) [183]
                proof
                  let m' m x3' y3' x3 y3 be A;
                  assume ring_sub f (ring_mul f m' (ring_sub f x1 x3'))
                         y1 =
                         y3' [184];
                  assume ring_sub f (ring_pow f m' 2)
                         (ring_add f x1 x2) =
                         x3' [185];
                  assume ring_div f (ring_sub f y2 y1)
                         (ring_sub f x2 x1) =
                         m' [186];
                  assume ring_sub f (ring_mul f m (ring_sub f x2 x3))
                         y2 =
                         y3 [187];
                  assume ring_sub f (ring_pow f m 2) (ring_add f x2 x1) =
                         x3 [188];
                  assume ring_div f (ring_sub f y1 y2)
                         (ring_sub f x1 x2) =
                         m [189];
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> y2 IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> ring_pow f y1 2 =
                      ring_add f (ring_pow f x1 3)
                      (ring_add f (ring_mul f a x1) b)
                  ==> y1 IN ring_carrier f
                  ==> x1 IN ring_carrier f
                  ==> x3' = x3 [190]
                  proof
                    assume ring_pow f y2 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [191];
                    assume y2 IN ring_carrier f [192];
                    assume x2 IN ring_carrier f [193];
                    assume ring_pow f y1 2 =
                           ring_add f (ring_pow f x1 3)
                           (ring_add f (ring_mul f a x1) b) [194];
                    assume y1 IN ring_carrier f [195];
                    assume x1 IN ring_carrier f [196];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,182,189,188,187,186,185,184,196,195,194,193,192,191;
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> y2 IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> ring_pow f y1 2 =
                      ring_add f (ring_pow f x1 3)
                      (ring_add f (ring_mul f a x1) b)
                  ==> y1 IN ring_carrier f
                  ==> x1 IN ring_carrier f
                  ==> y3' = y3 [197]
                  proof
                    assume ring_pow f y2 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [198];
                    assume y2 IN ring_carrier f [199];
                    assume x2 IN ring_carrier f [200];
                    assume ring_pow f y1 2 =
                           ring_add f (ring_pow f x1 3)
                           (ring_add f (ring_mul f a x1) b) [201];
                    assume y1 IN ring_carrier f [202];
                    assume x1 IN ring_carrier f [203];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,182,189,188,187,186,185,184,203,202,201,200,199,198;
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
                  ==> x3' = x3 /\ y3' = y3 [204]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,182,189,188,187,186,185,184,190,197;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,182,189,188,187,186,185,184,204;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,182,183;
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
              ==> (if x1 = x2
                   then if y1 = y2 /\ ~(y1 = ring_0 f)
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
                                 ring_sub f
                                 (ring_mul f m (ring_sub f x1 x3))
                                 y1 in
                             SOME (x3,y3)
                        else NONE
                   else let m =
                            ring_div f (ring_sub f y2 y1)
                            (ring_sub f x2 x1) in
                        let x3 =
                            ring_sub f (ring_pow f m 2)
                            (ring_add f x1 x2) in
                        let y3 =
                            ring_sub f
                            (ring_mul f m (ring_sub f x1 x3))
                            y1 in
                        SOME (x3,y3)) =
                  (if x2 = x1
                   then if y2 = y1 /\ ~(y2 = ring_0 f)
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
                                 ring_sub f
                                 (ring_mul f m (ring_sub f x2 x3))
                                 y2 in
                             SOME (x3,y3)
                        else NONE
                   else let m =
                            ring_div f (ring_sub f y1 y2)
                            (ring_sub f x1 x2) in
                        let x3 =
                            ring_sub f (ring_pow f m 2)
                            (ring_add f x2 x1) in
                        let y3 =
                            ring_sub f
                            (ring_mul f m (ring_sub f x2 x3))
                            y2 in
                        SOME (x3,y3)) [205]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,5,4,11,10,9,131,156,181;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,205;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRY (MAP_EVERY X_GEN_TAC [parse_term "x2:A"; parse_term "y2:A"])),6,5,4,11,10,9,130;
          !p1 p2 p1' p2'.
              weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
              weierstrass_curve (f,a,b) (SOME (p1',p2'))
              ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                  (SOME (p1',p2')) =
                  weierstrass_add (f,a,b) (SOME (p1',p2'))
                  (SOME (p1,p2)) [206]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x1:A"; parse_term "y1:A"]),6,5,4,11,10,9,129;
          !x1 y1.
              weierstrass_curve (f,a,b) (SOME (x1,y1))
              ==> weierstrass_neg (f,a,b)
                  (weierstrass_neg (f,a,b) (SOME (x1,y1))) =
                  SOME (x1,y1) [207]
          proof
            let x1 y1 be A;
            ring_pow f y1 2 =
            ring_add f (ring_pow f x1 3)
            (ring_add f (ring_mul f a x1) b)
            ==> y1 IN ring_carrier f
            ==> x1 IN ring_carrier f
            ==> ring_neg f (ring_neg f y1) = y1 [208]
            proof
              assume ring_pow f y1 2 =
                     ring_add f (ring_pow f x1 3)
                     (ring_add f (ring_mul f a x1) b) [209];
              assume y1 IN ring_carrier f [210];
              assume x1 IN ring_carrier f [211];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,211,210,209;
            x1 IN ring_carrier f /\
            y1 IN ring_carrier f /\
            ring_pow f y1 2 =
            ring_add f (ring_pow f x1 3)
            (ring_add f (ring_mul f a x1) b)
            ==> ring_neg f (ring_neg f y1) = y1 [212]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,208;
            x1 IN ring_carrier f /\
            y1 IN ring_carrier f /\
            ring_pow f y1 2 =
            ring_add f (ring_pow f x1 3)
            (ring_add f (ring_mul f a x1) b)
            ==> SOME (x1,ring_neg f (ring_neg f y1)) = SOME (x1,y1) [213]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,212;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,213;
          !p1 p2.
              weierstrass_curve (f,a,b) (SOME (p1,p2))
              ==> weierstrass_neg (f,a,b)
                  (weierstrass_neg (f,a,b) (SOME (p1,p2))) =
                  SOME (p1,p2) [214]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x1:A"; parse_term "y1:A"]),6,5,4,11,10,9,207;
          !x1 y1 p1' p2'.
              weierstrass_curve (f,a,b) (SOME (x1,y1)) /\
              weierstrass_curve (f,a,b) (SOME (p1',p2'))
              ==> weierstrass_neg (f,a,b)
                  (weierstrass_add (f,a,b) (SOME (x1,y1))
                  (SOME (p1',p2'))) =
                  weierstrass_add (f,a,b)
                  (weierstrass_neg (f,a,b) (SOME (x1,y1)))
                  (weierstrass_neg (f,a,b) (SOME (p1',p2'))) [215]
          proof
            let x1 y1 be A;
            !x2 y2.
                weierstrass_curve (f,a,b) (SOME (x1,y1)) /\
                weierstrass_curve (f,a,b) (SOME (x2,y2))
                ==> weierstrass_neg (f,a,b)
                    (weierstrass_add (f,a,b) (SOME (x1,y1))
                    (SOME (x2,y2))) =
                    weierstrass_add (f,a,b)
                    (weierstrass_neg (f,a,b) (SOME (x1,y1)))
                    (weierstrass_neg (f,a,b) (SOME (x2,y2))) [216]
            proof
              let x2 y2 be A;
              ~(ring_neg f y2 = ring_0 f)
              ==> y1 = y2 /\ ~(y1 = ring_0 f)
              ==> x1 = x2
              ==> x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_neg (f,a,b)
                  (let m =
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
                       ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 in
                   SOME (x3,y3)) =
                  (let m =
                       ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f x2 2))
                       a)
                       (ring_mul f (ring_of_num f 2) (ring_neg f y2)) in
                   let x3 =
                       ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2) x2) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x2 x3))
                       (ring_neg f y2) in
                   SOME (x3,y3)) [217]
              proof
                assume ~(ring_neg f y2 = ring_0 f) [218];
                assume y1 = y2 /\ ~(y1 = ring_0 f) [219];
                assume x1 = x2 [220];
                !m' m x3' y3' x3 y3.
                    ring_sub f (ring_mul f m' (ring_sub f x2 x3')) y2 =
                    y3'
                    ==> ring_sub f (ring_pow f m' 2)
                        (ring_mul f (ring_of_num f 2) x2) =
                        x3'
                    ==> ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f x2 2))
                        a)
                        (ring_mul f (ring_of_num f 2) y2) =
                        m'
                    ==> ring_sub f (ring_mul f m (ring_sub f x2 x3))
                        (ring_neg f y2) =
                        y3
                    ==> ring_sub f (ring_pow f m 2)
                        (ring_mul f (ring_of_num f 2) x2) =
                        x3
                    ==> ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f x2 2))
                        a)
                        (ring_mul f (ring_of_num f 2) (ring_neg f y2)) =
                        m
                    ==> x2 IN ring_carrier f /\
                        y2 IN ring_carrier f /\
                        ring_pow f y2 2 =
                        ring_add f (ring_pow f x2 3)
                        (ring_add f (ring_mul f a x2) b)
                    ==> weierstrass_neg (f,a,b) (SOME (x3',y3')) =
                        SOME (x3,y3) [221]
                proof
                  let m' m x3' y3' x3 y3 be A;
                  assume ring_sub f (ring_mul f m' (ring_sub f x2 x3'))
                         y2 =
                         y3' [222];
                  assume ring_sub f (ring_pow f m' 2)
                         (ring_mul f (ring_of_num f 2) x2) =
                         x3' [223];
                  assume ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x2 2))
                         a)
                         (ring_mul f (ring_of_num f 2) y2) =
                         m' [224];
                  assume ring_sub f (ring_mul f m (ring_sub f x2 x3))
                         (ring_neg f y2) =
                         y3 [225];
                  assume ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) x2) =
                         x3 [226];
                  assume ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x2 2))
                         a)
                         (ring_mul f (ring_of_num f 2) (ring_neg f y2)) =
                         m [227];
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> y2 IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> weierstrass_neg (f,a,b) (SOME (x3',y3')) =
                      SOME (x3,y3) [228]
                  proof
                    assume ring_pow f y2 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [229];
                    assume y2 IN ring_carrier f [230];
                    assume x2 IN ring_carrier f [231];
                    ~(y1 = ring_0 f) ==> y1 = y2 ==> x3' = x3 [232]
                    proof
                      assume ~(y1 = ring_0 f) [233];
                      assume y1 = y2 [234];
                      ~(y1 = ring_0 f)
                      ==> ring_pow f y1 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> y1 IN ring_carrier f
                      ==> x1 IN ring_carrier f
                      ==> ring_sub f
                          (ring_mul f m' (ring_sub f x1 x3'))
                          y1 =
                          y3'
                      ==> ring_sub f (ring_pow f m' 2)
                          (ring_mul f (ring_of_num f 2) x1) =
                          x3'
                      ==> ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2) y1) =
                          m'
                      ==> ring_sub f (ring_mul f m (ring_sub f x1 x3))
                          (ring_neg f y1) =
                          y3
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_mul f (ring_of_num f 2) x1) =
                          x3
                      ==> ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2)
                          (ring_neg f y1)) =
                          m
                      ==> ~(ring_neg f y1 = ring_0 f)
                      ==> x3' = x3 [235]
                      proof
                        assume ~(y1 = ring_0 f) [236];
                        assume ring_pow f y1 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [237];
                        assume y1 IN ring_carrier f [238];
                        assume x1 IN ring_carrier f [239];
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f x1 x3'))
                               y1 =
                               y3' [240];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_mul f (ring_of_num f 2) x1) =
                               x3' [241];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x1 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y1) =
                               m' [242];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x1 x3))
                               (ring_neg f y1) =
                               y3 [243];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x1) =
                               x3 [244];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x1 2))
                               a)
                               (ring_mul f (ring_of_num f 2)
                               (ring_neg f y1)) =
                               m [245];
                        assume ~(ring_neg f y1 = ring_0 f) [246];
                        !z'''' z''' z'' z' z.
                            z'''' IN ring_carrier f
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
                            ==> ~num_divides (ring_char f) 12 [247]
                        proof
                          let z'''' z''' z'' z' z be A;
                          assume z'''' IN ring_carrier f [248];
                          assume z''' IN ring_carrier f [249];
                          assume z'' IN ring_carrier f [250];
                          assume z' IN ring_carrier f [251];
                          assume z IN ring_carrier f [252];
                          assume m IN ring_carrier f [253];
                          assume x3 IN ring_carrier f [254];
                          assume y3 IN ring_carrier f [255];
                          assume m' IN ring_carrier f [256];
                          assume x3' IN ring_carrier f [257];
                          assume y3' IN ring_carrier f [258];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,239,238,258,257,256,255,254,253,252,251,250,249,248;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,246,245,244,243,242,241,240,239,238,237,236,247;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,220,218,227,226,225,224,223,222,231,230,229,234,233,235;
                    x3' = x3 [259]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,220,219,218,227,226,225,224,223,222,231,230,229,232;
                    ~(y1 = ring_0 f)
                    ==> y1 = y2
                    ==> ring_neg f y3' = y3 [260]
                    proof
                      assume ~(y1 = ring_0 f) [261];
                      assume y1 = y2 [262];
                      ~(y1 = ring_0 f)
                      ==> ring_pow f y1 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> y1 IN ring_carrier f
                      ==> x1 IN ring_carrier f
                      ==> ring_sub f
                          (ring_mul f m' (ring_sub f x1 x3'))
                          y1 =
                          y3'
                      ==> ring_sub f (ring_pow f m' 2)
                          (ring_mul f (ring_of_num f 2) x1) =
                          x3'
                      ==> ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2) y1) =
                          m'
                      ==> ring_sub f (ring_mul f m (ring_sub f x1 x3))
                          (ring_neg f y1) =
                          y3
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_mul f (ring_of_num f 2) x1) =
                          x3
                      ==> ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2)
                          (ring_neg f y1)) =
                          m
                      ==> ~(ring_neg f y1 = ring_0 f)
                      ==> ring_neg f y3' = y3 [263]
                      proof
                        assume ~(y1 = ring_0 f) [264];
                        assume ring_pow f y1 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [265];
                        assume y1 IN ring_carrier f [266];
                        assume x1 IN ring_carrier f [267];
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f x1 x3'))
                               y1 =
                               y3' [268];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_mul f (ring_of_num f 2) x1) =
                               x3' [269];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x1 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y1) =
                               m' [270];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x1 x3))
                               (ring_neg f y1) =
                               y3 [271];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x1) =
                               x3 [272];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x1 2))
                               a)
                               (ring_mul f (ring_of_num f 2)
                               (ring_neg f y1)) =
                               m [273];
                        assume ~(ring_neg f y1 = ring_0 f) [274];
                        !z'''' z''' z'' z' z.
                            z'''' IN ring_carrier f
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
                            ==> ~num_divides (ring_char f) 12 [275]
                        proof
                          let z'''' z''' z'' z' z be A;
                          assume z'''' IN ring_carrier f [276];
                          assume z''' IN ring_carrier f [277];
                          assume z'' IN ring_carrier f [278];
                          assume z' IN ring_carrier f [279];
                          assume z IN ring_carrier f [280];
                          assume m IN ring_carrier f [281];
                          assume x3 IN ring_carrier f [282];
                          assume y3 IN ring_carrier f [283];
                          assume m' IN ring_carrier f [284];
                          assume x3' IN ring_carrier f [285];
                          assume y3' IN ring_carrier f [286];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,267,266,286,285,284,283,282,281,280,279,278,277,276;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,274,273,272,271,270,269,268,267,266,265,264,275;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,220,218,227,226,225,224,223,222,231,230,229,262,261,263;
                    ring_neg f y3' = y3 [287]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,220,219,218,227,226,225,224,223,222,231,230,229,260;
                    x3' = x3 /\ ring_neg f y3' = y3 [288]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,220,219,218,227,226,225,224,223,222,231,230,229,259,287;
                    SOME (x3',ring_neg f y3') = SOME (x3,y3) [289]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,220,219,218,227,226,225,224,223,222,231,230,229,288;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,220,219,218,227,226,225,224,223,222,231,230,229,289;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,220,219,218,227,226,225,224,223,222,228;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,220,219,218,221;
              ring_neg f y2 = ring_0 f
              ==> y1 = y2 /\ ~(y1 = ring_0 f)
              ==> x1 = x2
              ==> x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_neg (f,a,b)
                  (let m =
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
                       ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 in
                   SOME (x3,y3)) =
                  NONE [290]
              proof
                assume ring_neg f y2 = ring_0 f [291];
                assume y1 = y2 /\ ~(y1 = ring_0 f) [292];
                assume x1 = x2 [293];
                !m x3 y3.
                    ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 =
                    y3
                    ==> ring_sub f (ring_pow f m 2)
                        (ring_mul f (ring_of_num f 2) x2) =
                        x3
                    ==> ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f x2 2))
                        a)
                        (ring_mul f (ring_of_num f 2) y2) =
                        m
                    ==> x2 IN ring_carrier f /\
                        y2 IN ring_carrier f /\
                        ring_pow f y2 2 =
                        ring_add f (ring_pow f x2 3)
                        (ring_add f (ring_mul f a x2) b)
                    ==> weierstrass_neg (f,a,b) (SOME (x3,y3)) = NONE [294]
                proof
                  let m x3 y3 be A;
                  assume ring_sub f (ring_mul f m (ring_sub f x2 x3))
                         y2 =
                         y3 [295];
                  assume ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) x2) =
                         x3 [296];
                  assume ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x2 2))
                         a)
                         (ring_mul f (ring_of_num f 2) y2) =
                         m [297];
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> y2 IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> weierstrass_neg (f,a,b) (SOME (x3,y3)) = NONE [298]
                  proof
                    assume ring_pow f y2 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [299];
                    assume y2 IN ring_carrier f [300];
                    assume x2 IN ring_carrier f [301];
                    ~(y1 = ring_0 f) ==> y1 = y2 ==> F [302]
                    proof
                      assume ~(y1 = ring_0 f) [303];
                      assume y1 = y2 [304];
                      ~(y1 = ring_0 f)
                      ==> ring_pow f y1 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> y1 IN ring_carrier f
                      ==> x1 IN ring_carrier f
                      ==> ring_sub f (ring_mul f m (ring_sub f x1 x3))
                          y1 =
                          y3
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_mul f (ring_of_num f 2) x1) =
                          x3
                      ==> ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2) y1) =
                          m
                      ==> ring_neg f y1 = ring_0 f
                      ==> F [305]
                      proof
                        assume ~(y1 = ring_0 f) [306];
                        assume ring_pow f y1 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [307];
                        assume y1 IN ring_carrier f [308];
                        assume x1 IN ring_carrier f [309];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x1 x3))
                               y1 =
                               y3 [310];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x1) =
                               x3 [311];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x1 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y1) =
                               m [312];
                        assume ring_neg f y1 = ring_0 f [313];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,313,312,311,310,309,308,307,306;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,293,291,297,296,295,301,300,299,304,303,305;
                    F [314]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,293,292,291,297,296,295,301,300,299,302;
                    SOME (x3,ring_neg f y3) = NONE [315]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,293,292,291,297,296,295,301,300,299,314;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,293,292,291,297,296,295,301,300,299,315;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,293,292,291,297,296,295,298;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,293,292,291,294;
              ring_neg f y1 = ring_neg f y2 /\
              ~(ring_neg f y1 = ring_0 f)
              ==> ~(y1 = y2 /\ ~(y1 = ring_0 f))
              ==> x1 = x2
              ==> (x2 IN ring_carrier f /\
                   y1 IN ring_carrier f /\
                   ring_pow f y1 2 =
                   ring_add f (ring_pow f x2 3)
                   (ring_add f (ring_mul f a x2) b)) /\
                  x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_neg (f,a,b) NONE =
                  (let m =
                       ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f x2 2))
                       a)
                       (ring_mul f (ring_of_num f 2) (ring_neg f y2)) in
                   let x3 =
                       ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2) x2) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x2 x3))
                       (ring_neg f y2) in
                   SOME (x3,y3)) [316]
              proof
                assume ring_neg f y1 = ring_neg f y2 /\
                       ~(ring_neg f y1 = ring_0 f) [317];
                assume ~(y1 = y2 /\ ~(y1 = ring_0 f)) [318];
                assume x1 = x2 [319];
                !m x3 y3.
                    ring_sub f (ring_mul f m (ring_sub f x2 x3))
                    (ring_neg f y2) =
                    y3
                    ==> ring_sub f (ring_pow f m 2)
                        (ring_mul f (ring_of_num f 2) x2) =
                        x3
                    ==> ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f x2 2))
                        a)
                        (ring_mul f (ring_of_num f 2) (ring_neg f y2)) =
                        m
                    ==> (x2 IN ring_carrier f /\
                         y1 IN ring_carrier f /\
                         ring_pow f y1 2 =
                         ring_add f (ring_pow f x2 3)
                         (ring_add f (ring_mul f a x2) b)) /\
                        x2 IN ring_carrier f /\
                        y2 IN ring_carrier f /\
                        ring_pow f y2 2 =
                        ring_add f (ring_pow f x2 3)
                        (ring_add f (ring_mul f a x2) b)
                    ==> weierstrass_neg (f,a,b) NONE = SOME (x3,y3) [320]
                proof
                  let m x3 y3 be A;
                  assume ring_sub f (ring_mul f m (ring_sub f x2 x3))
                         (ring_neg f y2) =
                         y3 [321];
                  assume ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) x2) =
                         x3 [322];
                  assume ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x2 2))
                         a)
                         (ring_mul f (ring_of_num f 2) (ring_neg f y2)) =
                         m [323];
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> y2 IN ring_carrier f
                  ==> ring_pow f y1 2 =
                      ring_add f (ring_pow f x2 3)
                      (ring_add f (ring_mul f a x2) b)
                  ==> y1 IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> weierstrass_neg (f,a,b) NONE = SOME (x3,y3) [324]
                  proof
                    assume ring_pow f y2 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [325];
                    assume y2 IN ring_carrier f [326];
                    assume ring_pow f y1 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [327];
                    assume y1 IN ring_carrier f [328];
                    assume x2 IN ring_carrier f [329];
                    ~(ring_neg f y1 = ring_0 f)
                    ==> ring_neg f y1 = ring_neg f y2
                    ==> F [330]
                    proof
                      assume ~(ring_neg f y1 = ring_0 f) [331];
                      assume ring_neg f y1 = ring_neg f y2 [332];
                      ~(ring_neg f y1 = ring_0 f)
                      ==> ring_neg f y1 = ring_neg f y2
                      ==> ring_pow f y2 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> y2 IN ring_carrier f
                      ==> ring_pow f y1 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> y1 IN ring_carrier f
                      ==> x1 IN ring_carrier f
                      ==> ring_sub f (ring_mul f m (ring_sub f x1 x3))
                          (ring_neg f y2) =
                          y3
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_mul f (ring_of_num f 2) x1) =
                          x3
                      ==> ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2)
                          (ring_neg f y2)) =
                          m
                      ==> F [333]
                      proof
                        assume ~(ring_neg f y1 = ring_0 f) [334];
                        assume ring_neg f y1 = ring_neg f y2 [335];
                        assume ring_pow f y2 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [336];
                        assume y2 IN ring_carrier f [337];
                        assume ring_pow f y1 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [338];
                        assume y1 IN ring_carrier f [339];
                        assume x1 IN ring_carrier f [340];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x1 x3))
                               (ring_neg f y2) =
                               y3 [341];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x1) =
                               x3 [342];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x1 2))
                               a)
                               (ring_mul f (ring_of_num f 2)
                               (ring_neg f y2)) =
                               m [343];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,318,343,342,341,340,339,338,337,336,335,334;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,319,318,323,322,321,329,328,327,326,325,332,331,333;
                    F [344]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,319,318,317,323,322,321,329,328,327,326,325,330;
                    NONE = SOME (x3,y3) [345]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,319,318,317,323,322,321,329,328,327,326,325,344;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,319,318,317,323,322,321,329,328,327,326,325,345;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,319,318,317,323,322,321,324;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,319,318,317,320;
              ~(ring_neg f y1 = ring_neg f y2 /\
                ~(ring_neg f y1 = ring_0 f))
              ==> ~(y1 = y2 /\ ~(y1 = ring_0 f))
              ==> x1 = x2
              ==> (x2 IN ring_carrier f /\
                   y1 IN ring_carrier f /\
                   ring_pow f y1 2 =
                   ring_add f (ring_pow f x2 3)
                   (ring_add f (ring_mul f a x2) b)) /\
                  x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_neg (f,a,b) NONE = NONE [346]
              proof
                assume ~(ring_neg f y1 = ring_neg f y2 /\
                         ~(ring_neg f y1 = ring_0 f)) [347];
                assume ~(y1 = y2 /\ ~(y1 = ring_0 f)) [348];
                assume x1 = x2 [349];
                ring_pow f y2 2 =
                ring_add f (ring_pow f x2 3)
                (ring_add f (ring_mul f a x2) b)
                ==> y2 IN ring_carrier f
                ==> ring_pow f y1 2 =
                    ring_add f (ring_pow f x2 3)
                    (ring_add f (ring_mul f a x2) b)
                ==> y1 IN ring_carrier f
                ==> x2 IN ring_carrier f
                ==> weierstrass_neg (f,a,b) NONE = NONE [350]
                proof
                  assume ring_pow f y2 2 =
                         ring_add f (ring_pow f x2 3)
                         (ring_add f (ring_mul f a x2) b) [351];
                  assume y2 IN ring_carrier f [352];
                  assume ring_pow f y1 2 =
                         ring_add f (ring_pow f x2 3)
                         (ring_add f (ring_mul f a x2) b) [353];
                  assume y1 IN ring_carrier f [354];
                  assume x2 IN ring_carrier f [355];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,349,348,347,355,354,353,352,351;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,349,348,347,350;
              ~(x1 = x2)
              ==> (x1 IN ring_carrier f /\
                   y1 IN ring_carrier f /\
                   ring_pow f y1 2 =
                   ring_add f (ring_pow f x1 3)
                   (ring_add f (ring_mul f a x1) b)) /\
                  x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_neg (f,a,b)
                  (let m =
                       ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
                   let x3 =
                       ring_sub f (ring_pow f m 2) (ring_add f x1 x2) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
                   SOME (x3,y3)) =
                  (let m =
                       ring_div f
                       (ring_sub f (ring_neg f y2) (ring_neg f y1))
                       (ring_sub f x2 x1) in
                   let x3 =
                       ring_sub f (ring_pow f m 2) (ring_add f x1 x2) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x1 x3))
                       (ring_neg f y1) in
                   SOME (x3,y3)) [356]
              proof
                assume ~(x1 = x2) [357];
                !m' m x3' y3' x3 y3.
                    ring_sub f (ring_mul f m' (ring_sub f x1 x3')) y1 =
                    y3'
                    ==> ring_sub f (ring_pow f m' 2) (ring_add f x1 x2) =
                        x3'
                    ==> ring_div f (ring_sub f y2 y1)
                        (ring_sub f x2 x1) =
                        m'
                    ==> ring_sub f (ring_mul f m (ring_sub f x1 x3))
                        (ring_neg f y1) =
                        y3
                    ==> ring_sub f (ring_pow f m 2) (ring_add f x1 x2) =
                        x3
                    ==> ring_div f
                        (ring_sub f (ring_neg f y2) (ring_neg f y1))
                        (ring_sub f x2 x1) =
                        m
                    ==> (x1 IN ring_carrier f /\
                         y1 IN ring_carrier f /\
                         ring_pow f y1 2 =
                         ring_add f (ring_pow f x1 3)
                         (ring_add f (ring_mul f a x1) b)) /\
                        x2 IN ring_carrier f /\
                        y2 IN ring_carrier f /\
                        ring_pow f y2 2 =
                        ring_add f (ring_pow f x2 3)
                        (ring_add f (ring_mul f a x2) b)
                    ==> weierstrass_neg (f,a,b) (SOME (x3',y3')) =
                        SOME (x3,y3) [358]
                proof
                  let m' m x3' y3' x3 y3 be A;
                  assume ring_sub f (ring_mul f m' (ring_sub f x1 x3'))
                         y1 =
                         y3' [359];
                  assume ring_sub f (ring_pow f m' 2)
                         (ring_add f x1 x2) =
                         x3' [360];
                  assume ring_div f (ring_sub f y2 y1)
                         (ring_sub f x2 x1) =
                         m' [361];
                  assume ring_sub f (ring_mul f m (ring_sub f x1 x3))
                         (ring_neg f y1) =
                         y3 [362];
                  assume ring_sub f (ring_pow f m 2) (ring_add f x1 x2) =
                         x3 [363];
                  assume ring_div f
                         (ring_sub f (ring_neg f y2) (ring_neg f y1))
                         (ring_sub f x2 x1) =
                         m [364];
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> y2 IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> ring_pow f y1 2 =
                      ring_add f (ring_pow f x1 3)
                      (ring_add f (ring_mul f a x1) b)
                  ==> y1 IN ring_carrier f
                  ==> x1 IN ring_carrier f
                  ==> weierstrass_neg (f,a,b) (SOME (x3',y3')) =
                      SOME (x3,y3) [365]
                  proof
                    assume ring_pow f y2 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [366];
                    assume y2 IN ring_carrier f [367];
                    assume x2 IN ring_carrier f [368];
                    assume ring_pow f y1 2 =
                           ring_add f (ring_pow f x1 3)
                           (ring_add f (ring_mul f a x1) b) [369];
                    assume y1 IN ring_carrier f [370];
                    assume x1 IN ring_carrier f [371];
                    x3' = x3 [372]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,357,364,363,362,361,360,359,371,370,369,368,367,366;
                    ring_neg f y3' = y3 [373]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,357,364,363,362,361,360,359,371,370,369,368,367,366;
                    x3' = x3 /\ ring_neg f y3' = y3 [374]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,357,364,363,362,361,360,359,371,370,369,368,367,366,372,373;
                    SOME (x3',ring_neg f y3') = SOME (x3,y3) [375]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,357,364,363,362,361,360,359,371,370,369,368,367,366,374;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,357,364,363,362,361,360,359,371,370,369,368,367,366,375;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,357,364,363,362,361,360,359,365;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,357,358;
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
              ==> weierstrass_neg (f,a,b)
                  (if x1 = x2
                   then if y1 = y2 /\ ~(y1 = ring_0 f)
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
                                 ring_sub f
                                 (ring_mul f m (ring_sub f x1 x3))
                                 y1 in
                             SOME (x3,y3)
                        else NONE
                   else let m =
                            ring_div f (ring_sub f y2 y1)
                            (ring_sub f x2 x1) in
                        let x3 =
                            ring_sub f (ring_pow f m 2)
                            (ring_add f x1 x2) in
                        let y3 =
                            ring_sub f
                            (ring_mul f m (ring_sub f x1 x3))
                            y1 in
                        SOME (x3,y3)) =
                  (if x1 = x2
                   then if ring_neg f y1 = ring_neg f y2 /\
                           ~(ring_neg f y1 = ring_0 f)
                        then let m =
                                 ring_div f
                                 (ring_add f
                                  (ring_mul f (ring_of_num f 3)
                                  (ring_pow f x1 2))
                                 a)
                                 (ring_mul f (ring_of_num f 2)
                                 (ring_neg f y1)) in
                             let x3 =
                                 ring_sub f (ring_pow f m 2)
                                 (ring_mul f (ring_of_num f 2) x1) in
                             let y3 =
                                 ring_sub f
                                 (ring_mul f m (ring_sub f x1 x3))
                                 (ring_neg f y1) in
                             SOME (x3,y3)
                        else NONE
                   else let m =
                            ring_div f
                            (ring_sub f (ring_neg f y2)
                            (ring_neg f y1))
                            (ring_sub f x2 x1) in
                        let x3 =
                            ring_sub f (ring_pow f m 2)
                            (ring_add f x1 x2) in
                        let y3 =
                            ring_sub f
                            (ring_mul f m (ring_sub f x1 x3))
                            (ring_neg f y1) in
                        SOME (x3,y3)) [376]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 5 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,5,4,11,10,9,217,290,316,346,356;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,376;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRY (MAP_EVERY X_GEN_TAC [parse_term "x2:A"; parse_term "y2:A"])),6,5,4,11,10,9,216;
          !p1 p2 p1' p2'.
              weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
              weierstrass_curve (f,a,b) (SOME (p1',p2'))
              ==> weierstrass_neg (f,a,b)
                  (weierstrass_add (f,a,b) (SOME (p1,p2))
                  (SOME (p1',p2'))) =
                  weierstrass_add (f,a,b)
                  (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                  (weierstrass_neg (f,a,b) (SOME (p1',p2'))) [377]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x1:A"; parse_term "y1:A"]),6,5,4,11,10,9,215;
          !x1 y1 p1' p2'.
              weierstrass_curve (f,a,b) (SOME (x1,y1)) /\
              weierstrass_curve (f,a,b) (SOME (p1',p2'))
              ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                  (weierstrass_add (f,a,b) (SOME (x1,y1))
                  (SOME (p1',p2'))) =
                  weierstrass_add (f,a,b)
                  (weierstrass_add (f,a,b) (SOME (x1,y1))
                  (SOME (x1,y1)))
                  (SOME (p1',p2')) [378]
          proof
            let x1 y1 be A;
            !x2 y2.
                weierstrass_curve (f,a,b) (SOME (x1,y1)) /\
                weierstrass_curve (f,a,b) (SOME (x2,y2))
                ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                    (weierstrass_add (f,a,b) (SOME (x1,y1))
                    (SOME (x2,y2))) =
                    weierstrass_add (f,a,b)
                    (weierstrass_add (f,a,b) (SOME (x1,y1))
                    (SOME (x1,y1)))
                    (SOME (x2,y2)) [379]
            proof
              let x2 y2 be A;
              y1 = y2 /\ ~(y1 = ring_0 f)
              ==> x1 = x2
              ==> x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_add (f,a,b) (SOME (x2,y2))
                  (let m =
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
                       ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 in
                   SOME (x3,y3)) =
                  weierstrass_add (f,a,b)
                  (let m =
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
                       ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 in
                   SOME (x3,y3))
                  (SOME (x2,y2)) [380]
              proof
                assume y1 = y2 /\ ~(y1 = ring_0 f) [381];
                assume x1 = x2 [382];
                !m x3 y3.
                    ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 =
                    y3
                    ==> ring_sub f (ring_pow f m 2)
                        (ring_mul f (ring_of_num f 2) x2) =
                        x3
                    ==> ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f x2 2))
                        a)
                        (ring_mul f (ring_of_num f 2) y2) =
                        m
                    ==> x2 IN ring_carrier f /\
                        y2 IN ring_carrier f /\
                        ring_pow f y2 2 =
                        ring_add f (ring_pow f x2 3)
                        (ring_add f (ring_mul f a x2) b)
                    ==> weierstrass_add (f,a,b) (SOME (x2,y2))
                        (SOME (x3,y3)) =
                        weierstrass_add (f,a,b) (SOME (x3,y3))
                        (SOME (x2,y2)) [383]
                proof
                  let m x3 y3 be A;
                  assume ring_sub f (ring_mul f m (ring_sub f x2 x3))
                         y2 =
                         y3 [384];
                  assume ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) x2) =
                         x3 [385];
                  assume ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x2 2))
                         a)
                         (ring_mul f (ring_of_num f 2) y2) =
                         m [386];
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> y2 IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> weierstrass_add (f,a,b) (SOME (x2,y2))
                      (SOME (x3,y3)) =
                      weierstrass_add (f,a,b) (SOME (x3,y3))
                      (SOME (x2,y2)) [387]
                  proof
                    assume ring_pow f y2 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [388];
                    assume y2 IN ring_carrier f [389];
                    assume x2 IN ring_carrier f [390];
                    ~(y3 = ring_0 f)
                    ==> y2 = y3 /\ ~(y2 = ring_0 f)
                    ==> x2 = x3
                    ==> (let m = m in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_mul f (ring_of_num f 2) x3) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3 x3'))
                             y3 in
                         SOME (x3',y3)) =
                        (let m =
                             ring_div f
                             (ring_add f
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x3 2))
                             a)
                             (ring_mul f (ring_of_num f 2) y3) in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_mul f (ring_of_num f 2) x3) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3 x3'))
                             y3 in
                         SOME (x3',y3)) [391]
                    proof
                      assume ~(y3 = ring_0 f) [392];
                      assume y2 = y3 /\ ~(y2 = ring_0 f) [393];
                      assume x2 = x3 [394];
                      !m' x3'' y3'' x3' y3'.
                          ring_sub f
                          (ring_mul f m (ring_sub f x3 x3''))
                          y3 =
                          y3''
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x3) =
                              x3''
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x3 x3'))
                              y3 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x3) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x3 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m'
                          ==> SOME (x3'',y3'') = SOME (x3',y3') [395]
                      proof
                        let m' x3'' y3'' x3' y3' be A;
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x3 x3''))
                               y3 =
                               y3'' [396];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x3) =
                               x3'' [397];
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f x3 x3'))
                               y3 =
                               y3' [398];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_mul f (ring_of_num f 2) x3) =
                               x3' [399];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x3 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y3) =
                               m' [400];
                        ~(y1 = ring_0 f)
                        ==> y1 = y2
                        ==> ~(y2 = ring_0 f)
                        ==> y2 = y3
                        ==> x3'' = x3' [401]
                        proof
                          assume ~(y1 = ring_0 f) [402];
                          assume y1 = y2 [403];
                          assume ~(y2 = ring_0 f) [404];
                          assume y2 = y3 [405];
                          ~(y1 = ring_0 f)
                          ==> ~(y1 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3''))
                              y1 =
                              y3''
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3''
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x3'))
                              y1 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m'
                          ==> ~(y1 = ring_0 f)
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x1))
                              y1 =
                              y1
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x1
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> x3'' = x3' [406]
                          proof
                            assume ~(y1 = ring_0 f) [407];
                            assume ~(y1 = ring_0 f) [408];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3''))
                                   y1 =
                                   y3'' [409];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3'' [410];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x3'))
                                   y1 =
                                   y3' [411];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3' [412];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m' [413];
                            assume ~(y1 = ring_0 f) [414];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [415];
                            assume y1 IN ring_carrier f [416];
                            assume x1 IN ring_carrier f [417];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x1))
                                   y1 =
                                   y1 [418];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x1 [419];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [420];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,420,419,418,417,416,415,414,413,412,411,410,409,414,414;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,382,386,385,384,390,389,388,394,392,400,399,398,397,396,405,404,403,402,406;
                        x3'' = x3' [421]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,382,381,386,385,384,390,389,388,394,393,392,400,399,398,397,396,401;
                        ~(y1 = ring_0 f)
                        ==> y1 = y2
                        ==> ~(y2 = ring_0 f)
                        ==> y2 = y3
                        ==> y3'' = y3' [422]
                        proof
                          assume ~(y1 = ring_0 f) [423];
                          assume y1 = y2 [424];
                          assume ~(y2 = ring_0 f) [425];
                          assume y2 = y3 [426];
                          ~(y1 = ring_0 f)
                          ==> ~(y1 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3''))
                              y1 =
                              y3''
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3''
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x3'))
                              y1 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m'
                          ==> ~(y1 = ring_0 f)
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x1))
                              y1 =
                              y1
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x1
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> y3'' = y3' [427]
                          proof
                            assume ~(y1 = ring_0 f) [428];
                            assume ~(y1 = ring_0 f) [429];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3''))
                                   y1 =
                                   y3'' [430];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3'' [431];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x3'))
                                   y1 =
                                   y3' [432];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3' [433];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m' [434];
                            assume ~(y1 = ring_0 f) [435];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [436];
                            assume y1 IN ring_carrier f [437];
                            assume x1 IN ring_carrier f [438];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x1))
                                   y1 =
                                   y1 [439];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x1 [440];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [441];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,441,440,439,438,437,436,435,434,433,432,431,430,435,435;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,382,386,385,384,390,389,388,394,392,400,399,398,397,396,426,425,424,423,427;
                        y3'' = y3' [442]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,382,381,386,385,384,390,389,388,394,393,392,400,399,398,397,396,422;
                        x3'' = x3' /\ y3'' = y3' [443]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,382,381,386,385,384,390,389,388,394,393,392,400,399,398,397,396,421,442;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,382,381,386,385,384,390,389,388,394,393,392,400,399,398,397,396,443;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,382,381,386,385,384,390,389,388,394,393,392,395;
                    y3 = ring_0 f
                    ==> y2 = y3 /\ ~(y2 = ring_0 f)
                    ==> x2 = x3
                    ==> (let m = m in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_mul f (ring_of_num f 2) x3) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3 x3'))
                             (ring_0 f) in
                         SOME (x3',y3)) =
                        NONE [444]
                    proof
                      assume y3 = ring_0 f [445];
                      assume y2 = y3 /\ ~(y2 = ring_0 f) [446];
                      assume x2 = x3 [447];
                      !x3' y3'.
                          ring_sub f (ring_mul f m (ring_sub f x3 x3'))
                          (ring_0 f) =
                          y3'
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x3) =
                              x3'
                          ==> SOME (x3',y3') = NONE [448]
                      proof
                        let x3' y3' be A;
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x3 x3'))
                               (ring_0 f) =
                               y3' [449];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x3) =
                               x3' [450];
                        ~(y1 = ring_0 f)
                        ==> y1 = y2
                        ==> ~(y2 = ring_0 f)
                        ==> y2 = y3
                        ==> F [451]
                        proof
                          assume ~(y1 = ring_0 f) [452];
                          assume y1 = y2 [453];
                          assume ~(y2 = ring_0 f) [454];
                          assume y2 = y3 [455];
                          ~(y1 = ring_0 f)
                          ==> ~(y1 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3'))
                              (ring_0 f) =
                              y3'
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3'
                          ==> y1 = ring_0 f
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x1))
                              y1 =
                              y1
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x1
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> F [456]
                          proof
                            assume ~(y1 = ring_0 f) [457];
                            assume ~(y1 = ring_0 f) [458];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3'))
                                   (ring_0 f) =
                                   y3' [459];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3' [460];
                            assume y1 = ring_0 f [461];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [462];
                            assume y1 IN ring_carrier f [463];
                            assume x1 IN ring_carrier f [464];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x1))
                                   y1 =
                                   y1 [465];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x1 [466];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [467];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,467,466,465,464,463,462,461,460,459,458,458;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,382,386,385,384,390,389,388,447,445,450,449,455,454,453,452,456;
                        F [468]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,382,381,386,385,384,390,389,388,447,446,445,450,449,451;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,382,381,386,385,384,390,389,388,447,446,445,450,449,468;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,382,381,386,385,384,390,389,388,447,446,445,448;
                    y3 = y2 /\ ~(y3 = ring_0 f)
                    ==> ~(y2 = y3 /\ ~(y2 = ring_0 f))
                    ==> x2 = x3
                    ==> NONE =
                        (let m =
                             ring_div f
                             (ring_add f
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x3 2))
                             a)
                             (ring_mul f (ring_of_num f 2) y2) in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_mul f (ring_of_num f 2) x3) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3 x3'))
                             y2 in
                         SOME (x3',y3)) [469]
                    proof
                      assume y3 = y2 /\ ~(y3 = ring_0 f) [470];
                      assume ~(y2 = y3 /\ ~(y2 = ring_0 f)) [471];
                      assume x2 = x3 [472];
                      !m' x3' y3'.
                          ring_sub f
                          (ring_mul f m' (ring_sub f x3 x3'))
                          y2 =
                          y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x3) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x3 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y2) =
                              m'
                          ==> NONE = SOME (x3',y3') [473]
                      proof
                        let m' x3' y3' be A;
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f x3 x3'))
                               y2 =
                               y3' [474];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_mul f (ring_of_num f 2) x3) =
                               x3' [475];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x3 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y2) =
                               m' [476];
                        ~(y1 = ring_0 f)
                        ==> y1 = y2
                        ==> ~(y3 = ring_0 f)
                        ==> y3 = y2
                        ==> F [477]
                        proof
                          assume ~(y1 = ring_0 f) [478];
                          assume y1 = y2 [479];
                          assume ~(y3 = ring_0 f) [480];
                          assume y3 = y2 [481];
                          ~(y3 = ring_0 f)
                          ==> ~(y3 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x3'))
                              y3 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m'
                          ==> ~(y3 = y3 /\ ~(y3 = ring_0 f))
                          ==> ring_pow f y3 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y3 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x1))
                              y3 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x1
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m
                          ==> F [482]
                          proof
                            assume ~(y3 = ring_0 f) [483];
                            assume ~(y3 = ring_0 f) [484];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x3'))
                                   y3 =
                                   y3' [485];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3' [486];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) =
                                   m' [487];
                            assume ~(y3 = y3 /\ ~(y3 = ring_0 f)) [488];
                            assume ring_pow f y3 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [489];
                            assume y3 IN ring_carrier f [490];
                            assume x1 IN ring_carrier f [491];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x1))
                                   y3 =
                                   y3 [492];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x1 [493];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) =
                                   m [494];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,494,493,492,491,490,489,488,487,486,485,484,484;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,382,386,385,384,390,389,388,472,471,476,475,474,481,480,479,478,482;
                        F [495]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,382,381,386,385,384,390,389,388,472,471,470,476,475,474,477;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,382,381,386,385,384,390,389,388,472,471,470,476,475,474,495;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,382,381,386,385,384,390,389,388,472,471,470,473;
                    ~(x2 = x3)
                    ==> (let m =
                             ring_div f (ring_sub f y3 y2)
                             (ring_sub f x3 x2) in
                         let x3 =
                             ring_sub f (ring_pow f m 2)
                             (ring_add f x2 x3) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x2 x3))
                             y2 in
                         SOME (x3,y3)) =
                        (let m =
                             ring_div f (ring_sub f y2 y3)
                             (ring_sub f x2 x3) in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_add f x3 x2) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3 x3'))
                             y3 in
                         SOME (x3',y3)) [496]
                    proof
                      assume ~(x2 = x3) [497];
                      !m'' m' x3'' y3'' x3' y3'.
                          ring_sub f
                          (ring_mul f m'' (ring_sub f x2 x3''))
                          y2 =
                          y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_add f x2 x3) =
                              x3''
                          ==> ring_div f (ring_sub f y3 y2)
                              (ring_sub f x3 x2) =
                              m''
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x3 x3'))
                              y3 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f x3 x2) =
                              x3'
                          ==> ring_div f (ring_sub f y2 y3)
                              (ring_sub f x2 x3) =
                              m'
                          ==> SOME (x3'',y3'') = SOME (x3',y3') [498]
                      proof
                        let m'' m' x3'' y3'' x3' y3' be A;
                        assume ring_sub f
                               (ring_mul f m'' (ring_sub f x2 x3''))
                               y2 =
                               y3'' [499];
                        assume ring_sub f (ring_pow f m'' 2)
                               (ring_add f x2 x3) =
                               x3'' [500];
                        assume ring_div f (ring_sub f y3 y2)
                               (ring_sub f x3 x2) =
                               m'' [501];
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f x3 x3'))
                               y3 =
                               y3' [502];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_add f x3 x2) =
                               x3' [503];
                        assume ring_div f (ring_sub f y2 y3)
                               (ring_sub f x2 x3) =
                               m' [504];
                        ~(y1 = ring_0 f) ==> y1 = y2 ==> x3'' = x3' [505]
                        proof
                          assume ~(y1 = ring_0 f) [506];
                          assume y1 = y2 [507];
                          ~(y1 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m'' (ring_sub f x1 x3''))
                              y1 =
                              y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_add f x1 x3) =
                              x3''
                          ==> ring_div f (ring_sub f y3 y1)
                              (ring_sub f x3 x1) =
                              m''
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x3 x3'))
                              y3 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f x3 x1) =
                              x3'
                          ==> ring_div f (ring_sub f y1 y3)
                              (ring_sub f x1 x3) =
                              m'
                          ==> ~(x1 = x3)
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> x3'' = x3' [508]
                          proof
                            assume ~(y1 = ring_0 f) [509];
                            assume ring_sub f
                                   (ring_mul f m''
                                   (ring_sub f x1 x3''))
                                   y1 =
                                   y3'' [510];
                            assume ring_sub f (ring_pow f m'' 2)
                                   (ring_add f x1 x3) =
                                   x3'' [511];
                            assume ring_div f (ring_sub f y3 y1)
                                   (ring_sub f x3 x1) =
                                   m'' [512];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x3 x3'))
                                   y3 =
                                   y3' [513];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_add f x3 x1) =
                                   x3' [514];
                            assume ring_div f (ring_sub f y1 y3)
                                   (ring_sub f x1 x3) =
                                   m' [515];
                            assume ~(x1 = x3) [516];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [517];
                            assume y1 IN ring_carrier f [518];
                            assume x1 IN ring_carrier f [519];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3))
                                   y1 =
                                   y3 [520];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3 [521];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [522];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,522,521,520,519,518,517,516,515,514,513,512,511,510,509;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,382,386,385,384,390,389,388,497,504,503,502,501,500,499,507,506,508;
                        x3'' = x3' [523]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,382,381,386,385,384,390,389,388,497,504,503,502,501,500,499,505;
                        ~(y1 = ring_0 f) ==> y1 = y2 ==> y3'' = y3' [524]
                        proof
                          assume ~(y1 = ring_0 f) [525];
                          assume y1 = y2 [526];
                          ~(y1 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m'' (ring_sub f x1 x3''))
                              y1 =
                              y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_add f x1 x3) =
                              x3''
                          ==> ring_div f (ring_sub f y3 y1)
                              (ring_sub f x3 x1) =
                              m''
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x3 x3'))
                              y3 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f x3 x1) =
                              x3'
                          ==> ring_div f (ring_sub f y1 y3)
                              (ring_sub f x1 x3) =
                              m'
                          ==> ~(x1 = x3)
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> y3'' = y3' [527]
                          proof
                            assume ~(y1 = ring_0 f) [528];
                            assume ring_sub f
                                   (ring_mul f m''
                                   (ring_sub f x1 x3''))
                                   y1 =
                                   y3'' [529];
                            assume ring_sub f (ring_pow f m'' 2)
                                   (ring_add f x1 x3) =
                                   x3'' [530];
                            assume ring_div f (ring_sub f y3 y1)
                                   (ring_sub f x3 x1) =
                                   m'' [531];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x3 x3'))
                                   y3 =
                                   y3' [532];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_add f x3 x1) =
                                   x3' [533];
                            assume ring_div f (ring_sub f y1 y3)
                                   (ring_sub f x1 x3) =
                                   m' [534];
                            assume ~(x1 = x3) [535];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [536];
                            assume y1 IN ring_carrier f [537];
                            assume x1 IN ring_carrier f [538];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3))
                                   y1 =
                                   y3 [539];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3 [540];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [541];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,541,540,539,538,537,536,535,534,533,532,531,530,529,528;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,382,386,385,384,390,389,388,497,504,503,502,501,500,499,526,525,527;
                        y3'' = y3' [542]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,382,381,386,385,384,390,389,388,497,504,503,502,501,500,499,524;
                        x3'' = x3' /\ y3'' = y3' [543]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,382,381,386,385,384,390,389,388,497,504,503,502,501,500,499,523,542;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,382,381,386,385,384,390,389,388,497,504,503,502,501,500,499,543;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,382,381,386,385,384,390,389,388,497,498;
                    (if x2 = x3
                     then if y2 = y3 /\ ~(y2 = ring_0 f)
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
                                   ring_sub f
                                   (ring_mul f m (ring_sub f x2 x3))
                                   y2 in
                               SOME (x3,y3)
                          else NONE
                     else let m =
                              ring_div f (ring_sub f y3 y2)
                              (ring_sub f x3 x2) in
                          let x3 =
                              ring_sub f (ring_pow f m 2)
                              (ring_add f x2 x3) in
                          let y3 =
                              ring_sub f
                              (ring_mul f m (ring_sub f x2 x3))
                              y2 in
                          SOME (x3,y3)) =
                    (if x3 = x2
                     then if y3 = y2 /\ ~(y3 = ring_0 f)
                          then let m =
                                   ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x3 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) in
                               let x3' =
                                   ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x3) in
                               let y3 =
                                   ring_sub f
                                   (ring_mul f m (ring_sub f x3 x3'))
                                   y3 in
                               SOME (x3',y3)
                          else NONE
                     else let m =
                              ring_div f (ring_sub f y2 y3)
                              (ring_sub f x2 x3) in
                          let x3' =
                              ring_sub f (ring_pow f m 2)
                              (ring_add f x3 x2) in
                          let y3 =
                              ring_sub f
                              (ring_mul f m (ring_sub f x3 x3'))
                              y3 in
                          SOME (x3',y3)) [544]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,5,4,11,10,9,382,381,386,385,384,390,389,388,391,444,469,496;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,382,381,386,385,384,390,389,388,544;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,382,381,386,385,384,387;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,382,381,383;
              ~(y1 = ring_0 f)
              ==> ~(y1 = y2 /\ ~(y1 = ring_0 f))
              ==> x1 = x2
              ==> (x2 IN ring_carrier f /\
                   y1 IN ring_carrier f /\
                   ring_pow f y1 2 =
                   ring_add f (ring_pow f x2 3)
                   (ring_add f (ring_mul f a x2) b)) /\
                  x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_add (f,a,b) (SOME (x2,y1)) NONE =
                  weierstrass_add (f,a,b)
                  (let m =
                       ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f x2 2))
                       a)
                       (ring_mul f (ring_of_num f 2) y1) in
                   let x3 =
                       ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2) x2) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x2 x3)) y1 in
                   SOME (x3,y3))
                  (SOME (x2,y2)) [545]
              proof
                assume ~(y1 = ring_0 f) [546];
                assume ~(y1 = y2 /\ ~(y1 = ring_0 f)) [547];
                assume x1 = x2 [548];
                !m x3 y3.
                    ring_sub f (ring_mul f m (ring_sub f x2 x3)) y1 =
                    y3
                    ==> ring_sub f (ring_pow f m 2)
                        (ring_mul f (ring_of_num f 2) x2) =
                        x3
                    ==> ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f x2 2))
                        a)
                        (ring_mul f (ring_of_num f 2) y1) =
                        m
                    ==> (x2 IN ring_carrier f /\
                         y1 IN ring_carrier f /\
                         ring_pow f y1 2 =
                         ring_add f (ring_pow f x2 3)
                         (ring_add f (ring_mul f a x2) b)) /\
                        x2 IN ring_carrier f /\
                        y2 IN ring_carrier f /\
                        ring_pow f y2 2 =
                        ring_add f (ring_pow f x2 3)
                        (ring_add f (ring_mul f a x2) b)
                    ==> weierstrass_add (f,a,b) (SOME (x2,y1)) NONE =
                        weierstrass_add (f,a,b) (SOME (x3,y3))
                        (SOME (x2,y2)) [549]
                proof
                  let m x3 y3 be A;
                  assume ring_sub f (ring_mul f m (ring_sub f x2 x3))
                         y1 =
                         y3 [550];
                  assume ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) x2) =
                         x3 [551];
                  assume ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x2 2))
                         a)
                         (ring_mul f (ring_of_num f 2) y1) =
                         m [552];
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> y2 IN ring_carrier f
                  ==> ring_pow f y1 2 =
                      ring_add f (ring_pow f x2 3)
                      (ring_add f (ring_mul f a x2) b)
                  ==> y1 IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> weierstrass_add (f,a,b) (SOME (x2,y1)) NONE =
                      weierstrass_add (f,a,b) (SOME (x3,y3))
                      (SOME (x2,y2)) [553]
                  proof
                    assume ring_pow f y2 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [554];
                    assume y2 IN ring_carrier f [555];
                    assume ring_pow f y1 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [556];
                    assume y1 IN ring_carrier f [557];
                    assume x2 IN ring_carrier f [558];
                    y3 = y2 /\ ~(y3 = ring_0 f)
                    ==> x3 = x2
                    ==> SOME (x2,y1) =
                        (let m =
                             ring_div f
                             (ring_add f
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x2 2))
                             a)
                             (ring_mul f (ring_of_num f 2) y2) in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_mul f (ring_of_num f 2) x2) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x2 x3'))
                             y2 in
                         SOME (x3',y3)) [559]
                    proof
                      assume y3 = y2 /\ ~(y3 = ring_0 f) [560];
                      assume x3 = x2 [561];
                      !m' x3' y3'.
                          ring_sub f
                          (ring_mul f m' (ring_sub f x2 x3'))
                          y2 =
                          y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x2) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x2 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y2) =
                              m'
                          ==> SOME (x2,y1) = SOME (x3',y3') [562]
                      proof
                        let m' x3' y3' be A;
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f x2 x3'))
                               y2 =
                               y3' [563];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_mul f (ring_of_num f 2) x2) =
                               x3' [564];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x2 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y2) =
                               m' [565];
                        ~(y3 = ring_0 f) ==> y3 = y2 ==> x2 = x3' [566]
                        proof
                          assume ~(y3 = ring_0 f) [567];
                          assume y3 = y2 [568];
                          ~(y3 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x3'))
                              y3 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m'
                          ==> ring_pow f y3 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y3 IN ring_carrier f
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x1))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x1
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> ~(y1 = ring_0 f)
                          ==> ~(y1 = y3 /\ ~(y1 = ring_0 f))
                          ==> x1 = x3' [569]
                          proof
                            assume ~(y3 = ring_0 f) [570];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x3'))
                                   y3 =
                                   y3' [571];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3' [572];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) =
                                   m' [573];
                            assume ring_pow f y3 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [574];
                            assume y3 IN ring_carrier f [575];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [576];
                            assume y1 IN ring_carrier f [577];
                            assume x1 IN ring_carrier f [578];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x1))
                                   y1 =
                                   y3 [579];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x1 [580];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [581];
                            assume ~(y1 = ring_0 f) [582];
                            assume ~(y1 = y3 /\ ~(y1 = ring_0 f)) [583];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,583,582,581,580,579,578,577,576,575,574,573,572,571,570;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,561,565,564,563,568,567,569;
                        x2 = x3' [584]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,561,560,565,564,563,566;
                        ~(y3 = ring_0 f) ==> y3 = y2 ==> y1 = y3' [585]
                        proof
                          assume ~(y3 = ring_0 f) [586];
                          assume y3 = y2 [587];
                          ~(y3 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x3'))
                              y3 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m'
                          ==> ring_pow f y3 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y3 IN ring_carrier f
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x1))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x1
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> ~(y1 = ring_0 f)
                          ==> ~(y1 = y3 /\ ~(y1 = ring_0 f))
                          ==> y1 = y3' [588]
                          proof
                            assume ~(y3 = ring_0 f) [589];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x3'))
                                   y3 =
                                   y3' [590];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3' [591];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) =
                                   m' [592];
                            assume ring_pow f y3 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [593];
                            assume y3 IN ring_carrier f [594];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [595];
                            assume y1 IN ring_carrier f [596];
                            assume x1 IN ring_carrier f [597];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x1))
                                   y1 =
                                   y3 [598];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x1 [599];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [600];
                            assume ~(y1 = ring_0 f) [601];
                            assume ~(y1 = y3 /\ ~(y1 = ring_0 f)) [602];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,602,601,600,599,598,597,596,595,594,593,592,591,590,589;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,561,565,564,563,587,586,588;
                        y1 = y3' [603]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,561,560,565,564,563,585;
                        x2 = x3' /\ y1 = y3' [604]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,561,560,565,564,563,584,603;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,561,560,565,564,563,604;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,561,560,562;
                    ~(y3 = y2 /\ ~(y3 = ring_0 f))
                    ==> x3 = x2
                    ==> SOME (x2,y1) = NONE [605]
                    proof
                      assume ~(y3 = y2 /\ ~(y3 = ring_0 f)) [606];
                      assume x3 = x2 [607];
                      ~(y3 = y2 /\ ~(y3 = ring_0 f))
                      ==> ring_pow f y2 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> y2 IN ring_carrier f
                      ==> ring_pow f y1 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> y1 IN ring_carrier f
                      ==> x1 IN ring_carrier f
                      ==> ring_sub f (ring_mul f m (ring_sub f x1 x1))
                          y1 =
                          y3
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_mul f (ring_of_num f 2) x1) =
                          x1
                      ==> ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2) y1) =
                          m
                      ==> F [608]
                      proof
                        assume ~(y3 = y2 /\ ~(y3 = ring_0 f)) [609];
                        assume ring_pow f y2 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [610];
                        assume y2 IN ring_carrier f [611];
                        assume ring_pow f y1 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [612];
                        assume y1 IN ring_carrier f [613];
                        assume x1 IN ring_carrier f [614];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x1 x1))
                               y1 =
                               y3 [615];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x1) =
                               x1 [616];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x1 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y1) =
                               m [617];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,547,546,617,616,615,614,613,612,611,610,609;
                      F [618]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,607,606,608;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,607,606,618;
                    ~(x3 = x2)
                    ==> SOME (x2,y1) =
                        (let m =
                             ring_div f (ring_sub f y2 y3)
                             (ring_sub f x2 x3) in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_add f x3 x2) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3 x3'))
                             y3 in
                         SOME (x3',y3)) [619]
                    proof
                      assume ~(x3 = x2) [620];
                      !m' x3' y3'.
                          ring_sub f
                          (ring_mul f m' (ring_sub f x3 x3'))
                          y3 =
                          y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f x3 x2) =
                              x3'
                          ==> ring_div f (ring_sub f y2 y3)
                              (ring_sub f x2 x3) =
                              m'
                          ==> SOME (x2,y1) = SOME (x3',y3') [621]
                      proof
                        let m' x3' y3' be A;
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f x3 x3'))
                               y3 =
                               y3' [622];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_add f x3 x2) =
                               x3' [623];
                        assume ring_div f (ring_sub f y2 y3)
                               (ring_sub f x2 x3) =
                               m' [624];
                        ring_sub f (ring_mul f m' (ring_sub f x3 x3'))
                        y3 =
                        y3'
                        ==> ring_sub f (ring_pow f m' 2)
                            (ring_add f x3 x1) =
                            x3'
                        ==> ring_div f (ring_sub f y2 y3)
                            (ring_sub f x1 x3) =
                            m'
                        ==> ~(x3 = x1)
                        ==> ring_pow f y2 2 =
                            ring_add f (ring_pow f x1 3)
                            (ring_add f (ring_mul f a x1) b)
                        ==> y2 IN ring_carrier f
                        ==> ring_pow f y1 2 =
                            ring_add f (ring_pow f x1 3)
                            (ring_add f (ring_mul f a x1) b)
                        ==> y1 IN ring_carrier f
                        ==> x1 IN ring_carrier f
                        ==> ring_sub f
                            (ring_mul f m (ring_sub f x1 x3))
                            y1 =
                            y3
                        ==> ring_sub f (ring_pow f m 2)
                            (ring_mul f (ring_of_num f 2) x1) =
                            x3
                        ==> ring_div f
                            (ring_add f
                             (ring_mul f (ring_of_num f 3)
                             (ring_pow f x1 2))
                            a)
                            (ring_mul f (ring_of_num f 2) y1) =
                            m
                        ==> x1 = x3' [625]
                        proof
                          assume ring_sub f
                                 (ring_mul f m' (ring_sub f x3 x3'))
                                 y3 =
                                 y3' [626];
                          assume ring_sub f (ring_pow f m' 2)
                                 (ring_add f x3 x1) =
                                 x3' [627];
                          assume ring_div f (ring_sub f y2 y3)
                                 (ring_sub f x1 x3) =
                                 m' [628];
                          assume ~(x3 = x1) [629];
                          assume ring_pow f y2 2 =
                                 ring_add f (ring_pow f x1 3)
                                 (ring_add f (ring_mul f a x1) b) [630];
                          assume y2 IN ring_carrier f [631];
                          assume ring_pow f y1 2 =
                                 ring_add f (ring_pow f x1 3)
                                 (ring_add f (ring_mul f a x1) b) [632];
                          assume y1 IN ring_carrier f [633];
                          assume x1 IN ring_carrier f [634];
                          assume ring_sub f
                                 (ring_mul f m (ring_sub f x1 x3))
                                 y1 =
                                 y3 [635];
                          assume ring_sub f (ring_pow f m 2)
                                 (ring_mul f (ring_of_num f 2) x1) =
                                 x3 [636];
                          assume ring_div f
                                 (ring_add f
                                  (ring_mul f (ring_of_num f 3)
                                  (ring_pow f x1 2))
                                 a)
                                 (ring_mul f (ring_of_num f 2) y1) =
                                 m [637];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,547,546,637,636,635,634,633,632,631,630,629,628,627,626;
                        x2 = x3' [638]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,620,624,623,622,625;
                        ring_sub f (ring_mul f m' (ring_sub f x3 x3'))
                        y3 =
                        y3'
                        ==> ring_sub f (ring_pow f m' 2)
                            (ring_add f x3 x1) =
                            x3'
                        ==> ring_div f (ring_sub f y2 y3)
                            (ring_sub f x1 x3) =
                            m'
                        ==> ~(x3 = x1)
                        ==> ring_pow f y2 2 =
                            ring_add f (ring_pow f x1 3)
                            (ring_add f (ring_mul f a x1) b)
                        ==> y2 IN ring_carrier f
                        ==> ring_pow f y1 2 =
                            ring_add f (ring_pow f x1 3)
                            (ring_add f (ring_mul f a x1) b)
                        ==> y1 IN ring_carrier f
                        ==> x1 IN ring_carrier f
                        ==> ring_sub f
                            (ring_mul f m (ring_sub f x1 x3))
                            y1 =
                            y3
                        ==> ring_sub f (ring_pow f m 2)
                            (ring_mul f (ring_of_num f 2) x1) =
                            x3
                        ==> ring_div f
                            (ring_add f
                             (ring_mul f (ring_of_num f 3)
                             (ring_pow f x1 2))
                            a)
                            (ring_mul f (ring_of_num f 2) y1) =
                            m
                        ==> y1 = y3' [639]
                        proof
                          assume ring_sub f
                                 (ring_mul f m' (ring_sub f x3 x3'))
                                 y3 =
                                 y3' [640];
                          assume ring_sub f (ring_pow f m' 2)
                                 (ring_add f x3 x1) =
                                 x3' [641];
                          assume ring_div f (ring_sub f y2 y3)
                                 (ring_sub f x1 x3) =
                                 m' [642];
                          assume ~(x3 = x1) [643];
                          assume ring_pow f y2 2 =
                                 ring_add f (ring_pow f x1 3)
                                 (ring_add f (ring_mul f a x1) b) [644];
                          assume y2 IN ring_carrier f [645];
                          assume ring_pow f y1 2 =
                                 ring_add f (ring_pow f x1 3)
                                 (ring_add f (ring_mul f a x1) b) [646];
                          assume y1 IN ring_carrier f [647];
                          assume x1 IN ring_carrier f [648];
                          assume ring_sub f
                                 (ring_mul f m (ring_sub f x1 x3))
                                 y1 =
                                 y3 [649];
                          assume ring_sub f (ring_pow f m 2)
                                 (ring_mul f (ring_of_num f 2) x1) =
                                 x3 [650];
                          assume ring_div f
                                 (ring_add f
                                  (ring_mul f (ring_of_num f 3)
                                  (ring_pow f x1 2))
                                 a)
                                 (ring_mul f (ring_of_num f 2) y1) =
                                 m [651];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,547,546,651,650,649,648,647,646,645,644,643,642,641,640;
                        y1 = y3' [652]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,620,624,623,622,639;
                        x2 = x3' /\ y1 = y3' [653]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,620,624,623,622,638,652;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,620,624,623,622,653;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,620,621;
                    SOME (x2,y1) =
                    (if x3 = x2
                     then if y3 = y2 /\ ~(y3 = ring_0 f)
                          then let m =
                                   ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x3 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) in
                               let x3' =
                                   ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x3) in
                               let y3 =
                                   ring_sub f
                                   (ring_mul f m (ring_sub f x3 x3'))
                                   y3 in
                               SOME (x3',y3)
                          else NONE
                     else let m =
                              ring_div f (ring_sub f y2 y3)
                              (ring_sub f x2 x3) in
                          let x3' =
                              ring_sub f (ring_pow f m 2)
                              (ring_add f x3 x2) in
                          let y3 =
                              ring_sub f
                              (ring_mul f m (ring_sub f x3 x3'))
                              y3 in
                          SOME (x3',y3)) [654]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,559,605,619;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,548,547,546,552,551,550,558,557,556,555,554,654;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,548,547,546,552,551,550,553;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,548,547,546,549;
              y1 = ring_0 f
              ==> ~(y1 = y2 /\ ~(y1 = ring_0 f))
              ==> x1 = x2
              ==> (x2 IN ring_carrier f /\
                   ring_0 f IN ring_carrier f /\
                   ring_pow f (ring_0 f) 2 =
                   ring_add f (ring_pow f x2 3)
                   (ring_add f (ring_mul f a x2) b)) /\
                  x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_add (f,a,b) (SOME (x2,ring_0 f)) NONE =
                  weierstrass_add (f,a,b) NONE (SOME (x2,y2)) [655]
              proof
                assume y1 = ring_0 f [656];
                assume ~(y1 = y2 /\ ~(y1 = ring_0 f)) [657];
                assume x1 = x2 [658];
                ring_pow f y2 2 =
                ring_add f (ring_pow f x2 3)
                (ring_add f (ring_mul f a x2) b)
                ==> y2 IN ring_carrier f
                ==> ring_pow f (ring_0 f) 2 =
                    ring_add f (ring_pow f x2 3)
                    (ring_add f (ring_mul f a x2) b)
                ==> ring_0 f IN ring_carrier f
                ==> x2 IN ring_carrier f
                ==> weierstrass_add (f,a,b) (SOME (x2,ring_0 f)) NONE =
                    weierstrass_add (f,a,b) NONE (SOME (x2,y2)) [659]
                proof
                  assume ring_pow f y2 2 =
                         ring_add f (ring_pow f x2 3)
                         (ring_add f (ring_mul f a x2) b) [660];
                  assume y2 IN ring_carrier f [661];
                  assume ring_pow f (ring_0 f) 2 =
                         ring_add f (ring_pow f x2 3)
                         (ring_add f (ring_mul f a x2) b) [662];
                  assume ring_0 f IN ring_carrier f [663];
                  assume x2 IN ring_carrier f [664];
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x1 3)
                  (ring_add f (ring_mul f a x1) b)
                  ==> y2 IN ring_carrier f
                  ==> ring_pow f (ring_0 f) 2 =
                      ring_add f (ring_pow f x1 3)
                      (ring_add f (ring_mul f a x1) b)
                  ==> ring_0 f IN ring_carrier f
                  ==> x1 IN ring_carrier f
                  ==> ring_0 f = y2 [665]
                  proof
                    assume ring_pow f y2 2 =
                           ring_add f (ring_pow f x1 3)
                           (ring_add f (ring_mul f a x1) b) [666];
                    assume y2 IN ring_carrier f [667];
                    assume ring_pow f (ring_0 f) 2 =
                           ring_add f (ring_pow f x1 3)
                           (ring_add f (ring_mul f a x1) b) [668];
                    assume ring_0 f IN ring_carrier f [669];
                    assume x1 IN ring_carrier f [670];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,657,656,670,669,668,667,666;
                  ring_0 f = y2 [671]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,658,657,656,664,663,662,661,660,665;
                  SOME (x2,ring_0 f) = SOME (x2,y2) [672]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,658,657,656,664,663,662,661,660,671;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,658,657,656,664,663,662,661,660,672;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,658,657,656,659;
              ~(y1 = ring_0 f)
              ==> ~(x1 = x2)
              ==> (x1 IN ring_carrier f /\
                   y1 IN ring_carrier f /\
                   ring_pow f y1 2 =
                   ring_add f (ring_pow f x1 3)
                   (ring_add f (ring_mul f a x1) b)) /\
                  x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                  (let m =
                       ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
                   let x3 =
                       ring_sub f (ring_pow f m 2) (ring_add f x1 x2) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
                   SOME (x3,y3)) =
                  weierstrass_add (f,a,b)
                  (let m =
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
                       ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
                   SOME (x3,y3))
                  (SOME (x2,y2)) [673]
              proof
                assume ~(y1 = ring_0 f) [674];
                assume ~(x1 = x2) [675];
                !m' m x3' y3' x3 y3.
                    ring_sub f (ring_mul f m' (ring_sub f x1 x3')) y1 =
                    y3'
                    ==> ring_sub f (ring_pow f m' 2) (ring_add f x1 x2) =
                        x3'
                    ==> ring_div f (ring_sub f y2 y1)
                        (ring_sub f x2 x1) =
                        m'
                    ==> ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 =
                        y3
                    ==> ring_sub f (ring_pow f m 2)
                        (ring_mul f (ring_of_num f 2) x1) =
                        x3
                    ==> ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f x1 2))
                        a)
                        (ring_mul f (ring_of_num f 2) y1) =
                        m
                    ==> (x1 IN ring_carrier f /\
                         y1 IN ring_carrier f /\
                         ring_pow f y1 2 =
                         ring_add f (ring_pow f x1 3)
                         (ring_add f (ring_mul f a x1) b)) /\
                        x2 IN ring_carrier f /\
                        y2 IN ring_carrier f /\
                        ring_pow f y2 2 =
                        ring_add f (ring_pow f x2 3)
                        (ring_add f (ring_mul f a x2) b)
                    ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                        (SOME (x3',y3')) =
                        weierstrass_add (f,a,b) (SOME (x3,y3))
                        (SOME (x2,y2)) [676]
                proof
                  let m' m x3' y3' x3 y3 be A;
                  assume ring_sub f (ring_mul f m' (ring_sub f x1 x3'))
                         y1 =
                         y3' [677];
                  assume ring_sub f (ring_pow f m' 2)
                         (ring_add f x1 x2) =
                         x3' [678];
                  assume ring_div f (ring_sub f y2 y1)
                         (ring_sub f x2 x1) =
                         m' [679];
                  assume ring_sub f (ring_mul f m (ring_sub f x1 x3))
                         y1 =
                         y3 [680];
                  assume ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) x1) =
                         x3 [681];
                  assume ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f x1 2))
                         a)
                         (ring_mul f (ring_of_num f 2) y1) =
                         m [682];
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> y2 IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> ring_pow f y1 2 =
                      ring_add f (ring_pow f x1 3)
                      (ring_add f (ring_mul f a x1) b)
                  ==> y1 IN ring_carrier f
                  ==> x1 IN ring_carrier f
                  ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                      (SOME (x3',y3')) =
                      weierstrass_add (f,a,b) (SOME (x3,y3))
                      (SOME (x2,y2)) [683]
                  proof
                    assume ring_pow f y2 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [684];
                    assume y2 IN ring_carrier f [685];
                    assume x2 IN ring_carrier f [686];
                    assume ring_pow f y1 2 =
                           ring_add f (ring_pow f x1 3)
                           (ring_add f (ring_mul f a x1) b) [687];
                    assume y1 IN ring_carrier f [688];
                    assume x1 IN ring_carrier f [689];
                    y3 = y2 /\ ~(y3 = ring_0 f)
                    ==> x3 = x2
                    ==> y1 = y3'
                    ==> x1 = x3'
                    ==> (let m = m in
                         let x3 =
                             ring_sub f (ring_pow f m 2)
                             (ring_mul f (ring_of_num f 2) x3') in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3' x3))
                             y3' in
                         SOME (x3,y3)) =
                        (let m =
                             ring_div f
                             (ring_add f
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x2 2))
                             a)
                             (ring_mul f (ring_of_num f 2) y2) in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_mul f (ring_of_num f 2) x2) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x2 x3'))
                             y2 in
                         SOME (x3',y3)) [690]
                    proof
                      assume y3 = y2 /\ ~(y3 = ring_0 f) [691];
                      assume x3 = x2 [692];
                      assume y1 = y3' [693];
                      assume x1 = x3' [694];
                      !m'' x3''' y3''' x3'' y3''.
                          ring_sub f
                          (ring_mul f m (ring_sub f x3' x3'''))
                          y3' =
                          y3'''
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x3') =
                              x3'''
                          ==> ring_sub f
                              (ring_mul f m'' (ring_sub f x2 x3''))
                              y2 =
                              y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_mul f (ring_of_num f 2) x2) =
                              x3''
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x2 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y2) =
                              m''
                          ==> SOME (x3''',y3''') = SOME (x3'',y3'') [695]
                      proof
                        let m'' x3''' y3''' x3'' y3'' be A;
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x3' x3'''))
                               y3' =
                               y3''' [696];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x3') =
                               x3''' [697];
                        assume ring_sub f
                               (ring_mul f m'' (ring_sub f x2 x3''))
                               y2 =
                               y3'' [698];
                        assume ring_sub f (ring_pow f m'' 2)
                               (ring_mul f (ring_of_num f 2) x2) =
                               x3'' [699];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x2 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y2) =
                               m'' [700];
                        ~(y3 = ring_0 f) ==> y3 = y2 ==> x3''' = x3'' [701]
                        proof
                          assume ~(y3 = ring_0 f) [702];
                          assume y3 = y2 [703];
                          ~(y3 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3'''))
                              y1 =
                              y3'''
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3'''
                          ==> ring_sub f
                              (ring_mul f m'' (ring_sub f x3 x3''))
                              y3 =
                              y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_mul f (ring_of_num f 2) x3) =
                              x3''
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x3 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m''
                          ==> ring_pow f y3 2 =
                              ring_add f (ring_pow f x3 3)
                              (ring_add f (ring_mul f a x3) b)
                          ==> y3 IN ring_carrier f
                          ==> x3 IN ring_carrier f
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x1))
                              y1 =
                              y1
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f x1 x3) =
                              x1
                          ==> ring_div f (ring_sub f y3 y1)
                              (ring_sub f x3 x1) =
                              m'
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> ~(y1 = ring_0 f)
                          ==> ~(x1 = x3)
                          ==> x3''' = x3'' [704]
                          proof
                            assume ~(y3 = ring_0 f) [705];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3'''))
                                   y1 =
                                   y3''' [706];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3''' [707];
                            assume ring_sub f
                                   (ring_mul f m''
                                   (ring_sub f x3 x3''))
                                   y3 =
                                   y3'' [708];
                            assume ring_sub f (ring_pow f m'' 2)
                                   (ring_mul f (ring_of_num f 2) x3) =
                                   x3'' [709];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x3 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) =
                                   m'' [710];
                            assume ring_pow f y3 2 =
                                   ring_add f (ring_pow f x3 3)
                                   (ring_add f (ring_mul f a x3) b) [711];
                            assume y3 IN ring_carrier f [712];
                            assume x3 IN ring_carrier f [713];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [714];
                            assume y1 IN ring_carrier f [715];
                            assume x1 IN ring_carrier f [716];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x1))
                                   y1 =
                                   y1 [717];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_add f x1 x3) =
                                   x1 [718];
                            assume ring_div f (ring_sub f y3 y1)
                                   (ring_sub f x3 x1) =
                                   m' [719];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3))
                                   y1 =
                                   y3 [720];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3 [721];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [722];
                            assume ~(y1 = ring_0 f) [723];
                            assume ~(x1 = x3) [724];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,724,723,722,721,720,719,718,717,716,715,714,713,712,711,710,709,708,707,706,705;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,694,693,692,700,699,698,697,696,703,702,704;
                        x3''' = x3'' [725]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,694,693,692,691,700,699,698,697,696,701;
                        ~(y3 = ring_0 f) ==> y3 = y2 ==> y3''' = y3'' [726]
                        proof
                          assume ~(y3 = ring_0 f) [727];
                          assume y3 = y2 [728];
                          ~(y3 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3'''))
                              y1 =
                              y3'''
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3'''
                          ==> ring_sub f
                              (ring_mul f m'' (ring_sub f x3 x3''))
                              y3 =
                              y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_mul f (ring_of_num f 2) x3) =
                              x3''
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x3 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m''
                          ==> ring_pow f y3 2 =
                              ring_add f (ring_pow f x3 3)
                              (ring_add f (ring_mul f a x3) b)
                          ==> y3 IN ring_carrier f
                          ==> x3 IN ring_carrier f
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x1))
                              y1 =
                              y1
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f x1 x3) =
                              x1
                          ==> ring_div f (ring_sub f y3 y1)
                              (ring_sub f x3 x1) =
                              m'
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> ~(y1 = ring_0 f)
                          ==> ~(x1 = x3)
                          ==> y3''' = y3'' [729]
                          proof
                            assume ~(y3 = ring_0 f) [730];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3'''))
                                   y1 =
                                   y3''' [731];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3''' [732];
                            assume ring_sub f
                                   (ring_mul f m''
                                   (ring_sub f x3 x3''))
                                   y3 =
                                   y3'' [733];
                            assume ring_sub f (ring_pow f m'' 2)
                                   (ring_mul f (ring_of_num f 2) x3) =
                                   x3'' [734];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x3 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) =
                                   m'' [735];
                            assume ring_pow f y3 2 =
                                   ring_add f (ring_pow f x3 3)
                                   (ring_add f (ring_mul f a x3) b) [736];
                            assume y3 IN ring_carrier f [737];
                            assume x3 IN ring_carrier f [738];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [739];
                            assume y1 IN ring_carrier f [740];
                            assume x1 IN ring_carrier f [741];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x1))
                                   y1 =
                                   y1 [742];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_add f x1 x3) =
                                   x1 [743];
                            assume ring_div f (ring_sub f y3 y1)
                                   (ring_sub f x3 x1) =
                                   m' [744];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3))
                                   y1 =
                                   y3 [745];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3 [746];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [747];
                            assume ~(y1 = ring_0 f) [748];
                            assume ~(x1 = x3) [749];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,749,748,747,746,745,744,743,742,741,740,739,738,737,736,735,734,733,732,731,730;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,694,693,692,700,699,698,697,696,728,727,729;
                        y3''' = y3'' [750]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,694,693,692,691,700,699,698,697,696,726;
                        x3''' = x3'' /\ y3''' = y3'' [751]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,694,693,692,691,700,699,698,697,696,725,750;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,694,693,692,691,700,699,698,697,696,751;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,694,693,692,691,695;
                    ~(y3 = y2 /\ ~(y3 = ring_0 f))
                    ==> x3 = x2
                    ==> y1 = y3'
                    ==> x1 = x3'
                    ==> (let m = m in
                         let x3 =
                             ring_sub f (ring_pow f m 2)
                             (ring_mul f (ring_of_num f 2) x3') in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3' x3))
                             y3' in
                         SOME (x3,y3)) =
                        NONE [752]
                    proof
                      assume ~(y3 = y2 /\ ~(y3 = ring_0 f)) [753];
                      assume x3 = x2 [754];
                      assume y1 = y3' [755];
                      assume x1 = x3' [756];
                      !x3'' y3''.
                          ring_sub f
                          (ring_mul f m (ring_sub f x3' x3''))
                          y3' =
                          y3''
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x3') =
                              x3''
                          ==> SOME (x3'',y3'') = NONE [757]
                      proof
                        let x3'' y3'' be A;
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x3' x3''))
                               y3' =
                               y3'' [758];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x3') =
                               x3'' [759];
                        ring_sub f (ring_mul f m (ring_sub f x1 x3''))
                        y1 =
                        y3''
                        ==> ring_sub f (ring_pow f m 2)
                            (ring_mul f (ring_of_num f 2) x1) =
                            x3''
                        ==> ~(y3 = y2 /\ ~(y3 = ring_0 f))
                        ==> ring_pow f y2 2 =
                            ring_add f (ring_pow f x3 3)
                            (ring_add f (ring_mul f a x3) b)
                        ==> y2 IN ring_carrier f
                        ==> x3 IN ring_carrier f
                        ==> ring_pow f y1 2 =
                            ring_add f (ring_pow f x1 3)
                            (ring_add f (ring_mul f a x1) b)
                        ==> y1 IN ring_carrier f
                        ==> x1 IN ring_carrier f
                        ==> ring_sub f
                            (ring_mul f m' (ring_sub f x1 x1))
                            y1 =
                            y1
                        ==> ring_sub f (ring_pow f m' 2)
                            (ring_add f x1 x3) =
                            x1
                        ==> ring_div f (ring_sub f y2 y1)
                            (ring_sub f x3 x1) =
                            m'
                        ==> ring_sub f
                            (ring_mul f m (ring_sub f x1 x3))
                            y1 =
                            y3
                        ==> ring_sub f (ring_pow f m 2)
                            (ring_mul f (ring_of_num f 2) x1) =
                            x3
                        ==> ring_div f
                            (ring_add f
                             (ring_mul f (ring_of_num f 3)
                             (ring_pow f x1 2))
                            a)
                            (ring_mul f (ring_of_num f 2) y1) =
                            m
                        ==> ~(y1 = ring_0 f)
                        ==> ~(x1 = x3)
                        ==> F [760]
                        proof
                          assume ring_sub f
                                 (ring_mul f m (ring_sub f x1 x3''))
                                 y1 =
                                 y3'' [761];
                          assume ring_sub f (ring_pow f m 2)
                                 (ring_mul f (ring_of_num f 2) x1) =
                                 x3'' [762];
                          assume ~(y3 = y2 /\ ~(y3 = ring_0 f)) [763];
                          assume ring_pow f y2 2 =
                                 ring_add f (ring_pow f x3 3)
                                 (ring_add f (ring_mul f a x3) b) [764];
                          assume y2 IN ring_carrier f [765];
                          assume x3 IN ring_carrier f [766];
                          assume ring_pow f y1 2 =
                                 ring_add f (ring_pow f x1 3)
                                 (ring_add f (ring_mul f a x1) b) [767];
                          assume y1 IN ring_carrier f [768];
                          assume x1 IN ring_carrier f [769];
                          assume ring_sub f
                                 (ring_mul f m' (ring_sub f x1 x1))
                                 y1 =
                                 y1 [770];
                          assume ring_sub f (ring_pow f m' 2)
                                 (ring_add f x1 x3) =
                                 x1 [771];
                          assume ring_div f (ring_sub f y2 y1)
                                 (ring_sub f x3 x1) =
                                 m' [772];
                          assume ring_sub f
                                 (ring_mul f m (ring_sub f x1 x3))
                                 y1 =
                                 y3 [773];
                          assume ring_sub f (ring_pow f m 2)
                                 (ring_mul f (ring_of_num f 2) x1) =
                                 x3 [774];
                          assume ring_div f
                                 (ring_add f
                                  (ring_mul f (ring_of_num f 3)
                                  (ring_pow f x1 2))
                                 a)
                                 (ring_mul f (ring_of_num f 2) y1) =
                                 m [775];
                          assume ~(y1 = ring_0 f) [776];
                          assume ~(x1 = x3) [777];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,777,776,775,774,773,772,771,770,769,768,767,766,765,764,763,762,761;
                        F [778]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,756,755,754,753,759,758,760;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,756,755,754,753,759,758,778;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,756,755,754,753,757;
                    ~(x3 = x2)
                    ==> y1 = y3'
                    ==> x1 = x3'
                    ==> (let m = m in
                         let x3 =
                             ring_sub f (ring_pow f m 2)
                             (ring_mul f (ring_of_num f 2) x3') in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3' x3))
                             y3' in
                         SOME (x3,y3)) =
                        (let m =
                             ring_div f (ring_sub f y2 y3)
                             (ring_sub f x2 x3) in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_add f x3 x2) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3 x3'))
                             y3 in
                         SOME (x3',y3)) [779]
                    proof
                      assume ~(x3 = x2) [780];
                      assume y1 = y3' [781];
                      assume x1 = x3' [782];
                      !m'' x3''' y3''' x3'' y3''.
                          ring_sub f
                          (ring_mul f m (ring_sub f x3' x3'''))
                          y3' =
                          y3'''
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x3') =
                              x3'''
                          ==> ring_sub f
                              (ring_mul f m'' (ring_sub f x3 x3''))
                              y3 =
                              y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_add f x3 x2) =
                              x3''
                          ==> ring_div f (ring_sub f y2 y3)
                              (ring_sub f x2 x3) =
                              m''
                          ==> SOME (x3''',y3''') = SOME (x3'',y3'') [783]
                      proof
                        let m'' x3''' y3''' x3'' y3'' be A;
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x3' x3'''))
                               y3' =
                               y3''' [784];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_mul f (ring_of_num f 2) x3') =
                               x3''' [785];
                        assume ring_sub f
                               (ring_mul f m'' (ring_sub f x3 x3''))
                               y3 =
                               y3'' [786];
                        assume ring_sub f (ring_pow f m'' 2)
                               (ring_add f x3 x2) =
                               x3'' [787];
                        assume ring_div f (ring_sub f y2 y3)
                               (ring_sub f x2 x3) =
                               m'' [788];
                        ring_sub f (ring_mul f m (ring_sub f x1 x3'''))
                        y1 =
                        y3'''
                        ==> ring_sub f (ring_pow f m 2)
                            (ring_mul f (ring_of_num f 2) x1) =
                            x3'''
                        ==> ring_sub f
                            (ring_mul f m'' (ring_sub f x3 x3''))
                            y3 =
                            y3''
                        ==> ring_sub f (ring_pow f m'' 2)
                            (ring_add f x3 x2) =
                            x3''
                        ==> ring_div f (ring_sub f y2 y3)
                            (ring_sub f x2 x3) =
                            m''
                        ==> ~(x3 = x2)
                        ==> ring_pow f y2 2 =
                            ring_add f (ring_pow f x2 3)
                            (ring_add f (ring_mul f a x2) b)
                        ==> y2 IN ring_carrier f
                        ==> x2 IN ring_carrier f
                        ==> ring_pow f y1 2 =
                            ring_add f (ring_pow f x1 3)
                            (ring_add f (ring_mul f a x1) b)
                        ==> y1 IN ring_carrier f
                        ==> x1 IN ring_carrier f
                        ==> ring_sub f
                            (ring_mul f m' (ring_sub f x1 x1))
                            y1 =
                            y1
                        ==> ring_sub f (ring_pow f m' 2)
                            (ring_add f x1 x2) =
                            x1
                        ==> x3''' = x3'' [789]
                        proof
                          assume ring_sub f
                                 (ring_mul f m (ring_sub f x1 x3'''))
                                 y1 =
                                 y3''' [790];
                          assume ring_sub f (ring_pow f m 2)
                                 (ring_mul f (ring_of_num f 2) x1) =
                                 x3''' [791];
                          assume ring_sub f
                                 (ring_mul f m'' (ring_sub f x3 x3''))
                                 y3 =
                                 y3'' [792];
                          assume ring_sub f (ring_pow f m'' 2)
                                 (ring_add f x3 x2) =
                                 x3'' [793];
                          assume ring_div f (ring_sub f y2 y3)
                                 (ring_sub f x2 x3) =
                                 m'' [794];
                          assume ~(x3 = x2) [795];
                          assume ring_pow f y2 2 =
                                 ring_add f (ring_pow f x2 3)
                                 (ring_add f (ring_mul f a x2) b) [796];
                          assume y2 IN ring_carrier f [797];
                          assume x2 IN ring_carrier f [798];
                          assume ring_pow f y1 2 =
                                 ring_add f (ring_pow f x1 3)
                                 (ring_add f (ring_mul f a x1) b) [799];
                          assume y1 IN ring_carrier f [800];
                          assume x1 IN ring_carrier f [801];
                          assume ring_sub f
                                 (ring_mul f m' (ring_sub f x1 x1))
                                 y1 =
                                 y1 [802];
                          assume ring_sub f (ring_pow f m' 2)
                                 (ring_add f x1 x2) =
                                 x1 [803];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,675,674,682,681,680,679,803,802,801,800,799,798,797,796,795,794,793,792,791,790;
                        x3''' = x3'' [804]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,782,781,780,788,787,786,785,784,789;
                        ring_sub f (ring_mul f m (ring_sub f x1 x3'''))
                        y1 =
                        y3'''
                        ==> ring_sub f (ring_pow f m 2)
                            (ring_mul f (ring_of_num f 2) x1) =
                            x3'''
                        ==> ring_sub f
                            (ring_mul f m'' (ring_sub f x3 x3''))
                            y3 =
                            y3''
                        ==> ring_sub f (ring_pow f m'' 2)
                            (ring_add f x3 x2) =
                            x3''
                        ==> ring_div f (ring_sub f y2 y3)
                            (ring_sub f x2 x3) =
                            m''
                        ==> ~(x3 = x2)
                        ==> ring_pow f y2 2 =
                            ring_add f (ring_pow f x2 3)
                            (ring_add f (ring_mul f a x2) b)
                        ==> y2 IN ring_carrier f
                        ==> x2 IN ring_carrier f
                        ==> ring_pow f y1 2 =
                            ring_add f (ring_pow f x1 3)
                            (ring_add f (ring_mul f a x1) b)
                        ==> y1 IN ring_carrier f
                        ==> x1 IN ring_carrier f
                        ==> ring_sub f
                            (ring_mul f m' (ring_sub f x1 x1))
                            y1 =
                            y1
                        ==> ring_sub f (ring_pow f m' 2)
                            (ring_add f x1 x2) =
                            x1
                        ==> y3''' = y3'' [805]
                        proof
                          assume ring_sub f
                                 (ring_mul f m (ring_sub f x1 x3'''))
                                 y1 =
                                 y3''' [806];
                          assume ring_sub f (ring_pow f m 2)
                                 (ring_mul f (ring_of_num f 2) x1) =
                                 x3''' [807];
                          assume ring_sub f
                                 (ring_mul f m'' (ring_sub f x3 x3''))
                                 y3 =
                                 y3'' [808];
                          assume ring_sub f (ring_pow f m'' 2)
                                 (ring_add f x3 x2) =
                                 x3'' [809];
                          assume ring_div f (ring_sub f y2 y3)
                                 (ring_sub f x2 x3) =
                                 m'' [810];
                          assume ~(x3 = x2) [811];
                          assume ring_pow f y2 2 =
                                 ring_add f (ring_pow f x2 3)
                                 (ring_add f (ring_mul f a x2) b) [812];
                          assume y2 IN ring_carrier f [813];
                          assume x2 IN ring_carrier f [814];
                          assume ring_pow f y1 2 =
                                 ring_add f (ring_pow f x1 3)
                                 (ring_add f (ring_mul f a x1) b) [815];
                          assume y1 IN ring_carrier f [816];
                          assume x1 IN ring_carrier f [817];
                          assume ring_sub f
                                 (ring_mul f m' (ring_sub f x1 x1))
                                 y1 =
                                 y1 [818];
                          assume ring_sub f (ring_pow f m' 2)
                                 (ring_add f x1 x2) =
                                 x1 [819];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,675,674,682,681,680,679,819,818,817,816,815,814,813,812,811,810,809,808,807,806;
                        y3''' = y3'' [820]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,782,781,780,788,787,786,785,784,805;
                        x3''' = x3'' /\ y3''' = y3'' [821]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,782,781,780,788,787,786,785,784,804,820;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,782,781,780,788,787,786,785,784,821;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,782,781,780,783;
                    y3 = y2 /\ ~(y3 = ring_0 f)
                    ==> x3 = x2
                    ==> ~(y1 = y3')
                    ==> x1 = x3'
                    ==> NONE =
                        (let m =
                             ring_div f
                             (ring_add f
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x2 2))
                             a)
                             (ring_mul f (ring_of_num f 2) y2) in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_mul f (ring_of_num f 2) x2) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x2 x3'))
                             y2 in
                         SOME (x3',y3)) [822]
                    proof
                      assume y3 = y2 /\ ~(y3 = ring_0 f) [823];
                      assume x3 = x2 [824];
                      assume ~(y1 = y3') [825];
                      assume x1 = x3' [826];
                      !m'' x3'' y3''.
                          ring_sub f
                          (ring_mul f m'' (ring_sub f x2 x3''))
                          y2 =
                          y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_mul f (ring_of_num f 2) x2) =
                              x3''
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x2 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y2) =
                              m''
                          ==> NONE = SOME (x3'',y3'') [827]
                      proof
                        let m'' x3'' y3'' be A;
                        assume ring_sub f
                               (ring_mul f m'' (ring_sub f x2 x3''))
                               y2 =
                               y3'' [828];
                        assume ring_sub f (ring_pow f m'' 2)
                               (ring_mul f (ring_of_num f 2) x2) =
                               x3'' [829];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x2 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y2) =
                               m'' [830];
                        ~(y3 = ring_0 f) ==> y3 = y2 ==> F [831]
                        proof
                          assume ~(y3 = ring_0 f) [832];
                          assume y3 = y2 [833];
                          ~(y3 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m'' (ring_sub f x3 x3''))
                              y3 =
                              y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_mul f (ring_of_num f 2) x3) =
                              x3''
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x3 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m''
                          ==> ~(y1 = y3')
                          ==> ring_pow f y3 2 =
                              ring_add f (ring_pow f x3 3)
                              (ring_add f (ring_mul f a x3) b)
                          ==> y3 IN ring_carrier f
                          ==> x3 IN ring_carrier f
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x1))
                              y1 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f x1 x3) =
                              x1
                          ==> ring_div f (ring_sub f y3 y1)
                              (ring_sub f x3 x1) =
                              m'
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> ~(y1 = ring_0 f)
                          ==> ~(x1 = x3)
                          ==> F [834]
                          proof
                            assume ~(y3 = ring_0 f) [835];
                            assume ring_sub f
                                   (ring_mul f m''
                                   (ring_sub f x3 x3''))
                                   y3 =
                                   y3'' [836];
                            assume ring_sub f (ring_pow f m'' 2)
                                   (ring_mul f (ring_of_num f 2) x3) =
                                   x3'' [837];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x3 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) =
                                   m'' [838];
                            assume ~(y1 = y3') [839];
                            assume ring_pow f y3 2 =
                                   ring_add f (ring_pow f x3 3)
                                   (ring_add f (ring_mul f a x3) b) [840];
                            assume y3 IN ring_carrier f [841];
                            assume x3 IN ring_carrier f [842];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [843];
                            assume y1 IN ring_carrier f [844];
                            assume x1 IN ring_carrier f [845];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x1))
                                   y1 =
                                   y3' [846];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_add f x1 x3) =
                                   x1 [847];
                            assume ring_div f (ring_sub f y3 y1)
                                   (ring_sub f x3 x1) =
                                   m' [848];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3))
                                   y1 =
                                   y3 [849];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3 [850];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [851];
                            assume ~(y1 = ring_0 f) [852];
                            assume ~(x1 = x3) [853];
                            !z'''''' z''''' z'''' z''' z'' z' z.
                                z'''''' IN ring_carrier f
                                ==> z''''' IN ring_carrier f
                                ==> z'''' IN ring_carrier f
                                ==> z''' IN ring_carrier f
                                ==> z'' IN ring_carrier f
                                ==> z' IN ring_carrier f
                                ==> z IN ring_carrier f
                                ==> m IN ring_carrier f
                                ==> m' IN ring_carrier f
                                ==> y3' IN ring_carrier f
                                ==> m'' IN ring_carrier f
                                ==> x3'' IN ring_carrier f
                                ==> y3'' IN ring_carrier f
                                ==> ~num_divides (ring_char f) 8 [854]
                            proof
                              let z'''''' z''''' z'''' z''' z'' z' z be A;
                              assume z'''''' IN ring_carrier f [855];
                              assume z''''' IN ring_carrier f [856];
                              assume z'''' IN ring_carrier f [857];
                              assume z''' IN ring_carrier f [858];
                              assume z'' IN ring_carrier f [859];
                              assume z' IN ring_carrier f [860];
                              assume z IN ring_carrier f [861];
                              assume m IN ring_carrier f [862];
                              assume m' IN ring_carrier f [863];
                              assume y3' IN ring_carrier f [864];
                              assume m'' IN ring_carrier f [865];
                              assume x3'' IN ring_carrier f [866];
                              assume y3'' IN ring_carrier f [867];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,845,844,842,841,867,866,865,864,863,862,861,860,859,858,857,856,855;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,853,852,851,850,849,848,847,846,845,844,843,842,841,840,839,838,837,836,835,854;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,826,825,824,830,829,828,833,832,834;
                        F [868]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,826,825,824,823,830,829,828,831;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,826,825,824,823,830,829,828,868;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,826,825,824,823,827;
                    ~(x3 = x2)
                    ==> ~(y1 = y3')
                    ==> x1 = x3'
                    ==> NONE =
                        (let m =
                             ring_div f (ring_sub f y2 y3)
                             (ring_sub f x2 x3) in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_add f x3 x2) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3 x3'))
                             y3 in
                         SOME (x3',y3)) [869]
                    proof
                      assume ~(x3 = x2) [870];
                      assume ~(y1 = y3') [871];
                      assume x1 = x3' [872];
                      !m'' x3'' y3''.
                          ring_sub f
                          (ring_mul f m'' (ring_sub f x3 x3''))
                          y3 =
                          y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_add f x3 x2) =
                              x3''
                          ==> ring_div f (ring_sub f y2 y3)
                              (ring_sub f x2 x3) =
                              m''
                          ==> NONE = SOME (x3'',y3'') [873]
                      proof
                        let m'' x3'' y3'' be A;
                        assume ring_sub f
                               (ring_mul f m'' (ring_sub f x3 x3''))
                               y3 =
                               y3'' [874];
                        assume ring_sub f (ring_pow f m'' 2)
                               (ring_add f x3 x2) =
                               x3'' [875];
                        assume ring_div f (ring_sub f y2 y3)
                               (ring_sub f x2 x3) =
                               m'' [876];
                        ring_sub f
                        (ring_mul f m'' (ring_sub f x3 x3''))
                        y3 =
                        y3''
                        ==> ring_sub f (ring_pow f m'' 2)
                            (ring_add f x3 x2) =
                            x3''
                        ==> ring_div f (ring_sub f y2 y3)
                            (ring_sub f x2 x3) =
                            m''
                        ==> ~(x3 = x2)
                        ==> ~(y1 = y3')
                        ==> ring_pow f y2 2 =
                            ring_add f (ring_pow f x2 3)
                            (ring_add f (ring_mul f a x2) b)
                        ==> y2 IN ring_carrier f
                        ==> x2 IN ring_carrier f
                        ==> ring_pow f y1 2 =
                            ring_add f (ring_pow f x1 3)
                            (ring_add f (ring_mul f a x1) b)
                        ==> y1 IN ring_carrier f
                        ==> x1 IN ring_carrier f
                        ==> ring_sub f
                            (ring_mul f m' (ring_sub f x1 x1))
                            y1 =
                            y3'
                        ==> ring_sub f (ring_pow f m' 2)
                            (ring_add f x1 x2) =
                            x1
                        ==> F [877]
                        proof
                          assume ring_sub f
                                 (ring_mul f m'' (ring_sub f x3 x3''))
                                 y3 =
                                 y3'' [878];
                          assume ring_sub f (ring_pow f m'' 2)
                                 (ring_add f x3 x2) =
                                 x3'' [879];
                          assume ring_div f (ring_sub f y2 y3)
                                 (ring_sub f x2 x3) =
                                 m'' [880];
                          assume ~(x3 = x2) [881];
                          assume ~(y1 = y3') [882];
                          assume ring_pow f y2 2 =
                                 ring_add f (ring_pow f x2 3)
                                 (ring_add f (ring_mul f a x2) b) [883];
                          assume y2 IN ring_carrier f [884];
                          assume x2 IN ring_carrier f [885];
                          assume ring_pow f y1 2 =
                                 ring_add f (ring_pow f x1 3)
                                 (ring_add f (ring_mul f a x1) b) [886];
                          assume y1 IN ring_carrier f [887];
                          assume x1 IN ring_carrier f [888];
                          assume ring_sub f
                                 (ring_mul f m' (ring_sub f x1 x1))
                                 y1 =
                                 y3' [889];
                          assume ring_sub f (ring_pow f m' 2)
                                 (ring_add f x1 x2) =
                                 x1 [890];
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
                              ==> y3' IN ring_carrier f
                              ==> m'' IN ring_carrier f
                              ==> x3'' IN ring_carrier f
                              ==> y3'' IN ring_carrier f
                              ==> ~num_divides (ring_char f) 36 [891]
                          proof
                            let z'''''' z''''' z'''' z''' z'' z' z be A;
                            assume z'''''' IN ring_carrier f [892];
                            assume z''''' IN ring_carrier f [893];
                            assume z'''' IN ring_carrier f [894];
                            assume z''' IN ring_carrier f [895];
                            assume z'' IN ring_carrier f [896];
                            assume z' IN ring_carrier f [897];
                            assume z IN ring_carrier f [898];
                            assume m IN ring_carrier f [899];
                            assume x3 IN ring_carrier f [900];
                            assume y3 IN ring_carrier f [901];
                            assume m' IN ring_carrier f [902];
                            assume y3' IN ring_carrier f [903];
                            assume m'' IN ring_carrier f [904];
                            assume x3'' IN ring_carrier f [905];
                            assume y3'' IN ring_carrier f [906];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,888,887,885,884,906,905,904,903,902,901,900,899,898,897,896,895,894,893,892;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,675,674,682,681,680,679,890,889,888,887,886,885,884,883,882,881,880,879,878,891;
                        F [907]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,872,871,870,876,875,874,877;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,872,871,870,876,875,874,907;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,872,871,870,873;
                    y3 = y2 /\ ~(y3 = ring_0 f)
                    ==> x3 = x2
                    ==> ~(x1 = x3')
                    ==> (let m =
                             ring_div f (ring_sub f y3' y1)
                             (ring_sub f x3' x1) in
                         let x3 =
                             ring_sub f (ring_pow f m 2)
                             (ring_add f x1 x3') in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x1 x3))
                             y1 in
                         SOME (x3,y3)) =
                        (let m =
                             ring_div f
                             (ring_add f
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x2 2))
                             a)
                             (ring_mul f (ring_of_num f 2) y2) in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_mul f (ring_of_num f 2) x2) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x2 x3'))
                             y2 in
                         SOME (x3',y3)) [908]
                    proof
                      assume y3 = y2 /\ ~(y3 = ring_0 f) [909];
                      assume x3 = x2 [910];
                      assume ~(x1 = x3') [911];
                      !m''' m'' x3''' y3''' x3'' y3''.
                          ring_sub f
                          (ring_mul f m''' (ring_sub f x1 x3'''))
                          y1 =
                          y3'''
                          ==> ring_sub f (ring_pow f m''' 2)
                              (ring_add f x1 x3') =
                              x3'''
                          ==> ring_div f (ring_sub f y3' y1)
                              (ring_sub f x3' x1) =
                              m'''
                          ==> ring_sub f
                              (ring_mul f m'' (ring_sub f x2 x3''))
                              y2 =
                              y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_mul f (ring_of_num f 2) x2) =
                              x3''
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x2 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y2) =
                              m''
                          ==> SOME (x3''',y3''') = SOME (x3'',y3'') [912]
                      proof
                        let m''' m'' x3''' y3''' x3'' y3'' be A;
                        assume ring_sub f
                               (ring_mul f m''' (ring_sub f x1 x3'''))
                               y1 =
                               y3''' [913];
                        assume ring_sub f (ring_pow f m''' 2)
                               (ring_add f x1 x3') =
                               x3''' [914];
                        assume ring_div f (ring_sub f y3' y1)
                               (ring_sub f x3' x1) =
                               m''' [915];
                        assume ring_sub f
                               (ring_mul f m'' (ring_sub f x2 x3''))
                               y2 =
                               y3'' [916];
                        assume ring_sub f (ring_pow f m'' 2)
                               (ring_mul f (ring_of_num f 2) x2) =
                               x3'' [917];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x2 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y2) =
                               m'' [918];
                        ~(y3 = ring_0 f) ==> y3 = y2 ==> x3''' = x3'' [919]
                        proof
                          assume ~(y3 = ring_0 f) [920];
                          assume y3 = y2 [921];
                          ~(y3 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m''' (ring_sub f x1 x3'''))
                              y1 =
                              y3'''
                          ==> ring_sub f (ring_pow f m''' 2)
                              (ring_add f x1 x3') =
                              x3'''
                          ==> ring_div f (ring_sub f y3' y1)
                              (ring_sub f x3' x1) =
                              m'''
                          ==> ring_sub f
                              (ring_mul f m'' (ring_sub f x3 x3''))
                              y3 =
                              y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_mul f (ring_of_num f 2) x3) =
                              x3''
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x3 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m''
                          ==> ~(x1 = x3')
                          ==> ring_pow f y3 2 =
                              ring_add f (ring_pow f x3 3)
                              (ring_add f (ring_mul f a x3) b)
                          ==> y3 IN ring_carrier f
                          ==> x3 IN ring_carrier f
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x3'))
                              y1 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f x1 x3) =
                              x3'
                          ==> ring_div f (ring_sub f y3 y1)
                              (ring_sub f x3 x1) =
                              m'
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> ~(y1 = ring_0 f)
                          ==> ~(x1 = x3)
                          ==> x3''' = x3'' [922]
                          proof
                            assume ~(y3 = ring_0 f) [923];
                            assume ring_sub f
                                   (ring_mul f m'''
                                   (ring_sub f x1 x3'''))
                                   y1 =
                                   y3''' [924];
                            assume ring_sub f (ring_pow f m''' 2)
                                   (ring_add f x1 x3') =
                                   x3''' [925];
                            assume ring_div f (ring_sub f y3' y1)
                                   (ring_sub f x3' x1) =
                                   m''' [926];
                            assume ring_sub f
                                   (ring_mul f m''
                                   (ring_sub f x3 x3''))
                                   y3 =
                                   y3'' [927];
                            assume ring_sub f (ring_pow f m'' 2)
                                   (ring_mul f (ring_of_num f 2) x3) =
                                   x3'' [928];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x3 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) =
                                   m'' [929];
                            assume ~(x1 = x3') [930];
                            assume ring_pow f y3 2 =
                                   ring_add f (ring_pow f x3 3)
                                   (ring_add f (ring_mul f a x3) b) [931];
                            assume y3 IN ring_carrier f [932];
                            assume x3 IN ring_carrier f [933];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [934];
                            assume y1 IN ring_carrier f [935];
                            assume x1 IN ring_carrier f [936];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x3'))
                                   y1 =
                                   y3' [937];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_add f x1 x3) =
                                   x3' [938];
                            assume ring_div f (ring_sub f y3 y1)
                                   (ring_sub f x3 x1) =
                                   m' [939];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3))
                                   y1 =
                                   y3 [940];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3 [941];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [942];
                            assume ~(y1 = ring_0 f) [943];
                            assume ~(x1 = x3) [944];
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
                                ==> m IN ring_carrier f
                                ==> m' IN ring_carrier f
                                ==> x3' IN ring_carrier f
                                ==> y3' IN ring_carrier f
                                ==> m'' IN ring_carrier f
                                ==> x3'' IN ring_carrier f
                                ==> y3'' IN ring_carrier f
                                ==> m''' IN ring_carrier f
                                ==> x3''' IN ring_carrier f
                                ==> y3''' IN ring_carrier f
                                ==> ~num_divides (ring_char f) 96 [945]
                            proof
                              let z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                              assume z'''''''' IN ring_carrier f [946];
                              assume z''''''' IN ring_carrier f [947];
                              assume z'''''' IN ring_carrier f [948];
                              assume z''''' IN ring_carrier f [949];
                              assume z'''' IN ring_carrier f [950];
                              assume z''' IN ring_carrier f [951];
                              assume z'' IN ring_carrier f [952];
                              assume z' IN ring_carrier f [953];
                              assume z IN ring_carrier f [954];
                              assume m IN ring_carrier f [955];
                              assume m' IN ring_carrier f [956];
                              assume x3' IN ring_carrier f [957];
                              assume y3' IN ring_carrier f [958];
                              assume m'' IN ring_carrier f [959];
                              assume x3'' IN ring_carrier f [960];
                              assume y3'' IN ring_carrier f [961];
                              assume m''' IN ring_carrier f [962];
                              assume x3''' IN ring_carrier f [963];
                              assume y3''' IN ring_carrier f [964];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,936,935,933,932,964,963,962,961,960,959,958,957,956,955,954,953,952,951,950,949,948,947,946;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,944,943,942,941,940,939,938,937,936,935,934,933,932,931,930,929,928,927,926,925,924,923,945;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,911,910,918,917,916,915,914,913,921,920,922;
                        x3''' = x3'' [965]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,911,910,909,918,917,916,915,914,913,919;
                        ~(y3 = ring_0 f) ==> y3 = y2 ==> y3''' = y3'' [966]
                        proof
                          assume ~(y3 = ring_0 f) [967];
                          assume y3 = y2 [968];
                          ~(y3 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m''' (ring_sub f x1 x3'''))
                              y1 =
                              y3'''
                          ==> ring_sub f (ring_pow f m''' 2)
                              (ring_add f x1 x3') =
                              x3'''
                          ==> ring_div f (ring_sub f y3' y1)
                              (ring_sub f x3' x1) =
                              m'''
                          ==> ring_sub f
                              (ring_mul f m'' (ring_sub f x3 x3''))
                              y3 =
                              y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_mul f (ring_of_num f 2) x3) =
                              x3''
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x3 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m''
                          ==> ~(x1 = x3')
                          ==> ring_pow f y3 2 =
                              ring_add f (ring_pow f x3 3)
                              (ring_add f (ring_mul f a x3) b)
                          ==> y3 IN ring_carrier f
                          ==> x3 IN ring_carrier f
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x3'))
                              y1 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f x1 x3) =
                              x3'
                          ==> ring_div f (ring_sub f y3 y1)
                              (ring_sub f x3 x1) =
                              m'
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> ~(y1 = ring_0 f)
                          ==> ~(x1 = x3)
                          ==> y3''' = y3'' [969]
                          proof
                            assume ~(y3 = ring_0 f) [970];
                            assume ring_sub f
                                   (ring_mul f m'''
                                   (ring_sub f x1 x3'''))
                                   y1 =
                                   y3''' [971];
                            assume ring_sub f (ring_pow f m''' 2)
                                   (ring_add f x1 x3') =
                                   x3''' [972];
                            assume ring_div f (ring_sub f y3' y1)
                                   (ring_sub f x3' x1) =
                                   m''' [973];
                            assume ring_sub f
                                   (ring_mul f m''
                                   (ring_sub f x3 x3''))
                                   y3 =
                                   y3'' [974];
                            assume ring_sub f (ring_pow f m'' 2)
                                   (ring_mul f (ring_of_num f 2) x3) =
                                   x3'' [975];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x3 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) =
                                   m'' [976];
                            assume ~(x1 = x3') [977];
                            assume ring_pow f y3 2 =
                                   ring_add f (ring_pow f x3 3)
                                   (ring_add f (ring_mul f a x3) b) [978];
                            assume y3 IN ring_carrier f [979];
                            assume x3 IN ring_carrier f [980];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [981];
                            assume y1 IN ring_carrier f [982];
                            assume x1 IN ring_carrier f [983];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x3'))
                                   y1 =
                                   y3' [984];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_add f x1 x3) =
                                   x3' [985];
                            assume ring_div f (ring_sub f y3 y1)
                                   (ring_sub f x3 x1) =
                                   m' [986];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3))
                                   y1 =
                                   y3 [987];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3 [988];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [989];
                            assume ~(y1 = ring_0 f) [990];
                            assume ~(x1 = x3) [991];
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
                                ==> m IN ring_carrier f
                                ==> m' IN ring_carrier f
                                ==> x3' IN ring_carrier f
                                ==> y3' IN ring_carrier f
                                ==> m'' IN ring_carrier f
                                ==> x3'' IN ring_carrier f
                                ==> y3'' IN ring_carrier f
                                ==> m''' IN ring_carrier f
                                ==> x3''' IN ring_carrier f
                                ==> y3''' IN ring_carrier f
                                ==> ~num_divides (ring_char f) 576 [992]
                            proof
                              let z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                              assume z'''''''' IN ring_carrier f [993];
                              assume z''''''' IN ring_carrier f [994];
                              assume z'''''' IN ring_carrier f [995];
                              assume z''''' IN ring_carrier f [996];
                              assume z'''' IN ring_carrier f [997];
                              assume z''' IN ring_carrier f [998];
                              assume z'' IN ring_carrier f [999];
                              assume z' IN ring_carrier f [1000];
                              assume z IN ring_carrier f [1001];
                              assume m IN ring_carrier f [1002];
                              assume m' IN ring_carrier f [1003];
                              assume x3' IN ring_carrier f [1004];
                              assume y3' IN ring_carrier f [1005];
                              assume m'' IN ring_carrier f [1006];
                              assume x3'' IN ring_carrier f [1007];
                              assume y3'' IN ring_carrier f [1008];
                              assume m''' IN ring_carrier f [1009];
                              assume x3''' IN ring_carrier f [1010];
                              assume y3''' IN ring_carrier f [1011];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,983,982,980,979,1011,1010,1009,1008,1007,1006,1005,1004,1003,1002,1001,1000,999,998,997,996,995,994,993;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,991,990,989,988,987,986,985,984,983,982,981,980,979,978,977,976,975,974,973,972,971,970,992;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,911,910,918,917,916,915,914,913,968,967,969;
                        y3''' = y3'' [1012]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,911,910,909,918,917,916,915,914,913,966;
                        x3''' = x3'' /\ y3''' = y3'' [1013]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,911,910,909,918,917,916,915,914,913,965,1012;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,911,910,909,918,917,916,915,914,913,1013;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,911,910,909,912;
                    ~(y3 = y2 /\ ~(y3 = ring_0 f))
                    ==> x3 = x2
                    ==> ~(x1 = x3')
                    ==> (let m =
                             ring_div f (ring_sub f y3' y1)
                             (ring_sub f x3' x1) in
                         let x3 =
                             ring_sub f (ring_pow f m 2)
                             (ring_add f x1 x3') in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x1 x3))
                             y1 in
                         SOME (x3,y3)) =
                        NONE [1014]
                    proof
                      assume ~(y3 = y2 /\ ~(y3 = ring_0 f)) [1015];
                      assume x3 = x2 [1016];
                      assume ~(x1 = x3') [1017];
                      !m'' x3'' y3''.
                          ring_sub f
                          (ring_mul f m'' (ring_sub f x1 x3''))
                          y1 =
                          y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_add f x1 x3') =
                              x3''
                          ==> ring_div f (ring_sub f y3' y1)
                              (ring_sub f x3' x1) =
                              m''
                          ==> SOME (x3'',y3'') = NONE [1018]
                      proof
                        let m'' x3'' y3'' be A;
                        assume ring_sub f
                               (ring_mul f m'' (ring_sub f x1 x3''))
                               y1 =
                               y3'' [1019];
                        assume ring_sub f (ring_pow f m'' 2)
                               (ring_add f x1 x3') =
                               x3'' [1020];
                        assume ring_div f (ring_sub f y3' y1)
                               (ring_sub f x3' x1) =
                               m'' [1021];
                        ring_sub f
                        (ring_mul f m'' (ring_sub f x1 x3''))
                        y1 =
                        y3''
                        ==> ring_sub f (ring_pow f m'' 2)
                            (ring_add f x1 x3') =
                            x3''
                        ==> ring_div f (ring_sub f y3' y1)
                            (ring_sub f x3' x1) =
                            m''
                        ==> ~(y3 = y2 /\ ~(y3 = ring_0 f))
                        ==> ~(x1 = x3')
                        ==> ring_pow f y2 2 =
                            ring_add f (ring_pow f x3 3)
                            (ring_add f (ring_mul f a x3) b)
                        ==> y2 IN ring_carrier f
                        ==> x3 IN ring_carrier f
                        ==> ring_pow f y1 2 =
                            ring_add f (ring_pow f x1 3)
                            (ring_add f (ring_mul f a x1) b)
                        ==> y1 IN ring_carrier f
                        ==> x1 IN ring_carrier f
                        ==> ring_sub f
                            (ring_mul f m' (ring_sub f x1 x3'))
                            y1 =
                            y3'
                        ==> ring_sub f (ring_pow f m' 2)
                            (ring_add f x1 x3) =
                            x3'
                        ==> ring_div f (ring_sub f y2 y1)
                            (ring_sub f x3 x1) =
                            m'
                        ==> ring_sub f
                            (ring_mul f m (ring_sub f x1 x3))
                            y1 =
                            y3
                        ==> ring_sub f (ring_pow f m 2)
                            (ring_mul f (ring_of_num f 2) x1) =
                            x3
                        ==> ring_div f
                            (ring_add f
                             (ring_mul f (ring_of_num f 3)
                             (ring_pow f x1 2))
                            a)
                            (ring_mul f (ring_of_num f 2) y1) =
                            m
                        ==> ~(y1 = ring_0 f)
                        ==> ~(x1 = x3)
                        ==> F [1022]
                        proof
                          assume ring_sub f
                                 (ring_mul f m'' (ring_sub f x1 x3''))
                                 y1 =
                                 y3'' [1023];
                          assume ring_sub f (ring_pow f m'' 2)
                                 (ring_add f x1 x3') =
                                 x3'' [1024];
                          assume ring_div f (ring_sub f y3' y1)
                                 (ring_sub f x3' x1) =
                                 m'' [1025];
                          assume ~(y3 = y2 /\ ~(y3 = ring_0 f)) [1026];
                          assume ~(x1 = x3') [1027];
                          assume ring_pow f y2 2 =
                                 ring_add f (ring_pow f x3 3)
                                 (ring_add f (ring_mul f a x3) b) [1028];
                          assume y2 IN ring_carrier f [1029];
                          assume x3 IN ring_carrier f [1030];
                          assume ring_pow f y1 2 =
                                 ring_add f (ring_pow f x1 3)
                                 (ring_add f (ring_mul f a x1) b) [1031];
                          assume y1 IN ring_carrier f [1032];
                          assume x1 IN ring_carrier f [1033];
                          assume ring_sub f
                                 (ring_mul f m' (ring_sub f x1 x3'))
                                 y1 =
                                 y3' [1034];
                          assume ring_sub f (ring_pow f m' 2)
                                 (ring_add f x1 x3) =
                                 x3' [1035];
                          assume ring_div f (ring_sub f y2 y1)
                                 (ring_sub f x3 x1) =
                                 m' [1036];
                          assume ring_sub f
                                 (ring_mul f m (ring_sub f x1 x3))
                                 y1 =
                                 y3 [1037];
                          assume ring_sub f (ring_pow f m 2)
                                 (ring_mul f (ring_of_num f 2) x1) =
                                 x3 [1038];
                          assume ring_div f
                                 (ring_add f
                                  (ring_mul f (ring_of_num f 3)
                                  (ring_pow f x1 2))
                                 a)
                                 (ring_mul f (ring_of_num f 2) y1) =
                                 m [1039];
                          assume ~(y1 = ring_0 f) [1040];
                          assume ~(x1 = x3) [1041];
                          !z''''' z'''' z''' z'' z' z.
                              z''''' IN ring_carrier f
                              ==> z'''' IN ring_carrier f
                              ==> z''' IN ring_carrier f
                              ==> z'' IN ring_carrier f
                              ==> z' IN ring_carrier f
                              ==> z IN ring_carrier f
                              ==> m IN ring_carrier f
                              ==> y3 IN ring_carrier f
                              ==> m' IN ring_carrier f
                              ==> x3' IN ring_carrier f
                              ==> y3' IN ring_carrier f
                              ==> m'' IN ring_carrier f
                              ==> x3'' IN ring_carrier f
                              ==> y3'' IN ring_carrier f
                              ==> ~num_divides (ring_char f) 10077696 [1042]
                          proof
                            let z''''' z'''' z''' z'' z' z be A;
                            assume z''''' IN ring_carrier f [1043];
                            assume z'''' IN ring_carrier f [1044];
                            assume z''' IN ring_carrier f [1045];
                            assume z'' IN ring_carrier f [1046];
                            assume z' IN ring_carrier f [1047];
                            assume z IN ring_carrier f [1048];
                            assume m IN ring_carrier f [1049];
                            assume y3 IN ring_carrier f [1050];
                            assume m' IN ring_carrier f [1051];
                            assume x3' IN ring_carrier f [1052];
                            assume y3' IN ring_carrier f [1053];
                            assume m'' IN ring_carrier f [1054];
                            assume x3'' IN ring_carrier f [1055];
                            assume y3'' IN ring_carrier f [1056];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,1033,1032,1030,1029,1056,1055,1054,1053,1052,1051,1050,1049,1048,1047,1046,1045,1044,1043;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1041,1040,1039,1038,1037,1036,1035,1034,1033,1032,1031,1030,1029,1028,1027,1026,1025,1024,1023,1042;
                        F [1057]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,1017,1016,1015,1021,1020,1019,1022;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,1017,1016,1015,1021,1020,1019,1057;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,1017,1016,1015,1018;
                    ~(x3 = x2)
                    ==> ~(x1 = x3')
                    ==> (let m =
                             ring_div f (ring_sub f y3' y1)
                             (ring_sub f x3' x1) in
                         let x3 =
                             ring_sub f (ring_pow f m 2)
                             (ring_add f x1 x3') in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x1 x3))
                             y1 in
                         SOME (x3,y3)) =
                        (let m =
                             ring_div f (ring_sub f y2 y3)
                             (ring_sub f x2 x3) in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_add f x3 x2) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3 x3'))
                             y3 in
                         SOME (x3',y3)) [1058]
                    proof
                      assume ~(x3 = x2) [1059];
                      assume ~(x1 = x3') [1060];
                      !m''' m'' x3''' y3''' x3'' y3''.
                          ring_sub f
                          (ring_mul f m''' (ring_sub f x1 x3'''))
                          y1 =
                          y3'''
                          ==> ring_sub f (ring_pow f m''' 2)
                              (ring_add f x1 x3') =
                              x3'''
                          ==> ring_div f (ring_sub f y3' y1)
                              (ring_sub f x3' x1) =
                              m'''
                          ==> ring_sub f
                              (ring_mul f m'' (ring_sub f x3 x3''))
                              y3 =
                              y3''
                          ==> ring_sub f (ring_pow f m'' 2)
                              (ring_add f x3 x2) =
                              x3''
                          ==> ring_div f (ring_sub f y2 y3)
                              (ring_sub f x2 x3) =
                              m''
                          ==> SOME (x3''',y3''') = SOME (x3'',y3'') [1061]
                      proof
                        let m''' m'' x3''' y3''' x3'' y3'' be A;
                        assume ring_sub f
                               (ring_mul f m''' (ring_sub f x1 x3'''))
                               y1 =
                               y3''' [1062];
                        assume ring_sub f (ring_pow f m''' 2)
                               (ring_add f x1 x3') =
                               x3''' [1063];
                        assume ring_div f (ring_sub f y3' y1)
                               (ring_sub f x3' x1) =
                               m''' [1064];
                        assume ring_sub f
                               (ring_mul f m'' (ring_sub f x3 x3''))
                               y3 =
                               y3'' [1065];
                        assume ring_sub f (ring_pow f m'' 2)
                               (ring_add f x3 x2) =
                               x3'' [1066];
                        assume ring_div f (ring_sub f y2 y3)
                               (ring_sub f x2 x3) =
                               m'' [1067];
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
                            ==> m IN ring_carrier f
                            ==> x3 IN ring_carrier f
                            ==> y3 IN ring_carrier f
                            ==> m' IN ring_carrier f
                            ==> x3' IN ring_carrier f
                            ==> y3' IN ring_carrier f
                            ==> m'' IN ring_carrier f
                            ==> x3'' IN ring_carrier f
                            ==> y3'' IN ring_carrier f
                            ==> m''' IN ring_carrier f
                            ==> x3''' IN ring_carrier f
                            ==> y3''' IN ring_carrier f
                            ==> ~num_divides (ring_char f) 288 [1068]
                        proof
                          let z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                          assume z'''''''' IN ring_carrier f [1069];
                          assume z''''''' IN ring_carrier f [1070];
                          assume z'''''' IN ring_carrier f [1071];
                          assume z''''' IN ring_carrier f [1072];
                          assume z'''' IN ring_carrier f [1073];
                          assume z''' IN ring_carrier f [1074];
                          assume z'' IN ring_carrier f [1075];
                          assume z' IN ring_carrier f [1076];
                          assume z IN ring_carrier f [1077];
                          assume m IN ring_carrier f [1078];
                          assume x3 IN ring_carrier f [1079];
                          assume y3 IN ring_carrier f [1080];
                          assume m' IN ring_carrier f [1081];
                          assume x3' IN ring_carrier f [1082];
                          assume y3' IN ring_carrier f [1083];
                          assume m'' IN ring_carrier f [1084];
                          assume x3'' IN ring_carrier f [1085];
                          assume y3'' IN ring_carrier f [1086];
                          assume m''' IN ring_carrier f [1087];
                          assume x3''' IN ring_carrier f [1088];
                          assume y3''' IN ring_carrier f [1089];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,689,688,686,685,1089,1088,1087,1086,1085,1084,1083,1082,1081,1080,1079,1078,1077,1076,1075,1074,1073,1072,1071,1070,1069;
                        x3''' = x3'' [1090]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,1060,1059,1067,1066,1065,1064,1063,1062,1068;
                        y3''' = y3'' [1091]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,1060,1059,1067,1066,1065,1064,1063,1062,1068;
                        x3''' = x3'' /\ y3''' = y3'' [1092]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,1060,1059,1067,1066,1065,1064,1063,1062,1090,1091;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,1060,1059,1067,1066,1065,1064,1063,1062,1092;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,1060,1059,1061;
                    (if x1 = x3'
                     then if y1 = y3' /\ ~(y1 = ring_0 f)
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
                                   ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3))
                                   y1 in
                               SOME (x3,y3)
                          else NONE
                     else let m =
                              ring_div f (ring_sub f y3' y1)
                              (ring_sub f x3' x1) in
                          let x3 =
                              ring_sub f (ring_pow f m 2)
                              (ring_add f x1 x3') in
                          let y3 =
                              ring_sub f
                              (ring_mul f m (ring_sub f x1 x3))
                              y1 in
                          SOME (x3,y3)) =
                    (if x3 = x2
                     then if y3 = y2 /\ ~(y3 = ring_0 f)
                          then let m =
                                   ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x3 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) in
                               let x3' =
                                   ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x3) in
                               let y3 =
                                   ring_sub f
                                   (ring_mul f m (ring_sub f x3 x3'))
                                   y3 in
                               SOME (x3',y3)
                          else NONE
                     else let m =
                              ring_div f (ring_sub f y2 y3)
                              (ring_sub f x2 x3) in
                          let x3' =
                              ring_sub f (ring_pow f m 2)
                              (ring_add f x3 x2) in
                          let y3 =
                              ring_sub f
                              (ring_mul f m (ring_sub f x3 x3'))
                              y3 in
                          SOME (x3',y3)) [1093]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 8 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,690,752,779,822,869,908,1014,1058;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,675,674,682,681,680,679,678,677,689,688,687,686,685,684,1093;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,675,674,682,681,680,679,678,677,683;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,675,674,676;
              y1 = ring_0 f
              ==> ~(x1 = x2)
              ==> (x1 IN ring_carrier f /\
                   ring_0 f IN ring_carrier f /\
                   ring_pow f (ring_0 f) 2 =
                   ring_add f (ring_pow f x1 3)
                   (ring_add f (ring_mul f a x1) b)) /\
                  x2 IN ring_carrier f /\
                  y2 IN ring_carrier f /\
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> weierstrass_add (f,a,b) (SOME (x1,ring_0 f))
                  (let m =
                       ring_div f (ring_sub f y2 (ring_0 f))
                       (ring_sub f x2 x1) in
                   let x3 =
                       ring_sub f (ring_pow f m 2) (ring_add f x1 x2) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x1 x3))
                       (ring_0 f) in
                   SOME (x3,y3)) =
                  weierstrass_add (f,a,b) NONE (SOME (x2,y2)) [1094]
              proof
                assume y1 = ring_0 f [1095];
                assume ~(x1 = x2) [1096];
                !m x3 y3.
                    ring_sub f (ring_mul f m (ring_sub f x1 x3))
                    (ring_0 f) =
                    y3
                    ==> ring_sub f (ring_pow f m 2) (ring_add f x1 x2) =
                        x3
                    ==> ring_div f (ring_sub f y2 (ring_0 f))
                        (ring_sub f x2 x1) =
                        m
                    ==> (x1 IN ring_carrier f /\
                         ring_0 f IN ring_carrier f /\
                         ring_pow f (ring_0 f) 2 =
                         ring_add f (ring_pow f x1 3)
                         (ring_add f (ring_mul f a x1) b)) /\
                        x2 IN ring_carrier f /\
                        y2 IN ring_carrier f /\
                        ring_pow f y2 2 =
                        ring_add f (ring_pow f x2 3)
                        (ring_add f (ring_mul f a x2) b)
                    ==> weierstrass_add (f,a,b) (SOME (x1,ring_0 f))
                        (SOME (x3,y3)) =
                        weierstrass_add (f,a,b) NONE (SOME (x2,y2)) [1097]
                proof
                  let m x3 y3 be A;
                  assume ring_sub f (ring_mul f m (ring_sub f x1 x3))
                         (ring_0 f) =
                         y3 [1098];
                  assume ring_sub f (ring_pow f m 2) (ring_add f x1 x2) =
                         x3 [1099];
                  assume ring_div f (ring_sub f y2 (ring_0 f))
                         (ring_sub f x2 x1) =
                         m [1100];
                  ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
                  ==> y2 IN ring_carrier f
                  ==> x2 IN ring_carrier f
                  ==> ring_pow f (ring_0 f) 2 =
                      ring_add f (ring_pow f x1 3)
                      (ring_add f (ring_mul f a x1) b)
                  ==> ring_0 f IN ring_carrier f
                  ==> x1 IN ring_carrier f
                  ==> weierstrass_add (f,a,b) (SOME (x1,ring_0 f))
                      (SOME (x3,y3)) =
                      weierstrass_add (f,a,b) NONE (SOME (x2,y2)) [1101]
                  proof
                    assume ring_pow f y2 2 =
                           ring_add f (ring_pow f x2 3)
                           (ring_add f (ring_mul f a x2) b) [1102];
                    assume y2 IN ring_carrier f [1103];
                    assume x2 IN ring_carrier f [1104];
                    assume ring_pow f (ring_0 f) 2 =
                           ring_add f (ring_pow f x1 3)
                           (ring_add f (ring_mul f a x1) b) [1105];
                    assume ring_0 f IN ring_carrier f [1106];
                    assume x1 IN ring_carrier f [1107];
                    x1 = x3 ==> NONE = SOME (x2,y2) [1108]
                    proof
                      assume x1 = x3 [1109];
                      ring_pow f y2 2 =
                      ring_add f (ring_pow f x2 3)
                      (ring_add f (ring_mul f a x2) b)
                      ==> y2 IN ring_carrier f
                      ==> x2 IN ring_carrier f
                      ==> ring_pow f (ring_0 f) 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> ring_0 f IN ring_carrier f
                      ==> x1 IN ring_carrier f
                      ==> ring_sub f (ring_mul f m (ring_sub f x1 x1))
                          (ring_0 f) =
                          y3
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_add f x1 x2) =
                          x1
                      ==> F [1110]
                      proof
                        assume ring_pow f y2 2 =
                               ring_add f (ring_pow f x2 3)
                               (ring_add f (ring_mul f a x2) b) [1111];
                        assume y2 IN ring_carrier f [1112];
                        assume x2 IN ring_carrier f [1113];
                        assume ring_pow f (ring_0 f) 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [1114];
                        assume ring_0 f IN ring_carrier f [1115];
                        assume x1 IN ring_carrier f [1116];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x1 x1))
                               (ring_0 f) =
                               y3 [1117];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_add f x1 x2) =
                               x1 [1118];
                        !z'' z' z.
                            z'' IN ring_carrier f
                            ==> z' IN ring_carrier f
                            ==> z IN ring_carrier f
                            ==> y1 IN ring_carrier f
                            ==> m IN ring_carrier f
                            ==> y3 IN ring_carrier f
                            ==> ~num_divides (ring_char f) 36 [1119]
                        proof
                          let z'' z' z be A;
                          assume z'' IN ring_carrier f [1120];
                          assume z' IN ring_carrier f [1121];
                          assume z IN ring_carrier f [1122];
                          assume y1 IN ring_carrier f [1123];
                          assume m IN ring_carrier f [1124];
                          assume y3 IN ring_carrier f [1125];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,10,9,1116,1115,1113,1112,1125,1124,1123,1122,1121,1120;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1096,1095,1100,1118,1117,1116,1115,1114,1113,1112,1111,1119;
                      F [1126]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,1096,1095,1100,1099,1098,1107,1106,1105,1104,1103,1102,1109,1110;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,1096,1095,1100,1099,1098,1107,1106,1105,1104,1103,1102,1109,1126;
                    ~(x1 = x3)
                    ==> (let m =
                             ring_div f (ring_sub f y3 (ring_0 f))
                             (ring_sub f x3 x1) in
                         let x3 =
                             ring_sub f (ring_pow f m 2)
                             (ring_add f x1 x3) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x1 x3))
                             (ring_0 f) in
                         SOME (x3,y3)) =
                        SOME (x2,y2) [1127]
                    proof
                      assume ~(x1 = x3) [1128];
                      !m' x3' y3'.
                          ring_sub f
                          (ring_mul f m' (ring_sub f x1 x3'))
                          (ring_0 f) =
                          y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f x1 x3) =
                              x3'
                          ==> ring_div f (ring_sub f y3 (ring_0 f))
                              (ring_sub f x3 x1) =
                              m'
                          ==> SOME (x3',y3') = SOME (x2,y2) [1129]
                      proof
                        let m' x3' y3' be A;
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f x1 x3'))
                               (ring_0 f) =
                               y3' [1130];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_add f x1 x3) =
                               x3' [1131];
                        assume ring_div f (ring_sub f y3 (ring_0 f))
                               (ring_sub f x3 x1) =
                               m' [1132];
                        x3' = x2 [1133]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1096,1095,1100,1099,1098,1107,1106,1105,1104,1103,1102,1128,1132,1131,1130;
                        y3' = y2 [1134]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1096,1095,1100,1099,1098,1107,1106,1105,1104,1103,1102,1128,1132,1131,1130;
                        x3' = x2 /\ y3' = y2 [1135]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,1096,1095,1100,1099,1098,1107,1106,1105,1104,1103,1102,1128,1132,1131,1130,1133,1134;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,1096,1095,1100,1099,1098,1107,1106,1105,1104,1103,1102,1128,1132,1131,1130,1135;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,1096,1095,1100,1099,1098,1107,1106,1105,1104,1103,1102,1128,1129;
                    (if x1 = x3
                     then NONE
                     else let m =
                              ring_div f (ring_sub f y3 (ring_0 f))
                              (ring_sub f x3 x1) in
                          let x3 =
                              ring_sub f (ring_pow f m 2)
                              (ring_add f x1 x3) in
                          let y3 =
                              ring_sub f
                              (ring_mul f m (ring_sub f x1 x3))
                              (ring_0 f) in
                          SOME (x3,y3)) =
                    SOME (x2,y2) [1136]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,5,4,11,10,9,1096,1095,1100,1099,1098,1107,1106,1105,1104,1103,1102,1108,1127;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,1096,1095,1100,1099,1098,1107,1106,1105,1104,1103,1102,1136;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,1096,1095,1100,1099,1098,1101;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,1096,1095,1097;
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
              ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                  (if x1 = x2
                   then if y1 = y2 /\ ~(y1 = ring_0 f)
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
                                 ring_sub f
                                 (ring_mul f m (ring_sub f x1 x3))
                                 y1 in
                             SOME (x3,y3)
                        else NONE
                   else let m =
                            ring_div f (ring_sub f y2 y1)
                            (ring_sub f x2 x1) in
                        let x3 =
                            ring_sub f (ring_pow f m 2)
                            (ring_add f x1 x2) in
                        let y3 =
                            ring_sub f
                            (ring_mul f m (ring_sub f x1 x3))
                            y1 in
                        SOME (x3,y3)) =
                  weierstrass_add (f,a,b)
                  (if ~(y1 = ring_0 f)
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
                            ring_sub f
                            (ring_mul f m (ring_sub f x1 x3))
                            y1 in
                        SOME (x3,y3)
                   else NONE)
                  (SOME (x2,y2)) [1137]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 5 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,5,4,11,10,9,380,545,655,673,1094;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,1137;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRY (MAP_EVERY X_GEN_TAC [parse_term "x2:A"; parse_term "y2:A"])),6,5,4,11,10,9,379;
          !p1 p2 p1' p2'.
              weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
              weierstrass_curve (f,a,b) (SOME (p1',p2'))
              ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                  (weierstrass_add (f,a,b) (SOME (p1,p2))
                  (SOME (p1',p2'))) =
                  weierstrass_add (f,a,b)
                  (weierstrass_add (f,a,b) (SOME (p1,p2))
                  (SOME (p1,p2)))
                  (SOME (p1',p2')) [1138]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x1:A"; parse_term "y1:A"]),6,5,4,11,10,9,378;
          !x1 y1.
              (weierstrass_curve (f,a,b) (SOME (x1,y1))
               ==> weierstrass_add (f,a,b)
                   (weierstrass_neg (f,a,b) (SOME (x1,y1)))
                   (SOME (x1,y1)) =
                   NONE) /\
              (!p1' p2'.
                   weierstrass_curve (f,a,b) (SOME (x1,y1)) /\
                   weierstrass_curve (f,a,b) (SOME (p1',p2'))
                   ==> weierstrass_add (f,a,b)
                       (weierstrass_neg (f,a,b) (SOME (x1,y1)))
                       (weierstrass_add (f,a,b) (SOME (x1,y1))
                       (SOME (p1',p2'))) =
                       SOME (p1',p2')) [1139]
          proof
            let x1 y1 be A;
            ring_neg f y1 = y1 /\ ~(ring_neg f y1 = ring_0 f)
            ==> x1 IN ring_carrier f /\
                y1 IN ring_carrier f /\
                ring_pow f y1 2 =
                ring_add f (ring_pow f x1 3)
                (ring_add f (ring_mul f a x1) b)
            ==> (let m =
                     ring_div f
                     (ring_add f
                      (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                     a)
                     (ring_mul f (ring_of_num f 2) y1) in
                 let x3 =
                     ring_sub f (ring_pow f m 2)
                     (ring_mul f (ring_of_num f 2) x1) in
                 let y3 =
                     ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
                 SOME (x3,y3)) =
                NONE [1140]
            proof
              assume ring_neg f y1 = y1 /\ ~(ring_neg f y1 = ring_0 f) [1141];
              !m x3 y3.
                  ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 = y3
                  ==> ring_sub f (ring_pow f m 2)
                      (ring_mul f (ring_of_num f 2) x1) =
                      x3
                  ==> ring_div f
                      (ring_add f
                       (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                      a)
                      (ring_mul f (ring_of_num f 2) y1) =
                      m
                  ==> x1 IN ring_carrier f /\
                      y1 IN ring_carrier f /\
                      ring_pow f y1 2 =
                      ring_add f (ring_pow f x1 3)
                      (ring_add f (ring_mul f a x1) b)
                  ==> SOME (x3,y3) = NONE [1142]
              proof
                let m x3 y3 be A;
                assume ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 =
                       y3 [1143];
                assume ring_sub f (ring_pow f m 2)
                       (ring_mul f (ring_of_num f 2) x1) =
                       x3 [1144];
                assume ring_div f
                       (ring_add f
                        (ring_mul f (ring_of_num f 3)
                        (ring_pow f x1 2))
                       a)
                       (ring_mul f (ring_of_num f 2) y1) =
                       m [1145];
                ring_pow f y1 2 =
                ring_add f (ring_pow f x1 3)
                (ring_add f (ring_mul f a x1) b)
                ==> y1 IN ring_carrier f
                ==> x1 IN ring_carrier f
                ==> F [1146]
                proof
                  assume ring_pow f y1 2 =
                         ring_add f (ring_pow f x1 3)
                         (ring_add f (ring_mul f a x1) b) [1147];
                  assume y1 IN ring_carrier f [1148];
                  assume x1 IN ring_carrier f [1149];
                  ~(ring_neg f y1 = ring_0 f)
                  ==> ring_neg f y1 = y1
                  ==> F [1150]
                  proof
                    assume ~(ring_neg f y1 = ring_0 f) [1151];
                    assume ring_neg f y1 = y1 [1152];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1145,1144,1143,1149,1148,1147,1152,1151;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,1141,1145,1144,1143,1149,1148,1147,1150;
                ~(x1 IN ring_carrier f /\
                  y1 IN ring_carrier f /\
                  ring_pow f y1 2 =
                  ring_add f (ring_pow f x1 3)
                  (ring_add f (ring_mul f a x1) b)) [1153]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,1141,1145,1144,1143,1146;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,1141,1145,1144,1143,1153;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,1141,1142;
            x1 IN ring_carrier f /\
            y1 IN ring_carrier f /\
            ring_pow f y1 2 =
            ring_add f (ring_pow f x1 3)
            (ring_add f (ring_mul f a x1) b)
            ==> (if ring_neg f y1 = y1 /\ ~(ring_neg f y1 = ring_0 f)
                 then let m =
                          ring_div f
                          (ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                          a)
                          (ring_mul f (ring_of_num f 2)
                          (ring_neg f y1)) in
                      let x3 =
                          ring_sub f (ring_pow f m 2)
                          (ring_mul f (ring_of_num f 2) x1) in
                      let y3 =
                          ring_sub f (ring_mul f m (ring_sub f x1 x3))
                          (ring_neg f y1) in
                      SOME (x3,y3)
                 else NONE) =
                NONE [1154]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,5,4,11,10,9,1140;
            !p1' p2'.
                (x1 IN ring_carrier f /\
                 y1 IN ring_carrier f /\
                 ring_pow f y1 2 =
                 ring_add f (ring_pow f x1 3)
                 (ring_add f (ring_mul f a x1) b)) /\
                p1' IN ring_carrier f /\
                p2' IN ring_carrier f /\
                ring_pow f p2' 2 =
                ring_add f (ring_pow f p1' 3)
                (ring_add f (ring_mul f a p1') b)
                ==> weierstrass_add (f,a,b) (SOME (x1,ring_neg f y1))
                    (if x1 = p1'
                     then if y1 = p2' /\ ~(y1 = ring_0 f)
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
                                   ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3))
                                   y1 in
                               SOME (x3,y3)
                          else NONE
                     else let m =
                              ring_div f (ring_sub f p2' y1)
                              (ring_sub f p1' x1) in
                          let x3 =
                              ring_sub f (ring_pow f m 2)
                              (ring_add f x1 p1') in
                          let y3 =
                              ring_sub f
                              (ring_mul f m (ring_sub f x1 x3))
                              y1 in
                          SOME (x3,y3)) =
                    SOME (p1',p2') [1155]
            proof
              let p1' p2' be A;
              y1 = p2' /\ ~(y1 = ring_0 f)
              ==> x1 = p1'
              ==> p1' IN ring_carrier f /\
                  p2' IN ring_carrier f /\
                  ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f a p1') b)
              ==> weierstrass_add (f,a,b) (SOME (p1',ring_neg f p2'))
                  (let m =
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
                   SOME (x3,y3)) =
                  SOME (p1',p2') [1156]
              proof
                assume y1 = p2' /\ ~(y1 = ring_0 f) [1157];
                assume x1 = p1' [1158];
                !m x3 y3.
                    ring_sub f (ring_mul f m (ring_sub f p1' x3)) p2' =
                    y3
                    ==> ring_sub f (ring_pow f m 2)
                        (ring_mul f (ring_of_num f 2) p1') =
                        x3
                    ==> ring_div f
                        (ring_add f
                         (ring_mul f (ring_of_num f 3)
                         (ring_pow f p1' 2))
                        a)
                        (ring_mul f (ring_of_num f 2) p2') =
                        m
                    ==> p1' IN ring_carrier f /\
                        p2' IN ring_carrier f /\
                        ring_pow f p2' 2 =
                        ring_add f (ring_pow f p1' 3)
                        (ring_add f (ring_mul f a p1') b)
                    ==> weierstrass_add (f,a,b)
                        (SOME (p1',ring_neg f p2'))
                        (SOME (x3,y3)) =
                        SOME (p1',p2') [1159]
                proof
                  let m x3 y3 be A;
                  assume ring_sub f (ring_mul f m (ring_sub f p1' x3))
                         p2' =
                         y3 [1160];
                  assume ring_sub f (ring_pow f m 2)
                         (ring_mul f (ring_of_num f 2) p1') =
                         x3 [1161];
                  assume ring_div f
                         (ring_add f
                          (ring_mul f (ring_of_num f 3)
                          (ring_pow f p1' 2))
                         a)
                         (ring_mul f (ring_of_num f 2) p2') =
                         m [1162];
                  ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f a p1') b)
                  ==> p2' IN ring_carrier f
                  ==> p1' IN ring_carrier f
                  ==> weierstrass_add (f,a,b)
                      (SOME (p1',ring_neg f p2'))
                      (SOME (x3,y3)) =
                      SOME (p1',p2') [1163]
                  proof
                    assume ring_pow f p2' 2 =
                           ring_add f (ring_pow f p1' 3)
                           (ring_add f (ring_mul f a p1') b) [1164];
                    assume p2' IN ring_carrier f [1165];
                    assume p1' IN ring_carrier f [1166];
                    ring_neg f p2' = y3 /\ ~(ring_neg f p2' = ring_0 f)
                    ==> p1' = x3
                    ==> (let m =
                             ring_div f
                             (ring_add f
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x3 2))
                             a)
                             (ring_mul f (ring_of_num f 2) y3) in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_mul f (ring_of_num f 2) x3) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3 x3'))
                             y3 in
                         SOME (x3',y3)) =
                        SOME (x3,p2') [1167]
                    proof
                      assume ring_neg f p2' = y3 /\
                             ~(ring_neg f p2' = ring_0 f) [1168];
                      assume p1' = x3 [1169];
                      !m' x3' y3'.
                          ring_sub f
                          (ring_mul f m' (ring_sub f x3 x3'))
                          y3 =
                          y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x3) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x3 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m'
                          ==> SOME (x3',y3') = SOME (x3,p2') [1170]
                      proof
                        let m' x3' y3' be A;
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f x3 x3'))
                               y3 =
                               y3' [1171];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_mul f (ring_of_num f 2) x3) =
                               x3' [1172];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x3 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y3) =
                               m' [1173];
                        ~(y1 = ring_0 f)
                        ==> y1 = p2'
                        ==> ~(ring_neg f p2' = ring_0 f)
                        ==> ring_neg f p2' = y3
                        ==> x3' = x3 [1174]
                        proof
                          assume ~(y1 = ring_0 f) [1175];
                          assume y1 = p2' [1176];
                          assume ~(ring_neg f p2' = ring_0 f) [1177];
                          assume ring_neg f p2' = y3 [1178];
                          ~(y1 = ring_0 f)
                          ==> ~(ring_neg f y1 = ring_0 f)
                          ==> ring_neg f y1 = y3
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x3'))
                              y3 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m'
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x1))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x1
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> x3' = x1 [1179]
                          proof
                            assume ~(y1 = ring_0 f) [1180];
                            assume ~(ring_neg f y1 = ring_0 f) [1181];
                            assume ring_neg f y1 = y3 [1182];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x3'))
                                   y3 =
                                   y3' [1183];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3' [1184];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) =
                                   m' [1185];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [1186];
                            assume y1 IN ring_carrier f [1187];
                            assume x1 IN ring_carrier f [1188];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x1))
                                   y1 =
                                   y3 [1189];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x1 [1190];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [1191];
                            !z'''' z''' z'' z' z.
                                z'''' IN ring_carrier f
                                ==> z''' IN ring_carrier f
                                ==> z'' IN ring_carrier f
                                ==> z' IN ring_carrier f
                                ==> z IN ring_carrier f
                                ==> m IN ring_carrier f
                                ==> y3 IN ring_carrier f
                                ==> m' IN ring_carrier f
                                ==> x3' IN ring_carrier f
                                ==> y3' IN ring_carrier f
                                ==> ~num_divides (ring_char f) 12 [1192]
                            proof
                              let z'''' z''' z'' z' z be A;
                              assume z'''' IN ring_carrier f [1193];
                              assume z''' IN ring_carrier f [1194];
                              assume z'' IN ring_carrier f [1195];
                              assume z' IN ring_carrier f [1196];
                              assume z IN ring_carrier f [1197];
                              assume m IN ring_carrier f [1198];
                              assume y3 IN ring_carrier f [1199];
                              assume m' IN ring_carrier f [1200];
                              assume x3' IN ring_carrier f [1201];
                              assume y3' IN ring_carrier f [1202];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,1188,1187,1202,1201,1200,1199,1198,1197,1196,1195,1194,1193;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1191,1190,1189,1188,1187,1186,1185,1184,1183,1182,1181,1180,1192;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,1158,1162,1161,1160,1166,1165,1164,1169,1173,1172,1171,1178,1177,1176,1175,1179;
                        x3' = x3 [1203]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1169,1168,1173,1172,1171,1174;
                        ~(y1 = ring_0 f)
                        ==> y1 = p2'
                        ==> ~(ring_neg f p2' = ring_0 f)
                        ==> ring_neg f p2' = y3
                        ==> y3' = p2' [1204]
                        proof
                          assume ~(y1 = ring_0 f) [1205];
                          assume y1 = p2' [1206];
                          assume ~(ring_neg f p2' = ring_0 f) [1207];
                          assume ring_neg f p2' = y3 [1208];
                          ~(y1 = ring_0 f)
                          ==> ~(ring_neg f y1 = ring_0 f)
                          ==> ring_neg f y1 = y3
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x3'))
                              y3 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m'
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x1))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x1
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> y3' = y1 [1209]
                          proof
                            assume ~(y1 = ring_0 f) [1210];
                            assume ~(ring_neg f y1 = ring_0 f) [1211];
                            assume ring_neg f y1 = y3 [1212];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x3'))
                                   y3 =
                                   y3' [1213];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3' [1214];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) =
                                   m' [1215];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [1216];
                            assume y1 IN ring_carrier f [1217];
                            assume x1 IN ring_carrier f [1218];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x1))
                                   y1 =
                                   y3 [1219];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x1 [1220];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [1221];
                            !z'''' z''' z'' z' z.
                                z'''' IN ring_carrier f
                                ==> z''' IN ring_carrier f
                                ==> z'' IN ring_carrier f
                                ==> z' IN ring_carrier f
                                ==> z IN ring_carrier f
                                ==> m IN ring_carrier f
                                ==> y3 IN ring_carrier f
                                ==> m' IN ring_carrier f
                                ==> x3' IN ring_carrier f
                                ==> y3' IN ring_carrier f
                                ==> ~num_divides (ring_char f) 12 [1222]
                            proof
                              let z'''' z''' z'' z' z be A;
                              assume z'''' IN ring_carrier f [1223];
                              assume z''' IN ring_carrier f [1224];
                              assume z'' IN ring_carrier f [1225];
                              assume z' IN ring_carrier f [1226];
                              assume z IN ring_carrier f [1227];
                              assume m IN ring_carrier f [1228];
                              assume y3 IN ring_carrier f [1229];
                              assume m' IN ring_carrier f [1230];
                              assume x3' IN ring_carrier f [1231];
                              assume y3' IN ring_carrier f [1232];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,1218,1217,1232,1231,1230,1229,1228,1227,1226,1225,1224,1223;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1221,1220,1219,1218,1217,1216,1215,1214,1213,1212,1211,1210,1222;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,1158,1162,1161,1160,1166,1165,1164,1169,1173,1172,1171,1208,1207,1206,1205,1209;
                        y3' = p2' [1233]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1169,1168,1173,1172,1171,1204;
                        x3' = x3 /\ y3' = p2' [1234]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1169,1168,1173,1172,1171,1203,1233;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1169,1168,1173,1172,1171,1234;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1169,1168,1170;
                    ~(ring_neg f p2' = y3 /\
                      ~(ring_neg f p2' = ring_0 f))
                    ==> p1' = x3
                    ==> NONE = SOME (x3,p2') [1235]
                    proof
                      assume ~(ring_neg f p2' = y3 /\
                               ~(ring_neg f p2' = ring_0 f)) [1236];
                      assume p1' = x3 [1237];
                      ~(y1 = ring_0 f) ==> y1 = p2' ==> F [1238]
                      proof
                        assume ~(y1 = ring_0 f) [1239];
                        assume y1 = p2' [1240];
                        ~(y1 = ring_0 f)
                        ==> ~(ring_neg f y1 = y3 /\
                              ~(ring_neg f y1 = ring_0 f))
                        ==> ring_pow f y1 2 =
                            ring_add f (ring_pow f x1 3)
                            (ring_add f (ring_mul f a x1) b)
                        ==> y1 IN ring_carrier f
                        ==> x1 IN ring_carrier f
                        ==> ring_sub f
                            (ring_mul f m (ring_sub f x1 x1))
                            y1 =
                            y3
                        ==> ring_sub f (ring_pow f m 2)
                            (ring_mul f (ring_of_num f 2) x1) =
                            x1
                        ==> ring_div f
                            (ring_add f
                             (ring_mul f (ring_of_num f 3)
                             (ring_pow f x1 2))
                            a)
                            (ring_mul f (ring_of_num f 2) y1) =
                            m
                        ==> F [1241]
                        proof
                          assume ~(y1 = ring_0 f) [1242];
                          assume ~(ring_neg f y1 = y3 /\
                                   ~(ring_neg f y1 = ring_0 f)) [1243];
                          assume ring_pow f y1 2 =
                                 ring_add f (ring_pow f x1 3)
                                 (ring_add f (ring_mul f a x1) b) [1244];
                          assume y1 IN ring_carrier f [1245];
                          assume x1 IN ring_carrier f [1246];
                          assume ring_sub f
                                 (ring_mul f m (ring_sub f x1 x1))
                                 y1 =
                                 y3 [1247];
                          assume ring_sub f (ring_pow f m 2)
                                 (ring_mul f (ring_of_num f 2) x1) =
                                 x1 [1248];
                          assume ring_div f
                                 (ring_add f
                                  (ring_mul f (ring_of_num f 3)
                                  (ring_pow f x1 2))
                                 a)
                                 (ring_mul f (ring_of_num f 2) y1) =
                                 m [1249];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1249,1248,1247,1246,1245,1244,1243,1242;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,1158,1162,1161,1160,1166,1165,1164,1237,1236,1240,1239,1241;
                      F [1250]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1237,1236,1238;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1237,1236,1250;
                    ~(p1' = x3)
                    ==> (let m =
                             ring_div f
                             (ring_sub f y3 (ring_neg f p2'))
                             (ring_sub f x3 p1') in
                         let x3 =
                             ring_sub f (ring_pow f m 2)
                             (ring_add f p1' x3) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f p1' x3))
                             (ring_neg f p2') in
                         SOME (x3,y3)) =
                        SOME (p1',p2') [1251]
                    proof
                      assume ~(p1' = x3) [1252];
                      !m' x3' y3'.
                          ring_sub f
                          (ring_mul f m' (ring_sub f p1' x3'))
                          (ring_neg f p2') =
                          y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f p1' x3) =
                              x3'
                          ==> ring_div f
                              (ring_sub f y3 (ring_neg f p2'))
                              (ring_sub f x3 p1') =
                              m'
                          ==> SOME (x3',y3') = SOME (p1',p2') [1253]
                      proof
                        let m' x3' y3' be A;
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f p1' x3'))
                               (ring_neg f p2') =
                               y3' [1254];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_add f p1' x3) =
                               x3' [1255];
                        assume ring_div f
                               (ring_sub f y3 (ring_neg f p2'))
                               (ring_sub f x3 p1') =
                               m' [1256];
                        ~(y1 = ring_0 f) ==> y1 = p2' ==> x3' = p1' [1257]
                        proof
                          assume ~(y1 = ring_0 f) [1258];
                          assume y1 = p2' [1259];
                          ~(y1 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x3'))
                              (ring_neg f y1) =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f x1 x3) =
                              x3'
                          ==> ring_div f
                              (ring_sub f y3 (ring_neg f y1))
                              (ring_sub f x3 x1) =
                              m'
                          ==> ~(x1 = x3)
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> x3' = x1 [1260]
                          proof
                            assume ~(y1 = ring_0 f) [1261];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x3'))
                                   (ring_neg f y1) =
                                   y3' [1262];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_add f x1 x3) =
                                   x3' [1263];
                            assume ring_div f
                                   (ring_sub f y3 (ring_neg f y1))
                                   (ring_sub f x3 x1) =
                                   m' [1264];
                            assume ~(x1 = x3) [1265];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [1266];
                            assume y1 IN ring_carrier f [1267];
                            assume x1 IN ring_carrier f [1268];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3))
                                   y1 =
                                   y3 [1269];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3 [1270];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [1271];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1271,1270,1269,1268,1267,1266,1265,1264,1263,1262,1261;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,1158,1162,1161,1160,1166,1165,1164,1252,1256,1255,1254,1259,1258,1260;
                        x3' = p1' [1272]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1252,1256,1255,1254,1257;
                        ~(y1 = ring_0 f) ==> y1 = p2' ==> y3' = p2' [1273]
                        proof
                          assume ~(y1 = ring_0 f) [1274];
                          assume y1 = p2' [1275];
                          ~(y1 = ring_0 f)
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x3'))
                              (ring_neg f y1) =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f x1 x3) =
                              x3'
                          ==> ring_div f
                              (ring_sub f y3 (ring_neg f y1))
                              (ring_sub f x3 x1) =
                              m'
                          ==> ~(x1 = x3)
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x3))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y1) =
                              m
                          ==> y3' = y1 [1276]
                          proof
                            assume ~(y1 = ring_0 f) [1277];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x3'))
                                   (ring_neg f y1) =
                                   y3' [1278];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_add f x1 x3) =
                                   x3' [1279];
                            assume ring_div f
                                   (ring_sub f y3 (ring_neg f y1))
                                   (ring_sub f x3 x1) =
                                   m' [1280];
                            assume ~(x1 = x3) [1281];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [1282];
                            assume y1 IN ring_carrier f [1283];
                            assume x1 IN ring_carrier f [1284];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3))
                                   y1 =
                                   y3 [1285];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3 [1286];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y1) =
                                   m [1287];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1287,1286,1285,1284,1283,1282,1281,1280,1279,1278,1277;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,1158,1162,1161,1160,1166,1165,1164,1252,1256,1255,1254,1275,1274,1276;
                        y3' = p2' [1288]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1252,1256,1255,1254,1273;
                        x3' = p1' /\ y3' = p2' [1289]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1252,1256,1255,1254,1272,1288;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1252,1256,1255,1254,1289;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1252,1253;
                    (if p1' = x3
                     then if ring_neg f p2' = y3 /\
                             ~(ring_neg f p2' = ring_0 f)
                          then let m =
                                   ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f p1' 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2)
                                   (ring_neg f p2')) in
                               let x3 =
                                   ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) p1') in
                               let y3 =
                                   ring_sub f
                                   (ring_mul f m (ring_sub f p1' x3))
                                   (ring_neg f p2') in
                               SOME (x3,y3)
                          else NONE
                     else let m =
                              ring_div f
                              (ring_sub f y3 (ring_neg f p2'))
                              (ring_sub f x3 p1') in
                          let x3 =
                              ring_sub f (ring_pow f m 2)
                              (ring_add f p1' x3) in
                          let y3 =
                              ring_sub f
                              (ring_mul f m (ring_sub f p1' x3))
                              (ring_neg f p2') in
                          SOME (x3,y3)) =
                    SOME (p1',p2') [1290]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1167,1235,1251;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,1158,1157,1162,1161,1160,1166,1165,1164,1290;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,1158,1157,1162,1161,1160,1163;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,1158,1157,1159;
              ~(y1 = p2' /\ ~(y1 = ring_0 f))
              ==> x1 = p1'
              ==> (p1' IN ring_carrier f /\
                   y1 IN ring_carrier f /\
                   ring_pow f y1 2 =
                   ring_add f (ring_pow f p1' 3)
                   (ring_add f (ring_mul f a p1') b)) /\
                  p1' IN ring_carrier f /\
                  p2' IN ring_carrier f /\
                  ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f a p1') b)
              ==> weierstrass_add (f,a,b) (SOME (p1',ring_neg f y1))
                  NONE =
                  SOME (p1',p2') [1291]
              proof
                assume ~(y1 = p2' /\ ~(y1 = ring_0 f)) [1292];
                assume x1 = p1' [1293];
                ring_pow f p2' 2 =
                ring_add f (ring_pow f p1' 3)
                (ring_add f (ring_mul f a p1') b)
                ==> p2' IN ring_carrier f
                ==> ring_pow f y1 2 =
                    ring_add f (ring_pow f p1' 3)
                    (ring_add f (ring_mul f a p1') b)
                ==> y1 IN ring_carrier f
                ==> p1' IN ring_carrier f
                ==> weierstrass_add (f,a,b) (SOME (p1',ring_neg f y1))
                    NONE =
                    SOME (p1',p2') [1294]
                proof
                  assume ring_pow f p2' 2 =
                         ring_add f (ring_pow f p1' 3)
                         (ring_add f (ring_mul f a p1') b) [1295];
                  assume p2' IN ring_carrier f [1296];
                  assume ring_pow f y1 2 =
                         ring_add f (ring_pow f p1' 3)
                         (ring_add f (ring_mul f a p1') b) [1297];
                  assume y1 IN ring_carrier f [1298];
                  assume p1' IN ring_carrier f [1299];
                  ring_pow f p2' 2 =
                  ring_add f (ring_pow f x1 3)
                  (ring_add f (ring_mul f a x1) b)
                  ==> p2' IN ring_carrier f
                  ==> ring_pow f y1 2 =
                      ring_add f (ring_pow f x1 3)
                      (ring_add f (ring_mul f a x1) b)
                  ==> y1 IN ring_carrier f
                  ==> x1 IN ring_carrier f
                  ==> ring_neg f y1 = p2' [1300]
                  proof
                    assume ring_pow f p2' 2 =
                           ring_add f (ring_pow f x1 3)
                           (ring_add f (ring_mul f a x1) b) [1301];
                    assume p2' IN ring_carrier f [1302];
                    assume ring_pow f y1 2 =
                           ring_add f (ring_pow f x1 3)
                           (ring_add f (ring_mul f a x1) b) [1303];
                    assume y1 IN ring_carrier f [1304];
                    assume x1 IN ring_carrier f [1305];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1292,1305,1304,1303,1302,1301;
                  ring_neg f y1 = p2' [1306]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,1293,1292,1299,1298,1297,1296,1295,1300;
                  SOME (p1',ring_neg f y1) = SOME (p1',p2') [1307]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,1293,1292,1299,1298,1297,1296,1295,1306;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,1293,1292,1299,1298,1297,1296,1295,1307;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,1293,1292,1294;
              ~(x1 = p1')
              ==> (x1 IN ring_carrier f /\
                   y1 IN ring_carrier f /\
                   ring_pow f y1 2 =
                   ring_add f (ring_pow f x1 3)
                   (ring_add f (ring_mul f a x1) b)) /\
                  p1' IN ring_carrier f /\
                  p2' IN ring_carrier f /\
                  ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f a p1') b)
              ==> weierstrass_add (f,a,b) (SOME (x1,ring_neg f y1))
                  (let m =
                       ring_div f (ring_sub f p2' y1)
                       (ring_sub f p1' x1) in
                   let x3 =
                       ring_sub f (ring_pow f m 2) (ring_add f x1 p1') in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
                   SOME (x3,y3)) =
                  SOME (p1',p2') [1308]
              proof
                assume ~(x1 = p1') [1309];
                !m x3 y3.
                    ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 =
                    y3
                    ==> ring_sub f (ring_pow f m 2) (ring_add f x1 p1') =
                        x3
                    ==> ring_div f (ring_sub f p2' y1)
                        (ring_sub f p1' x1) =
                        m
                    ==> (x1 IN ring_carrier f /\
                         y1 IN ring_carrier f /\
                         ring_pow f y1 2 =
                         ring_add f (ring_pow f x1 3)
                         (ring_add f (ring_mul f a x1) b)) /\
                        p1' IN ring_carrier f /\
                        p2' IN ring_carrier f /\
                        ring_pow f p2' 2 =
                        ring_add f (ring_pow f p1' 3)
                        (ring_add f (ring_mul f a p1') b)
                    ==> weierstrass_add (f,a,b)
                        (SOME (x1,ring_neg f y1))
                        (SOME (x3,y3)) =
                        SOME (p1',p2') [1310]
                proof
                  let m x3 y3 be A;
                  assume ring_sub f (ring_mul f m (ring_sub f x1 x3))
                         y1 =
                         y3 [1311];
                  assume ring_sub f (ring_pow f m 2)
                         (ring_add f x1 p1') =
                         x3 [1312];
                  assume ring_div f (ring_sub f p2' y1)
                         (ring_sub f p1' x1) =
                         m [1313];
                  ring_pow f p2' 2 =
                  ring_add f (ring_pow f p1' 3)
                  (ring_add f (ring_mul f a p1') b)
                  ==> p2' IN ring_carrier f
                  ==> p1' IN ring_carrier f
                  ==> ring_pow f y1 2 =
                      ring_add f (ring_pow f x1 3)
                      (ring_add f (ring_mul f a x1) b)
                  ==> y1 IN ring_carrier f
                  ==> x1 IN ring_carrier f
                  ==> weierstrass_add (f,a,b) (SOME (x1,ring_neg f y1))
                      (SOME (x3,y3)) =
                      SOME (p1',p2') [1314]
                  proof
                    assume ring_pow f p2' 2 =
                           ring_add f (ring_pow f p1' 3)
                           (ring_add f (ring_mul f a p1') b) [1315];
                    assume p2' IN ring_carrier f [1316];
                    assume p1' IN ring_carrier f [1317];
                    assume ring_pow f y1 2 =
                           ring_add f (ring_pow f x1 3)
                           (ring_add f (ring_mul f a x1) b) [1318];
                    assume y1 IN ring_carrier f [1319];
                    assume x1 IN ring_carrier f [1320];
                    ring_neg f y1 = y3 /\ ~(ring_neg f y1 = ring_0 f)
                    ==> x1 = x3
                    ==> (let m =
                             ring_div f
                             (ring_add f
                              (ring_mul f (ring_of_num f 3)
                              (ring_pow f x3 2))
                             a)
                             (ring_mul f (ring_of_num f 2) y3) in
                         let x3' =
                             ring_sub f (ring_pow f m 2)
                             (ring_mul f (ring_of_num f 2) x3) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x3 x3'))
                             y3 in
                         SOME (x3',y3)) =
                        SOME (p1',p2') [1321]
                    proof
                      assume ring_neg f y1 = y3 /\
                             ~(ring_neg f y1 = ring_0 f) [1322];
                      assume x1 = x3 [1323];
                      !m' x3' y3'.
                          ring_sub f
                          (ring_mul f m' (ring_sub f x3 x3'))
                          y3 =
                          y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x3) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x3 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m'
                          ==> SOME (x3',y3') = SOME (p1',p2') [1324]
                      proof
                        let m' x3' y3' be A;
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f x3 x3'))
                               y3 =
                               y3' [1325];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_mul f (ring_of_num f 2) x3) =
                               x3' [1326];
                        assume ring_div f
                               (ring_add f
                                (ring_mul f (ring_of_num f 3)
                                (ring_pow f x3 2))
                               a)
                               (ring_mul f (ring_of_num f 2) y3) =
                               m' [1327];
                        ~(ring_neg f y1 = ring_0 f)
                        ==> ring_neg f y1 = y3
                        ==> x3' = p1' [1328]
                        proof
                          assume ~(ring_neg f y1 = ring_0 f) [1329];
                          assume ring_neg f y1 = y3 [1330];
                          ~(ring_neg f y1 = ring_0 f)
                          ==> ring_neg f y1 = y3
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x3'))
                              y3 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m'
                          ==> ring_pow f p2' 2 =
                              ring_add f (ring_pow f p1' 3)
                              (ring_add f (ring_mul f a p1') b)
                          ==> p2' IN ring_carrier f
                          ==> p1' IN ring_carrier f
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x1))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_add f x1 p1') =
                              x1
                          ==> x3' = p1' [1331]
                          proof
                            assume ~(ring_neg f y1 = ring_0 f) [1332];
                            assume ring_neg f y1 = y3 [1333];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x3'))
                                   y3 =
                                   y3' [1334];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3' [1335];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) =
                                   m' [1336];
                            assume ring_pow f p2' 2 =
                                   ring_add f (ring_pow f p1' 3)
                                   (ring_add f (ring_mul f a p1') b) [1337];
                            assume p2' IN ring_carrier f [1338];
                            assume p1' IN ring_carrier f [1339];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [1340];
                            assume y1 IN ring_carrier f [1341];
                            assume x1 IN ring_carrier f [1342];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x1))
                                   y1 =
                                   y3 [1343];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_add f x1 p1') =
                                   x1 [1344];
                            !z'''' z''' z'' z' z.
                                z'''' IN ring_carrier f
                                ==> z''' IN ring_carrier f
                                ==> z'' IN ring_carrier f
                                ==> z' IN ring_carrier f
                                ==> z IN ring_carrier f
                                ==> m IN ring_carrier f
                                ==> y3 IN ring_carrier f
                                ==> m' IN ring_carrier f
                                ==> x3' IN ring_carrier f
                                ==> y3' IN ring_carrier f
                                ==> ~num_divides (ring_char f) 96 [1345]
                            proof
                              let z'''' z''' z'' z' z be A;
                              assume z'''' IN ring_carrier f [1346];
                              assume z''' IN ring_carrier f [1347];
                              assume z'' IN ring_carrier f [1348];
                              assume z' IN ring_carrier f [1349];
                              assume z IN ring_carrier f [1350];
                              assume m IN ring_carrier f [1351];
                              assume y3 IN ring_carrier f [1352];
                              assume m' IN ring_carrier f [1353];
                              assume x3' IN ring_carrier f [1354];
                              assume y3' IN ring_carrier f [1355];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,1342,1341,1339,1338,1355,1354,1353,1352,1351,1350,1349,1348,1347,1346;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1309,1313,1344,1343,1342,1341,1340,1339,1338,1337,1336,1335,1334,1333,1332,1345;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1323,1327,1326,1325,1330,1329,1331;
                        x3' = p1' [1356]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1323,1322,1327,1326,1325,1328;
                        ~(ring_neg f y1 = ring_0 f)
                        ==> ring_neg f y1 = y3
                        ==> y3' = p2' [1357]
                        proof
                          assume ~(ring_neg f y1 = ring_0 f) [1358];
                          assume ring_neg f y1 = y3 [1359];
                          ~(ring_neg f y1 = ring_0 f)
                          ==> ring_neg f y1 = y3
                          ==> ring_sub f
                              (ring_mul f m' (ring_sub f x1 x3'))
                              y3 =
                              y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_mul f (ring_of_num f 2) x1) =
                              x3'
                          ==> ring_div f
                              (ring_add f
                               (ring_mul f (ring_of_num f 3)
                               (ring_pow f x1 2))
                              a)
                              (ring_mul f (ring_of_num f 2) y3) =
                              m'
                          ==> ring_pow f p2' 2 =
                              ring_add f (ring_pow f p1' 3)
                              (ring_add f (ring_mul f a p1') b)
                          ==> p2' IN ring_carrier f
                          ==> p1' IN ring_carrier f
                          ==> ring_pow f y1 2 =
                              ring_add f (ring_pow f x1 3)
                              (ring_add f (ring_mul f a x1) b)
                          ==> y1 IN ring_carrier f
                          ==> x1 IN ring_carrier f
                          ==> ring_sub f
                              (ring_mul f m (ring_sub f x1 x1))
                              y1 =
                              y3
                          ==> ring_sub f (ring_pow f m 2)
                              (ring_add f x1 p1') =
                              x1
                          ==> y3' = p2' [1360]
                          proof
                            assume ~(ring_neg f y1 = ring_0 f) [1361];
                            assume ring_neg f y1 = y3 [1362];
                            assume ring_sub f
                                   (ring_mul f m' (ring_sub f x1 x3'))
                                   y3 =
                                   y3' [1363];
                            assume ring_sub f (ring_pow f m' 2)
                                   (ring_mul f (ring_of_num f 2) x1) =
                                   x3' [1364];
                            assume ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2) y3) =
                                   m' [1365];
                            assume ring_pow f p2' 2 =
                                   ring_add f (ring_pow f p1' 3)
                                   (ring_add f (ring_mul f a p1') b) [1366];
                            assume p2' IN ring_carrier f [1367];
                            assume p1' IN ring_carrier f [1368];
                            assume ring_pow f y1 2 =
                                   ring_add f (ring_pow f x1 3)
                                   (ring_add f (ring_mul f a x1) b) [1369];
                            assume y1 IN ring_carrier f [1370];
                            assume x1 IN ring_carrier f [1371];
                            assume ring_sub f
                                   (ring_mul f m (ring_sub f x1 x1))
                                   y1 =
                                   y3 [1372];
                            assume ring_sub f (ring_pow f m 2)
                                   (ring_add f x1 p1') =
                                   x1 [1373];
                            !z'''' z''' z'' z' z.
                                z'''' IN ring_carrier f
                                ==> z''' IN ring_carrier f
                                ==> z'' IN ring_carrier f
                                ==> z' IN ring_carrier f
                                ==> z IN ring_carrier f
                                ==> m IN ring_carrier f
                                ==> y3 IN ring_carrier f
                                ==> m' IN ring_carrier f
                                ==> x3' IN ring_carrier f
                                ==> y3' IN ring_carrier f
                                ==> ~num_divides (ring_char f) 96 [1374]
                            proof
                              let z'''' z''' z'' z' z be A;
                              assume z'''' IN ring_carrier f [1375];
                              assume z''' IN ring_carrier f [1376];
                              assume z'' IN ring_carrier f [1377];
                              assume z' IN ring_carrier f [1378];
                              assume z IN ring_carrier f [1379];
                              assume m IN ring_carrier f [1380];
                              assume y3 IN ring_carrier f [1381];
                              assume m' IN ring_carrier f [1382];
                              assume x3' IN ring_carrier f [1383];
                              assume y3' IN ring_carrier f [1384];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,1371,1370,1368,1367,1384,1383,1382,1381,1380,1379,1378,1377,1376,1375;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1309,1313,1373,1372,1371,1370,1369,1368,1367,1366,1365,1364,1363,1362,1361,1374;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1323,1327,1326,1325,1359,1358,1360;
                        y3' = p2' [1385]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC))),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1323,1322,1327,1326,1325,1357;
                        x3' = p1' /\ y3' = p2' [1386]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1323,1322,1327,1326,1325,1356,1385;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1323,1322,1327,1326,1325,1386;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1323,1322,1324;
                    ~(ring_neg f y1 = y3 /\
                      ~(ring_neg f y1 = ring_0 f))
                    ==> x1 = x3
                    ==> NONE = SOME (p1',p2') [1387]
                    proof
                      assume ~(ring_neg f y1 = y3 /\
                               ~(ring_neg f y1 = ring_0 f)) [1388];
                      assume x1 = x3 [1389];
                      ~(ring_neg f y1 = y3 /\
                        ~(ring_neg f y1 = ring_0 f))
                      ==> ring_pow f p2' 2 =
                          ring_add f (ring_pow f p1' 3)
                          (ring_add f (ring_mul f a p1') b)
                      ==> p2' IN ring_carrier f
                      ==> p1' IN ring_carrier f
                      ==> ring_pow f y1 2 =
                          ring_add f (ring_pow f x1 3)
                          (ring_add f (ring_mul f a x1) b)
                      ==> y1 IN ring_carrier f
                      ==> x1 IN ring_carrier f
                      ==> ring_sub f (ring_mul f m (ring_sub f x1 x1))
                          y1 =
                          y3
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_add f x1 p1') =
                          x1
                      ==> F [1390]
                      proof
                        assume ~(ring_neg f y1 = y3 /\
                                 ~(ring_neg f y1 = ring_0 f)) [1391];
                        assume ring_pow f p2' 2 =
                               ring_add f (ring_pow f p1' 3)
                               (ring_add f (ring_mul f a p1') b) [1392];
                        assume p2' IN ring_carrier f [1393];
                        assume p1' IN ring_carrier f [1394];
                        assume ring_pow f y1 2 =
                               ring_add f (ring_pow f x1 3)
                               (ring_add f (ring_mul f a x1) b) [1395];
                        assume y1 IN ring_carrier f [1396];
                        assume x1 IN ring_carrier f [1397];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x1 x1))
                               y1 =
                               y3 [1398];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_add f x1 p1') =
                               x1 [1399];
                        !z'' z' z.
                            z'' IN ring_carrier f
                            ==> z' IN ring_carrier f
                            ==> z IN ring_carrier f
                            ==> m IN ring_carrier f
                            ==> y3 IN ring_carrier f
                            ==> ~num_divides (ring_char f) 3456 [1400]
                        proof
                          let z'' z' z be A;
                          assume z'' IN ring_carrier f [1401];
                          assume z' IN ring_carrier f [1402];
                          assume z IN ring_carrier f [1403];
                          assume m IN ring_carrier f [1404];
                          assume y3 IN ring_carrier f [1405];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,10,9,1397,1396,1394,1393,1405,1404,1403,1402,1401;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1309,1313,1399,1398,1397,1396,1395,1394,1393,1392,1391,1400;
                      F [1406]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1389,1388,1390;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1389,1388,1406;
                    ~(x1 = x3)
                    ==> (let m =
                             ring_div f (ring_sub f y3 (ring_neg f y1))
                             (ring_sub f x3 x1) in
                         let x3 =
                             ring_sub f (ring_pow f m 2)
                             (ring_add f x1 x3) in
                         let y3 =
                             ring_sub f
                             (ring_mul f m (ring_sub f x1 x3))
                             (ring_neg f y1) in
                         SOME (x3,y3)) =
                        SOME (p1',p2') [1407]
                    proof
                      assume ~(x1 = x3) [1408];
                      !m' x3' y3'.
                          ring_sub f
                          (ring_mul f m' (ring_sub f x1 x3'))
                          (ring_neg f y1) =
                          y3'
                          ==> ring_sub f (ring_pow f m' 2)
                              (ring_add f x1 x3) =
                              x3'
                          ==> ring_div f
                              (ring_sub f y3 (ring_neg f y1))
                              (ring_sub f x3 x1) =
                              m'
                          ==> SOME (x3',y3') = SOME (p1',p2') [1409]
                      proof
                        let m' x3' y3' be A;
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f x1 x3'))
                               (ring_neg f y1) =
                               y3' [1410];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_add f x1 x3) =
                               x3' [1411];
                        assume ring_div f
                               (ring_sub f y3 (ring_neg f y1))
                               (ring_sub f x3 x1) =
                               m' [1412];
                        x3' = p1' [1413]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1408,1412,1411,1410;
                        y3' = p2' [1414]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1408,1412,1411,1410;
                        x3' = p1' /\ y3' = p2' [1415]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1408,1412,1411,1410,1413,1414;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1408,1412,1411,1410,1415;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1408,1409;
                    (if x1 = x3
                     then if ring_neg f y1 = y3 /\
                             ~(ring_neg f y1 = ring_0 f)
                          then let m =
                                   ring_div f
                                   (ring_add f
                                    (ring_mul f (ring_of_num f 3)
                                    (ring_pow f x1 2))
                                   a)
                                   (ring_mul f (ring_of_num f 2)
                                   (ring_neg f y1)) in
                               let x3 =
                                   ring_sub f (ring_pow f m 2)
                                   (ring_mul f (ring_of_num f 2) x1) in
                               let y3 =
                                   ring_sub f
                                   (ring_mul f m (ring_sub f x1 x3))
                                   (ring_neg f y1) in
                               SOME (x3,y3)
                          else NONE
                     else let m =
                              ring_div f
                              (ring_sub f y3 (ring_neg f y1))
                              (ring_sub f x3 x1) in
                          let x3 =
                              ring_sub f (ring_pow f m 2)
                              (ring_add f x1 x3) in
                          let y3 =
                              ring_sub f
                              (ring_mul f m (ring_sub f x1 x3))
                              (ring_neg f y1) in
                          SOME (x3,y3)) =
                    SOME (p1',p2') [1416]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1321,1387,1407;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,1309,1313,1312,1311,1320,1319,1318,1317,1316,1315,1416;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,11,10,9,1309,1313,1312,1311,1314;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,1309,1310;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,5,4,11,10,9,1156,1291,1308;
            (x1 IN ring_carrier f /\
             y1 IN ring_carrier f /\
             ring_pow f y1 2 =
             ring_add f (ring_pow f x1 3)
             (ring_add f (ring_mul f a x1) b)
             ==> (if ring_neg f y1 = y1 /\ ~(ring_neg f y1 = ring_0 f)
                  then let m =
                           ring_div f
                           (ring_add f
                            (ring_mul f (ring_of_num f 3)
                            (ring_pow f x1 2))
                           a)
                           (ring_mul f (ring_of_num f 2)
                           (ring_neg f y1)) in
                       let x3 =
                           ring_sub f (ring_pow f m 2)
                           (ring_mul f (ring_of_num f 2) x1) in
                       let y3 =
                           ring_sub f (ring_mul f m (ring_sub f x1 x3))
                           (ring_neg f y1) in
                       SOME (x3,y3)
                  else NONE) =
                 NONE) /\
            (!p1' p2'.
                 (x1 IN ring_carrier f /\
                  y1 IN ring_carrier f /\
                  ring_pow f y1 2 =
                  ring_add f (ring_pow f x1 3)
                  (ring_add f (ring_mul f a x1) b)) /\
                 p1' IN ring_carrier f /\
                 p2' IN ring_carrier f /\
                 ring_pow f p2' 2 =
                 ring_add f (ring_pow f p1' 3)
                 (ring_add f (ring_mul f a p1') b)
                 ==> weierstrass_add (f,a,b) (SOME (x1,ring_neg f y1))
                     (if x1 = p1'
                      then if y1 = p2' /\ ~(y1 = ring_0 f)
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
                                    ring_sub f
                                    (ring_mul f m (ring_sub f x1 x3))
                                    y1 in
                                SOME (x3,y3)
                           else NONE
                      else let m =
                               ring_div f (ring_sub f p2' y1)
                               (ring_sub f p1' x1) in
                           let x3 =
                               ring_sub f (ring_pow f m 2)
                               (ring_add f x1 p1') in
                           let y3 =
                               ring_sub f
                               (ring_mul f m (ring_sub f x1 x3))
                               y1 in
                           SOME (x3,y3)) =
                     SOME (p1',p2')) [1417]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT (orelse_ GEN_TAC CONJ_TAC)),6,5,4,11,10,9,1154,1155;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve; weierstrass_add; weierstrass_neg]),6,5,4,11,10,9,1417;
          !p1 p2.
              (weierstrass_curve (f,a,b) (SOME (p1,p2))
               ==> weierstrass_add (f,a,b)
                   (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                   (SOME (p1,p2)) =
                   NONE) /\
              (!p1' p2'.
                   weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                   weierstrass_curve (f,a,b) (SOME (p1',p2'))
                   ==> weierstrass_add (f,a,b)
                       (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                       (weierstrass_add (f,a,b) (SOME (p1,p2))
                       (SOME (p1',p2'))) =
                       SOME (p1',p2')) [1418]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x1:A"; parse_term "y1:A"]),6,5,4,11,10,9,1139;
          (!p1 p2.
               weierstrass_curve (f,a,b) (SOME (p1,p2))
               ==> weierstrass_curve (f,a,b)
                   (weierstrass_neg (f,a,b) (SOME (p1,p2)))) /\
          (!p1 p2 p1' p2'.
               weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
               weierstrass_curve (f,a,b) (SOME (p1',p2'))
               ==> weierstrass_curve (f,a,b)
                   (weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1',p2')))) /\
          (!p1 p2.
               weierstrass_curve (f,a,b) (SOME (p1,p2))
               ==> weierstrass_add (f,a,b)
                   (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                   (SOME (p1,p2)) =
                   NONE) /\
          (!p1 p2 p1' p2'.
               weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
               weierstrass_curve (f,a,b) (SOME (p1',p2'))
               ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1',p2')) =
                   weierstrass_add (f,a,b) (SOME (p1',p2'))
                   (SOME (p1,p2))) /\
          (!p1 p2.
               weierstrass_curve (f,a,b) (SOME (p1,p2))
               ==> weierstrass_neg (f,a,b)
                   (weierstrass_neg (f,a,b) (SOME (p1,p2))) =
                   SOME (p1,p2)) /\
          (!p1 p2 p1' p2'.
               weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
               weierstrass_curve (f,a,b) (SOME (p1',p2'))
               ==> weierstrass_neg (f,a,b)
                   (weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1',p2'))) =
                   weierstrass_add (f,a,b)
                   (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                   (weierstrass_neg (f,a,b) (SOME (p1',p2')))) /\
          (!p1 p2 p1' p2'.
               weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
               weierstrass_curve (f,a,b) (SOME (p1',p2'))
               ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                   (weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1',p2'))) =
                   weierstrass_add (f,a,b)
                   (weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1,p2)))
                   (SOME (p1',p2'))) /\
          (!p1 p2.
               (weierstrass_curve (f,a,b) (SOME (p1,p2))
                ==> weierstrass_add (f,a,b)
                    (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                    (SOME (p1,p2)) =
                    NONE) /\
               (!p1' p2'.
                    weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                    weierstrass_curve (f,a,b) (SOME (p1',p2'))
                    ==> weierstrass_add (f,a,b)
                        (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                        (weierstrass_add (f,a,b) (SOME (p1,p2))
                        (SOME (p1',p2'))) =
                        SOME (p1',p2'))) [1419]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 8 (REPEAT CONJ_TAC),6,5,4,11,10,9,26,111,128,206,214,377,1138,1418;
          (((((((!p1 p2.
                     weierstrass_curve (f,a,b) (SOME (p1,p2))
                     ==> weierstrass_curve (f,a,b)
                         (weierstrass_neg (f,a,b) (SOME (p1,p2)))) /\
                (!p1 p2 p1' p2'.
                     weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                     weierstrass_curve (f,a,b) (SOME (p1',p2'))
                     ==> weierstrass_curve (f,a,b)
                         (weierstrass_add (f,a,b) (SOME (p1,p2))
                         (SOME (p1',p2'))))) /\
               (!p1 p2.
                    weierstrass_curve (f,a,b) (SOME (p1,p2))
                    ==> weierstrass_add (f,a,b)
                        (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                        (SOME (p1,p2)) =
                        NONE)) /\
              (!p1 p2 p1' p2'.
                   weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                   weierstrass_curve (f,a,b) (SOME (p1',p2'))
                   ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                       (SOME (p1',p2')) =
                       weierstrass_add (f,a,b) (SOME (p1',p2'))
                       (SOME (p1,p2)))) /\
             (!p1 p2.
                  weierstrass_curve (f,a,b) (SOME (p1,p2))
                  ==> weierstrass_neg (f,a,b)
                      (weierstrass_neg (f,a,b) (SOME (p1,p2))) =
                      SOME (p1,p2))) /\
            (!p1 p2 p1' p2'.
                 weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                 weierstrass_curve (f,a,b) (SOME (p1',p2'))
                 ==> weierstrass_neg (f,a,b)
                     (weierstrass_add (f,a,b) (SOME (p1,p2))
                     (SOME (p1',p2'))) =
                     weierstrass_add (f,a,b)
                     (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                     (weierstrass_neg (f,a,b) (SOME (p1',p2'))))) /\
           (!p1 p2 p1' p2'.
                weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                weierstrass_curve (f,a,b) (SOME (p1',p2'))
                ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                    (weierstrass_add (f,a,b) (SOME (p1,p2))
                    (SOME (p1',p2'))) =
                    weierstrass_add (f,a,b)
                    (weierstrass_add (f,a,b) (SOME (p1,p2))
                    (SOME (p1,p2)))
                    (SOME (p1',p2')))) /\
          (!p1 p2.
               (weierstrass_curve (f,a,b) (SOME (p1,p2))
                ==> weierstrass_add (f,a,b)
                    (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                    (SOME (p1,p2)) =
                    NONE) /\
               (!p1' p2'.
                    weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                    weierstrass_curve (f,a,b) (SOME (p1',p2'))
                    ==> weierstrass_add (f,a,b)
                        (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                        (weierstrass_add (f,a,b) (SOME (p1,p2))
                        (SOME (p1',p2'))) =
                        SOME (p1',p2'))) [1420]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC]),6,5,4,11,10,9,1419;
          !x2 y2 x1 y1 x3 y3 p1''' p2''' p1'''' p2''''.
              weierstrass_curve (f,a,b) (SOME (x1,y1)) /\
              weierstrass_curve (f,a,b) (SOME (x2,y2)) /\
              weierstrass_curve (f,a,b) (SOME (x3,y3)) /\
              weierstrass_curve (f,a,b) (SOME (p1''',p2''')) /\
              weierstrass_curve (f,a,b) (SOME (p1'''',p2''''))
              ==> ~(SOME (x1,y1) = NONE) /\
                  ~(SOME (x2,y2) = NONE) /\
                  ~(SOME (x3,y3) = NONE) /\
                  ~(SOME (p1''',p2''') = NONE) /\
                  ~(SOME (p1'''',p2'''') = NONE) /\
                  ~(SOME (x2,y2) = SOME (x1,y1) \/
                    SOME (x2,y2) =
                    weierstrass_neg (f,a,b) (SOME (x1,y1))) /\
                  ~(SOME (x3,y3) = SOME (x2,y2) \/
                    SOME (x3,y3) =
                    weierstrass_neg (f,a,b) (SOME (x2,y2))) /\
                  ~(SOME (x3,y3) = SOME (x1,y1) \/
                    SOME (x3,y3) =
                    weierstrass_neg (f,a,b) (SOME (x1,y1))) /\
                  ~(SOME (x3,y3) = SOME (p1''',p2''') \/
                    SOME (x3,y3) =
                    weierstrass_neg (f,a,b) (SOME (p1''',p2'''))) /\
                  ~(SOME (x1,y1) = SOME (p1'''',p2'''') \/
                    SOME (x1,y1) =
                    weierstrass_neg (f,a,b) (SOME (p1'''',p2'''')))
              ==> weierstrass_add (f,a,b) (SOME (x1,y1)) (SOME (x2,y2)) =
                  SOME (p1''',p2''') /\
                  weierstrass_add (f,a,b) (SOME (x2,y2)) (SOME (x3,y3)) =
                  SOME (p1'''',p2'''')
              ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                  (SOME (p1'''',p2'''')) =
                  weierstrass_add (f,a,b) (SOME (p1''',p2'''))
                  (SOME (x3,y3)) [1421]
          proof
            let x2 y2 x1 y1 x3 y3 be A;
            !p1'''' p2'''' p1''' p2'''.
                weierstrass_curve (f,a,b) (SOME (x1,y1)) /\
                weierstrass_curve (f,a,b) (SOME (x2,y2)) /\
                weierstrass_curve (f,a,b) (SOME (x3,y3)) /\
                weierstrass_curve (f,a,b) (SOME (p1''',p2''')) /\
                weierstrass_curve (f,a,b) (SOME (p1'''',p2''''))
                ==> ~(x1 = x2) /\
                    ~(x2 = x3) /\
                    ~(x1 = x3) /\
                    ~(p1''' = x3) /\
                    ~(p1'''' = x1)
                ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                    (SOME (x2,y2)) =
                    SOME (p1''',p2''') /\
                    weierstrass_add (f,a,b) (SOME (x2,y2))
                    (SOME (x3,y3)) =
                    SOME (p1'''',p2'''')
                ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                    (SOME (p1'''',p2'''')) =
                    weierstrass_add (f,a,b) (SOME (p1''',p2'''))
                    (SOME (x3,y3)) [1422]
            proof
              let p1'''' p2'''' p1''' p2''' be A;
              ring_pow f p2'''' 2 =
              ring_add f (ring_pow f p1'''' 3)
              (ring_add f (ring_mul f a p1'''') b)
              ==> p2'''' IN ring_carrier f
              ==> p1'''' IN ring_carrier f
              ==> ring_pow f p2''' 2 =
                  ring_add f (ring_pow f p1''' 3)
                  (ring_add f (ring_mul f a p1''') b)
              ==> p2''' IN ring_carrier f
              ==> p1''' IN ring_carrier f
              ==> ring_pow f y3 2 =
                  ring_add f (ring_pow f x3 3)
                  (ring_add f (ring_mul f a x3) b)
              ==> y3 IN ring_carrier f
              ==> x3 IN ring_carrier f
              ==> ring_pow f y2 2 =
                  ring_add f (ring_pow f x2 3)
                  (ring_add f (ring_mul f a x2) b)
              ==> y2 IN ring_carrier f
              ==> x2 IN ring_carrier f
              ==> ring_pow f y1 2 =
                  ring_add f (ring_pow f x1 3)
                  (ring_add f (ring_mul f a x1) b)
              ==> y1 IN ring_carrier f
              ==> x1 IN ring_carrier f
              ==> ~(x1 = x2) /\
                  ~(x2 = x3) /\
                  ~(x1 = x3) /\
                  ~(p1''' = x3) /\
                  ~(p1'''' = x1)
              ==> weierstrass_add (f,a,b) (SOME (x1,y1)) (SOME (x2,y2)) =
                  SOME (p1''',p2''') /\
                  weierstrass_add (f,a,b) (SOME (x2,y2)) (SOME (x3,y3)) =
                  SOME (p1'''',p2'''')
              ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                  (SOME (p1'''',p2'''')) =
                  weierstrass_add (f,a,b) (SOME (p1''',p2'''))
                  (SOME (x3,y3)) [1423]
              proof
                assume ring_pow f p2'''' 2 =
                       ring_add f (ring_pow f p1'''' 3)
                       (ring_add f (ring_mul f a p1'''') b) [1424];
                assume p2'''' IN ring_carrier f [1425];
                assume p1'''' IN ring_carrier f [1426];
                assume ring_pow f p2''' 2 =
                       ring_add f (ring_pow f p1''' 3)
                       (ring_add f (ring_mul f a p1''') b) [1427];
                assume p2''' IN ring_carrier f [1428];
                assume p1''' IN ring_carrier f [1429];
                assume ring_pow f y3 2 =
                       ring_add f (ring_pow f x3 3)
                       (ring_add f (ring_mul f a x3) b) [1430];
                assume y3 IN ring_carrier f [1431];
                assume x3 IN ring_carrier f [1432];
                assume ring_pow f y2 2 =
                       ring_add f (ring_pow f x2 3)
                       (ring_add f (ring_mul f a x2) b) [1433];
                assume y2 IN ring_carrier f [1434];
                assume x2 IN ring_carrier f [1435];
                assume ring_pow f y1 2 =
                       ring_add f (ring_pow f x1 3)
                       (ring_add f (ring_mul f a x1) b) [1436];
                assume y1 IN ring_carrier f [1437];
                assume x1 IN ring_carrier f [1438];
                ~(p1'''' = x1)
                ==> ~(p1''' = x3)
                ==> ~(x1 = x3)
                ==> ~(x2 = x3)
                ==> ~(x1 = x2)
                ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                    (SOME (x2,y2)) =
                    SOME (p1''',p2''') /\
                    weierstrass_add (f,a,b) (SOME (x2,y2))
                    (SOME (x3,y3)) =
                    SOME (p1'''',p2'''')
                ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                    (SOME (p1'''',p2'''')) =
                    weierstrass_add (f,a,b) (SOME (p1''',p2'''))
                    (SOME (x3,y3)) [1439]
                proof
                  assume ~(p1'''' = x1) [1440];
                  assume ~(p1''' = x3) [1441];
                  assume ~(x1 = x3) [1442];
                  assume ~(x2 = x3) [1443];
                  assume ~(x1 = x2) [1444];
                  !m''' m'' m' m x3'''' y3'''' x3''' y3''' x3'' y3'' x3' y3'.
                      ring_sub f
                      (ring_mul f m''' (ring_sub f x1 x3''''))
                      y1 =
                      y3''''
                      ==> ring_sub f (ring_pow f m''' 2)
                          (ring_add f x1 x2) =
                          x3''''
                      ==> ring_div f (ring_sub f y2 y1)
                          (ring_sub f x2 x1) =
                          m'''
                      ==> ring_sub f
                          (ring_mul f m'' (ring_sub f x2 x3'''))
                          y2 =
                          y3'''
                      ==> ring_sub f (ring_pow f m'' 2)
                          (ring_add f x2 x3) =
                          x3'''
                      ==> ring_div f (ring_sub f y3 y2)
                          (ring_sub f x3 x2) =
                          m''
                      ==> ring_sub f
                          (ring_mul f m' (ring_sub f x1 x3''))
                          y1 =
                          y3''
                      ==> ring_sub f (ring_pow f m' 2)
                          (ring_add f x1 p1'''') =
                          x3''
                      ==> ring_div f (ring_sub f p2'''' y1)
                          (ring_sub f p1'''' x1) =
                          m'
                      ==> ring_sub f
                          (ring_mul f m (ring_sub f p1''' x3'))
                          p2''' =
                          y3'
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_add f p1''' x3) =
                          x3'
                      ==> ring_div f (ring_sub f y3 p2''')
                          (ring_sub f x3 p1''') =
                          m
                      ==> SOME (x3'''',y3'''') = SOME (p1''',p2''') /\
                          SOME (x3''',y3''') = SOME (p1'''',p2'''')
                      ==> SOME (x3'',y3'') = SOME (x3',y3') [1445]
                  proof
                    let m''' m'' m' m x3'''' y3'''' x3''' y3''' x3'' y3'' x3' y3' be A;
                    assume ring_sub f
                           (ring_mul f m''' (ring_sub f x1 x3''''))
                           y1 =
                           y3'''' [1446];
                    assume ring_sub f (ring_pow f m''' 2)
                           (ring_add f x1 x2) =
                           x3'''' [1447];
                    assume ring_div f (ring_sub f y2 y1)
                           (ring_sub f x2 x1) =
                           m''' [1448];
                    assume ring_sub f
                           (ring_mul f m'' (ring_sub f x2 x3'''))
                           y2 =
                           y3''' [1449];
                    assume ring_sub f (ring_pow f m'' 2)
                           (ring_add f x2 x3) =
                           x3''' [1450];
                    assume ring_div f (ring_sub f y3 y2)
                           (ring_sub f x3 x2) =
                           m'' [1451];
                    assume ring_sub f
                           (ring_mul f m' (ring_sub f x1 x3''))
                           y1 =
                           y3'' [1452];
                    assume ring_sub f (ring_pow f m' 2)
                           (ring_add f x1 p1'''') =
                           x3'' [1453];
                    assume ring_div f (ring_sub f p2'''' y1)
                           (ring_sub f p1'''' x1) =
                           m' [1454];
                    assume ring_sub f
                           (ring_mul f m (ring_sub f p1''' x3'))
                           p2''' =
                           y3' [1455];
                    assume ring_sub f (ring_pow f m 2)
                           (ring_add f p1''' x3) =
                           x3' [1456];
                    assume ring_div f (ring_sub f y3 p2''')
                           (ring_sub f x3 p1''') =
                           m [1457];
                    y3''' = p2''''
                    ==> x3''' = p1''''
                    ==> y3'''' = p2'''
                    ==> x3'''' = p1'''
                    ==> x3'' = x3' [1458]
                    proof
                      assume y3''' = p2'''' [1459];
                      assume x3''' = p1'''' [1460];
                      assume y3'''' = p2''' [1461];
                      assume x3'''' = p1''' [1462];
                      ring_sub f
                      (ring_mul f m''' (ring_sub f x1 x3''''))
                      y1 =
                      y3''''
                      ==> ring_sub f (ring_pow f m''' 2)
                          (ring_add f x1 x2) =
                          x3''''
                      ==> ring_div f (ring_sub f y2 y1)
                          (ring_sub f x2 x1) =
                          m'''
                      ==> ring_sub f
                          (ring_mul f m'' (ring_sub f x2 x3'''))
                          y2 =
                          y3'''
                      ==> ring_sub f (ring_pow f m'' 2)
                          (ring_add f x2 x3) =
                          x3'''
                      ==> ring_div f (ring_sub f y3 y2)
                          (ring_sub f x3 x2) =
                          m''
                      ==> ring_sub f
                          (ring_mul f m' (ring_sub f x1 x3''))
                          y1 =
                          y3''
                      ==> ring_sub f (ring_pow f m' 2)
                          (ring_add f x1 x3''') =
                          x3''
                      ==> ring_div f (ring_sub f y3''' y1)
                          (ring_sub f x3''' x1) =
                          m'
                      ==> ring_sub f
                          (ring_mul f m (ring_sub f x3'''' x3'))
                          y3'''' =
                          y3'
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_add f x3'''' x3) =
                          x3'
                      ==> ring_div f (ring_sub f y3 y3'''')
                          (ring_sub f x3 x3'''') =
                          m
                      ==> ~(x3''' = x1)
                      ==> ~(x3'''' = x3)
                      ==> ~(x1 = x3)
                      ==> ~(x2 = x3)
                      ==> ~(x1 = x2)
                      ==> ring_pow f y3''' 2 =
                          ring_add f (ring_pow f x3''' 3)
                          (ring_add f (ring_mul f a x3''') b)
                      ==> y3''' IN ring_carrier f
                      ==> x3''' IN ring_carrier f
                      ==> ring_pow f y3'''' 2 =
                          ring_add f (ring_pow f x3'''' 3)
                          (ring_add f (ring_mul f a x3'''') b)
                      ==> y3'''' IN ring_carrier f
                      ==> x3'''' IN ring_carrier f
                      ==> x3'' = x3' [1463]
                      proof
                        assume ring_sub f
                               (ring_mul f m''' (ring_sub f x1 x3''''))
                               y1 =
                               y3'''' [1464];
                        assume ring_sub f (ring_pow f m''' 2)
                               (ring_add f x1 x2) =
                               x3'''' [1465];
                        assume ring_div f (ring_sub f y2 y1)
                               (ring_sub f x2 x1) =
                               m''' [1466];
                        assume ring_sub f
                               (ring_mul f m'' (ring_sub f x2 x3'''))
                               y2 =
                               y3''' [1467];
                        assume ring_sub f (ring_pow f m'' 2)
                               (ring_add f x2 x3) =
                               x3''' [1468];
                        assume ring_div f (ring_sub f y3 y2)
                               (ring_sub f x3 x2) =
                               m'' [1469];
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f x1 x3''))
                               y1 =
                               y3'' [1470];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_add f x1 x3''') =
                               x3'' [1471];
                        assume ring_div f (ring_sub f y3''' y1)
                               (ring_sub f x3''' x1) =
                               m' [1472];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x3'''' x3'))
                               y3'''' =
                               y3' [1473];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_add f x3'''' x3) =
                               x3' [1474];
                        assume ring_div f (ring_sub f y3 y3'''')
                               (ring_sub f x3 x3'''') =
                               m [1475];
                        assume ~(x3''' = x1) [1476];
                        assume ~(x3'''' = x3) [1477];
                        assume ~(x1 = x3) [1478];
                        assume ~(x2 = x3) [1479];
                        assume ~(x1 = x2) [1480];
                        assume ring_pow f y3''' 2 =
                               ring_add f (ring_pow f x3''' 3)
                               (ring_add f (ring_mul f a x3''') b) [1481];
                        assume y3''' IN ring_carrier f [1482];
                        assume x3''' IN ring_carrier f [1483];
                        assume ring_pow f y3'''' 2 =
                               ring_add f (ring_pow f x3'''' 3)
                               (ring_add f (ring_mul f a x3'''') b) [1484];
                        assume y3'''' IN ring_carrier f [1485];
                        assume x3'''' IN ring_carrier f [1486];
                        !z''''''''' z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z.
                            z''''''''' IN ring_carrier f
                            ==> z'''''''' IN ring_carrier f
                            ==> z''''''' IN ring_carrier f
                            ==> z'''''' IN ring_carrier f
                            ==> z''''' IN ring_carrier f
                            ==> z'''' IN ring_carrier f
                            ==> z''' IN ring_carrier f
                            ==> z'' IN ring_carrier f
                            ==> z' IN ring_carrier f
                            ==> z IN ring_carrier f
                            ==> m IN ring_carrier f
                            ==> x3' IN ring_carrier f
                            ==> y3' IN ring_carrier f
                            ==> m' IN ring_carrier f
                            ==> x3'' IN ring_carrier f
                            ==> y3'' IN ring_carrier f
                            ==> m'' IN ring_carrier f
                            ==> m''' IN ring_carrier f
                            ==> ~num_divides (ring_char f) 972 [1487]
                        proof
                          let z''''''''' z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                          assume z''''''''' IN ring_carrier f [1488];
                          assume z'''''''' IN ring_carrier f [1489];
                          assume z''''''' IN ring_carrier f [1490];
                          assume z'''''' IN ring_carrier f [1491];
                          assume z''''' IN ring_carrier f [1492];
                          assume z'''' IN ring_carrier f [1493];
                          assume z''' IN ring_carrier f [1494];
                          assume z'' IN ring_carrier f [1495];
                          assume z' IN ring_carrier f [1496];
                          assume z IN ring_carrier f [1497];
                          assume m IN ring_carrier f [1498];
                          assume x3' IN ring_carrier f [1499];
                          assume y3' IN ring_carrier f [1500];
                          assume m' IN ring_carrier f [1501];
                          assume x3'' IN ring_carrier f [1502];
                          assume y3'' IN ring_carrier f [1503];
                          assume m'' IN ring_carrier f [1504];
                          assume m''' IN ring_carrier f [1505];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,1438,1437,1435,1434,1432,1431,1486,1485,1483,1482,1505,1504,1503,1502,1501,1500,1499,1498,1497,1496,1495,1494,1493,1492,1491,1490,1489,1488;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1438,1437,1436,1435,1434,1433,1432,1431,1430,1486,1485,1484,1483,1482,1481,1480,1479,1478,1477,1476,1475,1474,1473,1472,1471,1470,1469,1468,1467,1466,1465,1464,1487;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,1438,1437,1436,1435,1434,1433,1432,1431,1430,1429,1428,1427,1426,1425,1424,1444,1443,1442,1441,1440,1457,1456,1455,1454,1453,1452,1451,1450,1449,1448,1447,1446,1462,1461,1460,1459,1463;
                    y3''' = p2''''
                    ==> x3''' = p1''''
                    ==> y3'''' = p2'''
                    ==> x3'''' = p1'''
                    ==> y3'' = y3' [1506]
                    proof
                      assume y3''' = p2'''' [1507];
                      assume x3''' = p1'''' [1508];
                      assume y3'''' = p2''' [1509];
                      assume x3'''' = p1''' [1510];
                      ring_sub f
                      (ring_mul f m''' (ring_sub f x1 x3''''))
                      y1 =
                      y3''''
                      ==> ring_sub f (ring_pow f m''' 2)
                          (ring_add f x1 x2) =
                          x3''''
                      ==> ring_div f (ring_sub f y2 y1)
                          (ring_sub f x2 x1) =
                          m'''
                      ==> ring_sub f
                          (ring_mul f m'' (ring_sub f x2 x3'''))
                          y2 =
                          y3'''
                      ==> ring_sub f (ring_pow f m'' 2)
                          (ring_add f x2 x3) =
                          x3'''
                      ==> ring_div f (ring_sub f y3 y2)
                          (ring_sub f x3 x2) =
                          m''
                      ==> ring_sub f
                          (ring_mul f m' (ring_sub f x1 x3''))
                          y1 =
                          y3''
                      ==> ring_sub f (ring_pow f m' 2)
                          (ring_add f x1 x3''') =
                          x3''
                      ==> ring_div f (ring_sub f y3''' y1)
                          (ring_sub f x3''' x1) =
                          m'
                      ==> ring_sub f
                          (ring_mul f m (ring_sub f x3'''' x3'))
                          y3'''' =
                          y3'
                      ==> ring_sub f (ring_pow f m 2)
                          (ring_add f x3'''' x3) =
                          x3'
                      ==> ring_div f (ring_sub f y3 y3'''')
                          (ring_sub f x3 x3'''') =
                          m
                      ==> ~(x3''' = x1)
                      ==> ~(x3'''' = x3)
                      ==> ~(x1 = x3)
                      ==> ~(x2 = x3)
                      ==> ~(x1 = x2)
                      ==> ring_pow f y3''' 2 =
                          ring_add f (ring_pow f x3''' 3)
                          (ring_add f (ring_mul f a x3''') b)
                      ==> y3''' IN ring_carrier f
                      ==> x3''' IN ring_carrier f
                      ==> ring_pow f y3'''' 2 =
                          ring_add f (ring_pow f x3'''' 3)
                          (ring_add f (ring_mul f a x3'''') b)
                      ==> y3'''' IN ring_carrier f
                      ==> x3'''' IN ring_carrier f
                      ==> y3'' = y3' [1511]
                      proof
                        assume ring_sub f
                               (ring_mul f m''' (ring_sub f x1 x3''''))
                               y1 =
                               y3'''' [1512];
                        assume ring_sub f (ring_pow f m''' 2)
                               (ring_add f x1 x2) =
                               x3'''' [1513];
                        assume ring_div f (ring_sub f y2 y1)
                               (ring_sub f x2 x1) =
                               m''' [1514];
                        assume ring_sub f
                               (ring_mul f m'' (ring_sub f x2 x3'''))
                               y2 =
                               y3''' [1515];
                        assume ring_sub f (ring_pow f m'' 2)
                               (ring_add f x2 x3) =
                               x3''' [1516];
                        assume ring_div f (ring_sub f y3 y2)
                               (ring_sub f x3 x2) =
                               m'' [1517];
                        assume ring_sub f
                               (ring_mul f m' (ring_sub f x1 x3''))
                               y1 =
                               y3'' [1518];
                        assume ring_sub f (ring_pow f m' 2)
                               (ring_add f x1 x3''') =
                               x3'' [1519];
                        assume ring_div f (ring_sub f y3''' y1)
                               (ring_sub f x3''' x1) =
                               m' [1520];
                        assume ring_sub f
                               (ring_mul f m (ring_sub f x3'''' x3'))
                               y3'''' =
                               y3' [1521];
                        assume ring_sub f (ring_pow f m 2)
                               (ring_add f x3'''' x3) =
                               x3' [1522];
                        assume ring_div f (ring_sub f y3 y3'''')
                               (ring_sub f x3 x3'''') =
                               m [1523];
                        assume ~(x3''' = x1) [1524];
                        assume ~(x3'''' = x3) [1525];
                        assume ~(x1 = x3) [1526];
                        assume ~(x2 = x3) [1527];
                        assume ~(x1 = x2) [1528];
                        assume ring_pow f y3''' 2 =
                               ring_add f (ring_pow f x3''' 3)
                               (ring_add f (ring_mul f a x3''') b) [1529];
                        assume y3''' IN ring_carrier f [1530];
                        assume x3''' IN ring_carrier f [1531];
                        assume ring_pow f y3'''' 2 =
                               ring_add f (ring_pow f x3'''' 3)
                               (ring_add f (ring_mul f a x3'''') b) [1532];
                        assume y3'''' IN ring_carrier f [1533];
                        assume x3'''' IN ring_carrier f [1534];
                        !z''''''''' z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z.
                            z''''''''' IN ring_carrier f
                            ==> z'''''''' IN ring_carrier f
                            ==> z''''''' IN ring_carrier f
                            ==> z'''''' IN ring_carrier f
                            ==> z''''' IN ring_carrier f
                            ==> z'''' IN ring_carrier f
                            ==> z''' IN ring_carrier f
                            ==> z'' IN ring_carrier f
                            ==> z' IN ring_carrier f
                            ==> z IN ring_carrier f
                            ==> m IN ring_carrier f
                            ==> x3' IN ring_carrier f
                            ==> y3' IN ring_carrier f
                            ==> m' IN ring_carrier f
                            ==> x3'' IN ring_carrier f
                            ==> y3'' IN ring_carrier f
                            ==> m'' IN ring_carrier f
                            ==> m''' IN ring_carrier f
                            ==> ~num_divides (ring_char f) 1944 [1535]
                        proof
                          let z''''''''' z'''''''' z''''''' z'''''' z''''' z'''' z''' z'' z' z be A;
                          assume z''''''''' IN ring_carrier f [1536];
                          assume z'''''''' IN ring_carrier f [1537];
                          assume z''''''' IN ring_carrier f [1538];
                          assume z'''''' IN ring_carrier f [1539];
                          assume z''''' IN ring_carrier f [1540];
                          assume z'''' IN ring_carrier f [1541];
                          assume z''' IN ring_carrier f [1542];
                          assume z'' IN ring_carrier f [1543];
                          assume z' IN ring_carrier f [1544];
                          assume z IN ring_carrier f [1545];
                          assume m IN ring_carrier f [1546];
                          assume x3' IN ring_carrier f [1547];
                          assume y3' IN ring_carrier f [1548];
                          assume m' IN ring_carrier f [1549];
                          assume x3'' IN ring_carrier f [1550];
                          assume y3'' IN ring_carrier f [1551];
                          assume m'' IN ring_carrier f [1552];
                          assume m''' IN ring_carrier f [1553];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),6,5,4,11,10,9,1438,1437,1435,1434,1432,1431,1534,1533,1531,1530,1553,1552,1551,1550,1549,1548,1547,1546,1545,1544,1543,1542,1541,1540,1539,1538,1537,1536;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (orelse_ FIELD_TAC
  (then_ (RULE_ASSUM_TAC (REWRITE_RULE [weierstrass_nonsingular])) FIELD_TAC)),6,5,4,11,10,9,1438,1437,1436,1435,1434,1433,1432,1431,1430,1534,1533,1532,1531,1530,1529,1528,1527,1526,1525,1524,1523,1522,1521,1520,1519,1518,1517,1516,1515,1514,1513,1512,1535;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) SUBST_ALL_TAC SYM)
        (check
           (fun th ->
              (is_eq (concl th)) &&
                ((is_var (lhand (concl th))) && (is_var (rand (concl th))))))))),6,5,4,11,10,9,1438,1437,1436,1435,1434,1433,1432,1431,1430,1429,1428,1427,1426,1425,1424,1444,1443,1442,1441,1440,1457,1456,1455,1454,1453,1452,1451,1450,1449,1448,1447,1446,1510,1509,1508,1507,1511;
                    (x3'''' = p1''' /\ y3'''' = p2''') /\
                    x3''' = p1'''' /\
                    y3''' = p2''''
                    ==> x3'' = x3' /\ y3'' = y3' [1554]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,11,10,9,1438,1437,1436,1435,1434,1433,1432,1431,1430,1429,1428,1427,1426,1425,1424,1444,1443,1442,1441,1440,1457,1456,1455,1454,1453,1452,1451,1450,1449,1448,1447,1446,1458,1506;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT; option_INJ; PAIR_EQ]),6,5,4,11,10,9,1438,1437,1436,1435,1434,1433,1432,1431,1430,1429,1428,1427,1426,1425,1424,1444,1443,1442,1441,1440,1457,1456,1455,1454,1453,1452,1451,1450,1449,1448,1447,1446,1554;
                  (let m =
                       ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
                   let x3 =
                       ring_sub f (ring_pow f m 2) (ring_add f x1 x2) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x1 x3)) y1 in
                   SOME (x3,y3)) =
                  SOME (p1''',p2''') /\
                  (let m =
                       ring_div f (ring_sub f y3 y2) (ring_sub f x3 x2) in
                   let x3 =
                       ring_sub f (ring_pow f m 2) (ring_add f x2 x3) in
                   let y3 =
                       ring_sub f (ring_mul f m (ring_sub f x2 x3)) y2 in
                   SOME (x3,y3)) =
                  SOME (p1'''',p2'''')
                  ==> (let m =
                           ring_div f (ring_sub f p2'''' y1)
                           (ring_sub f p1'''' x1) in
                       let x3 =
                           ring_sub f (ring_pow f m 2)
                           (ring_add f x1 p1'''') in
                       let y3 =
                           ring_sub f (ring_mul f m (ring_sub f x1 x3))
                           y1 in
                       SOME (x3,y3)) =
                      (let m =
                           ring_div f (ring_sub f y3 p2''')
                           (ring_sub f x3 p1''') in
                       let x3 =
                           ring_sub f (ring_pow f m 2)
                           (ring_add f p1''' x3) in
                       let y3 =
                           ring_sub f
                           (ring_mul f m (ring_sub f p1''' x3))
                           p2''' in
                       SOME (x3,y3)) [1555]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT LET_TAC),6,5,4,11,10,9,1438,1437,1436,1435,1434,1433,1432,1431,1430,1429,1428,1427,1426,1425,1424,1444,1443,1442,1441,1440,1445;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [weierstrass_add]),6,5,4,11,10,9,1438,1437,1436,1435,1434,1433,1432,1431,1430,1429,1428,1427,1426,1425,1424,1444,1443,1442,1441,1440,1555;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,11,10,9,1438,1437,1436,1435,1434,1433,1432,1431,1430,1429,1428,1427,1426,1425,1424,1439;
              (x1 IN ring_carrier f /\
               y1 IN ring_carrier f /\
               ring_pow f y1 2 =
               ring_add f (ring_pow f x1 3)
               (ring_add f (ring_mul f a x1) b)) /\
              (x2 IN ring_carrier f /\
               y2 IN ring_carrier f /\
               ring_pow f y2 2 =
               ring_add f (ring_pow f x2 3)
               (ring_add f (ring_mul f a x2) b)) /\
              (x3 IN ring_carrier f /\
               y3 IN ring_carrier f /\
               ring_pow f y3 2 =
               ring_add f (ring_pow f x3 3)
               (ring_add f (ring_mul f a x3) b)) /\
              (p1''' IN ring_carrier f /\
               p2''' IN ring_carrier f /\
               ring_pow f p2''' 2 =
               ring_add f (ring_pow f p1''' 3)
               (ring_add f (ring_mul f a p1''') b)) /\
              p1'''' IN ring_carrier f /\
              p2'''' IN ring_carrier f /\
              ring_pow f p2'''' 2 =
              ring_add f (ring_pow f p1'''' 3)
              (ring_add f (ring_mul f a p1'''') b)
              ==> ~(x1 = x2) /\
                  ~(x2 = x3) /\
                  ~(x1 = x3) /\
                  ~(p1''' = x3) /\
                  ~(p1'''' = x1)
              ==> weierstrass_add (f,a,b) (SOME (x1,y1)) (SOME (x2,y2)) =
                  SOME (p1''',p2''') /\
                  weierstrass_add (f,a,b) (SOME (x2,y2)) (SOME (x3,y3)) =
                  SOME (p1'''',p2'''')
              ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                  (SOME (p1'''',p2'''')) =
                  weierstrass_add (f,a,b) (SOME (p1''',p2'''))
                  (SOME (x3,y3)) [1556]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,11,10,9,1423;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [weierstrass_curve]),6,5,4,11,10,9,1556;
            !p1''' p2''' p1'''' p2''''.
                weierstrass_curve (f,a,b) (SOME (x1,y1)) /\
                weierstrass_curve (f,a,b) (SOME (x2,y2)) /\
                weierstrass_curve (f,a,b) (SOME (x3,y3)) /\
                weierstrass_curve (f,a,b) (SOME (p1''',p2''')) /\
                weierstrass_curve (f,a,b) (SOME (p1'''',p2''''))
                ==> ~(x1 = x2) /\
                    ~(x2 = x3) /\
                    ~(x1 = x3) /\
                    ~(p1''' = x3) /\
                    ~(p1'''' = x1)
                ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                    (SOME (x2,y2)) =
                    SOME (p1''',p2''') /\
                    weierstrass_add (f,a,b) (SOME (x2,y2))
                    (SOME (x3,y3)) =
                    SOME (p1'''',p2'''')
                ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                    (SOME (p1'''',p2'''')) =
                    weierstrass_add (f,a,b) (SOME (p1''',p2'''))
                    (SOME (x3,y3)) [1557]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),6,5,4,11,10,9,1422;
            !p1''' p2''' p1'''' p2''''.
                weierstrass_curve (f,a,b) (SOME (x1,y1)) /\
                weierstrass_curve (f,a,b) (SOME (x2,y2)) /\
                weierstrass_curve (f,a,b) (SOME (x3,y3)) /\
                weierstrass_curve (f,a,b) (SOME (p1''',p2''')) /\
                weierstrass_curve (f,a,b) (SOME (p1'''',p2''''))
                ==> ~(SOME (x1,y1) = NONE) /\
                    ~(SOME (x2,y2) = NONE) /\
                    ~(SOME (x3,y3) = NONE) /\
                    ~(SOME (p1''',p2''') = NONE) /\
                    ~(SOME (p1'''',p2'''') = NONE) /\
                    ~(x1 = x2) /\
                    ~(x2 = x3) /\
                    ~(x1 = x3) /\
                    ~(p1''' = x3) /\
                    ~(p1'''' = x1)
                ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                    (SOME (x2,y2)) =
                    SOME (p1''',p2''') /\
                    weierstrass_add (f,a,b) (SOME (x2,y2))
                    (SOME (x3,y3)) =
                    SOME (p1'''',p2'''')
                ==> weierstrass_add (f,a,b) (SOME (x1,y1))
                    (SOME (p1'''',p2'''')) =
                    weierstrass_add (f,a,b) (SOME (p1''',p2'''))
                    (SOME (x3,y3)) [1558]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [option_DISTINCT]),6,5,4,11,10,9,1557;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (exec_tactic "let assoclemma =\n  prove\n    ((parse_term\n        \"!f (a:A) b x1 y1 x2 y2.\\n          field f /\\\\\\n          a IN ring_carrier f /\\\\ b IN ring_carrier f /\\\\\\n          weierstrass_curve(f,a,b) (SOME(x1,y1)) /\\\\\\n          weierstrass_curve(f,a,b) (SOME(x2,y2))\\n          ==> (~(SOME(x2,y2) = SOME(x1,y1)) /\\\\\\n               ~(SOME(x2,y2) = weierstrass_neg (f,a,b) (SOME(x1,y1))) <=>\\n               ~(x1 = x2))\"),\n      (then_\n         (REWRITE_TAC\n            [weierstrass_curve; weierstrass_neg; option_INJ; PAIR_EQ])\n         FIELD_TAC)) in\nASM_SIMP_TAC [assoclemma; DE_MORGAN_THM]"),6,5,4,11,10,9,1558;
          !p1 p2 p1' p2' p1'' p2'' p1''' p2''' p1'''' p2''''.
              weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
              weierstrass_curve (f,a,b) (SOME (p1',p2')) /\
              weierstrass_curve (f,a,b) (SOME (p1'',p2'')) /\
              weierstrass_curve (f,a,b) (SOME (p1''',p2''')) /\
              weierstrass_curve (f,a,b) (SOME (p1'''',p2''''))
              ==> ~(SOME (p1,p2) = NONE) /\
                  ~(SOME (p1',p2') = NONE) /\
                  ~(SOME (p1'',p2'') = NONE) /\
                  ~(SOME (p1''',p2''') = NONE) /\
                  ~(SOME (p1'''',p2'''') = NONE) /\
                  ~(SOME (p1',p2') = SOME (p1,p2) \/
                    SOME (p1',p2') =
                    weierstrass_neg (f,a,b) (SOME (p1,p2))) /\
                  ~(SOME (p1'',p2'') = SOME (p1',p2') \/
                    SOME (p1'',p2'') =
                    weierstrass_neg (f,a,b) (SOME (p1',p2'))) /\
                  ~(SOME (p1'',p2'') = SOME (p1,p2) \/
                    SOME (p1'',p2'') =
                    weierstrass_neg (f,a,b) (SOME (p1,p2))) /\
                  ~(SOME (p1'',p2'') = SOME (p1''',p2''') \/
                    SOME (p1'',p2'') =
                    weierstrass_neg (f,a,b) (SOME (p1''',p2'''))) /\
                  ~(SOME (p1,p2) = SOME (p1'''',p2'''') \/
                    SOME (p1,p2) =
                    weierstrass_neg (f,a,b) (SOME (p1'''',p2'''')))
              ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                  (SOME (p1',p2')) =
                  SOME (p1''',p2''') /\
                  weierstrass_add (f,a,b) (SOME (p1',p2'))
                  (SOME (p1'',p2'')) =
                  SOME (p1'''',p2'''')
              ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                  (SOME (p1'''',p2'''')) =
                  weierstrass_add (f,a,b) (SOME (p1''',p2'''))
                  (SOME (p1'',p2'')) [1559] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x1:A";
  parse_term "y1:A";
  parse_term "x2:A";
  parse_term "y2:A";
  parse_term "x3:A";
  parse_term "y3:A"]),6,5,4,11,10,9,1421;
          !p1 p2 p1' p2' p1'' p2'' p1''' p2''' p1'''' p2''''.
              (((weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                 weierstrass_curve (f,a,b) (SOME (p1',p2'))) /\
                weierstrass_curve (f,a,b) (SOME (p1'',p2''))) /\
               weierstrass_curve (f,a,b) (SOME (p1''',p2'''))) /\
              weierstrass_curve (f,a,b) (SOME (p1'''',p2''''))
              ==> ((((((((~(SOME (p1,p2) = NONE) /\
                          ~(SOME (p1',p2') = NONE)) /\
                         ~(SOME (p1'',p2'') = NONE)) /\
                        ~(SOME (p1''',p2''') = NONE)) /\
                       ~(SOME (p1'''',p2'''') = NONE)) /\
                      ~(SOME (p1',p2') = SOME (p1,p2) \/
                        SOME (p1',p2') =
                        weierstrass_neg (f,a,b) (SOME (p1,p2)))) /\
                     ~(SOME (p1'',p2'') = SOME (p1',p2') \/
                       SOME (p1'',p2'') =
                       weierstrass_neg (f,a,b) (SOME (p1',p2')))) /\
                    ~(SOME (p1'',p2'') = SOME (p1,p2) \/
                      SOME (p1'',p2'') =
                      weierstrass_neg (f,a,b) (SOME (p1,p2)))) /\
                   ~(SOME (p1'',p2'') = SOME (p1''',p2''') \/
                     SOME (p1'',p2'') =
                     weierstrass_neg (f,a,b) (SOME (p1''',p2''')))) /\
                  ~(SOME (p1,p2) = SOME (p1'''',p2'''') \/
                    SOME (p1,p2) =
                    weierstrass_neg (f,a,b) (SOME (p1'''',p2'''')))
              ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                  (SOME (p1',p2')) =
                  SOME (p1''',p2''') /\
                  weierstrass_add (f,a,b) (SOME (p1',p2'))
                  (SOME (p1'',p2'')) =
                  SOME (p1'''',p2'''')
              ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                  (SOME (p1'''',p2'''')) =
                  weierstrass_add (f,a,b) (SOME (p1''',p2'''))
                  (SOME (p1'',p2'')) [1560]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC]),6,5,4,11,10,9,1559;
          ((((((((!p1 p2.
                      weierstrass_curve (f,a,b) (SOME (p1,p2))
                      ==> weierstrass_curve (f,a,b)
                          (weierstrass_neg (f,a,b) (SOME (p1,p2)))) /\
                 (!p1 p2 p1' p2'.
                      weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                      weierstrass_curve (f,a,b) (SOME (p1',p2'))
                      ==> weierstrass_curve (f,a,b)
                          (weierstrass_add (f,a,b) (SOME (p1,p2))
                          (SOME (p1',p2'))))) /\
                (!p1 p2.
                     weierstrass_curve (f,a,b) (SOME (p1,p2))
                     ==> weierstrass_add (f,a,b)
                         (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                         (SOME (p1,p2)) =
                         NONE)) /\
               (!p1 p2 p1' p2'.
                    weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                    weierstrass_curve (f,a,b) (SOME (p1',p2'))
                    ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                        (SOME (p1',p2')) =
                        weierstrass_add (f,a,b) (SOME (p1',p2'))
                        (SOME (p1,p2)))) /\
              (!p1 p2.
                   weierstrass_curve (f,a,b) (SOME (p1,p2))
                   ==> weierstrass_neg (f,a,b)
                       (weierstrass_neg (f,a,b) (SOME (p1,p2))) =
                       SOME (p1,p2))) /\
             (!p1 p2 p1' p2'.
                  weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                  weierstrass_curve (f,a,b) (SOME (p1',p2'))
                  ==> weierstrass_neg (f,a,b)
                      (weierstrass_add (f,a,b) (SOME (p1,p2))
                      (SOME (p1',p2'))) =
                      weierstrass_add (f,a,b)
                      (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                      (weierstrass_neg (f,a,b) (SOME (p1',p2'))))) /\
            (!p1 p2 p1' p2'.
                 weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                 weierstrass_curve (f,a,b) (SOME (p1',p2'))
                 ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                     (weierstrass_add (f,a,b) (SOME (p1,p2))
                     (SOME (p1',p2'))) =
                     weierstrass_add (f,a,b)
                     (weierstrass_add (f,a,b) (SOME (p1,p2))
                     (SOME (p1,p2)))
                     (SOME (p1',p2')))) /\
           (!p1 p2.
                (weierstrass_curve (f,a,b) (SOME (p1,p2))
                 ==> weierstrass_add (f,a,b)
                     (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                     (SOME (p1,p2)) =
                     NONE) /\
                (!p1' p2'.
                     weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                     weierstrass_curve (f,a,b) (SOME (p1',p2'))
                     ==> weierstrass_add (f,a,b)
                         (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                         (weierstrass_add (f,a,b) (SOME (p1,p2))
                         (SOME (p1',p2'))) =
                         SOME (p1',p2')))) /\
          (!p1 p2 p1' p2' p1'' p2'' p1''' p2''' p1'''' p2''''.
               (((weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                  weierstrass_curve (f,a,b) (SOME (p1',p2'))) /\
                 weierstrass_curve (f,a,b) (SOME (p1'',p2''))) /\
                weierstrass_curve (f,a,b) (SOME (p1''',p2'''))) /\
               weierstrass_curve (f,a,b) (SOME (p1'''',p2''''))
               ==> ((((((((~(SOME (p1,p2) = NONE) /\
                           ~(SOME (p1',p2') = NONE)) /\
                          ~(SOME (p1'',p2'') = NONE)) /\
                         ~(SOME (p1''',p2''') = NONE)) /\
                        ~(SOME (p1'''',p2'''') = NONE)) /\
                       ~(SOME (p1',p2') = SOME (p1,p2) \/
                         SOME (p1',p2') =
                         weierstrass_neg (f,a,b) (SOME (p1,p2)))) /\
                      ~(SOME (p1'',p2'') = SOME (p1',p2') \/
                        SOME (p1'',p2'') =
                        weierstrass_neg (f,a,b) (SOME (p1',p2')))) /\
                     ~(SOME (p1'',p2'') = SOME (p1,p2) \/
                       SOME (p1'',p2'') =
                       weierstrass_neg (f,a,b) (SOME (p1,p2)))) /\
                    ~(SOME (p1'',p2'') = SOME (p1''',p2''') \/
                      SOME (p1'',p2'') =
                      weierstrass_neg (f,a,b) (SOME (p1''',p2''')))) /\
                   ~(SOME (p1,p2) = SOME (p1'''',p2'''') \/
                     SOME (p1,p2) =
                     weierstrass_neg (f,a,b) (SOME (p1'''',p2'''')))
               ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1',p2')) =
                   SOME (p1''',p2''') /\
                   weierstrass_add (f,a,b) (SOME (p1',p2'))
                   (SOME (p1'',p2'')) =
                   SOME (p1'''',p2'''')
               ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1'''',p2'''')) =
                   weierstrass_add (f,a,b) (SOME (p1''',p2'''))
                   (SOME (p1'',p2''))) [1561]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,11,10,9,1420,1560;
          (!p1 p2.
               weierstrass_curve (f,a,b) (SOME (p1,p2))
               ==> weierstrass_curve (f,a,b)
                   (weierstrass_neg (f,a,b) (SOME (p1,p2)))) /\
          (!p1 p2 p1' p2'.
               weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
               weierstrass_curve (f,a,b) (SOME (p1',p2'))
               ==> weierstrass_curve (f,a,b)
                   (weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1',p2')))) /\
          (!p1 p2.
               weierstrass_curve (f,a,b) (SOME (p1,p2))
               ==> weierstrass_add (f,a,b)
                   (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                   (SOME (p1,p2)) =
                   NONE) /\
          (!p1 p2 p1' p2'.
               weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
               weierstrass_curve (f,a,b) (SOME (p1',p2'))
               ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1',p2')) =
                   weierstrass_add (f,a,b) (SOME (p1',p2'))
                   (SOME (p1,p2))) /\
          (!p1 p2.
               weierstrass_curve (f,a,b) (SOME (p1,p2))
               ==> weierstrass_neg (f,a,b)
                   (weierstrass_neg (f,a,b) (SOME (p1,p2))) =
                   SOME (p1,p2)) /\
          (!p1 p2 p1' p2'.
               weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
               weierstrass_curve (f,a,b) (SOME (p1',p2'))
               ==> weierstrass_neg (f,a,b)
                   (weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1',p2'))) =
                   weierstrass_add (f,a,b)
                   (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                   (weierstrass_neg (f,a,b) (SOME (p1',p2')))) /\
          (!p1 p2 p1' p2'.
               weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
               weierstrass_curve (f,a,b) (SOME (p1',p2'))
               ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                   (weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1',p2'))) =
                   weierstrass_add (f,a,b)
                   (weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1,p2)))
                   (SOME (p1',p2'))) /\
          (!p1 p2.
               (weierstrass_curve (f,a,b) (SOME (p1,p2))
                ==> weierstrass_add (f,a,b)
                    (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                    (SOME (p1,p2)) =
                    NONE) /\
               (!p1' p2'.
                    weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                    weierstrass_curve (f,a,b) (SOME (p1',p2'))
                    ==> weierstrass_add (f,a,b)
                        (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                        (weierstrass_add (f,a,b) (SOME (p1,p2))
                        (SOME (p1',p2'))) =
                        SOME (p1',p2'))) /\
          (!p1 p2 p1' p2' p1'' p2'' p1''' p2''' p1'''' p2''''.
               weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
               weierstrass_curve (f,a,b) (SOME (p1',p2')) /\
               weierstrass_curve (f,a,b) (SOME (p1'',p2'')) /\
               weierstrass_curve (f,a,b) (SOME (p1''',p2''')) /\
               weierstrass_curve (f,a,b) (SOME (p1'''',p2''''))
               ==> ~(SOME (p1,p2) = NONE) /\
                   ~(SOME (p1',p2') = NONE) /\
                   ~(SOME (p1'',p2'') = NONE) /\
                   ~(SOME (p1''',p2''') = NONE) /\
                   ~(SOME (p1'''',p2'''') = NONE) /\
                   ~(SOME (p1',p2') = SOME (p1,p2) \/
                     SOME (p1',p2') =
                     weierstrass_neg (f,a,b) (SOME (p1,p2))) /\
                   ~(SOME (p1'',p2'') = SOME (p1',p2') \/
                     SOME (p1'',p2'') =
                     weierstrass_neg (f,a,b) (SOME (p1',p2'))) /\
                   ~(SOME (p1'',p2'') = SOME (p1,p2) \/
                     SOME (p1'',p2'') =
                     weierstrass_neg (f,a,b) (SOME (p1,p2))) /\
                   ~(SOME (p1'',p2'') = SOME (p1''',p2''') \/
                     SOME (p1'',p2'') =
                     weierstrass_neg (f,a,b) (SOME (p1''',p2'''))) /\
                   ~(SOME (p1,p2) = SOME (p1'''',p2'''') \/
                     SOME (p1,p2) =
                     weierstrass_neg (f,a,b) (SOME (p1'''',p2'''')))
               ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1',p2')) =
                   SOME (p1''',p2''') /\
                   weierstrass_add (f,a,b) (SOME (p1',p2'))
                   (SOME (p1'',p2'')) =
                   SOME (p1'''',p2'''')
               ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1'''',p2'''')) =
                   weierstrass_add (f,a,b) (SOME (p1''',p2'''))
                   (SOME (p1'',p2''))) [1562]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONJ_ASSOC]),6,5,4,11,10,9,1561;
          weierstrass_curve (f,a,b) NONE /\
          ((weierstrass_curve (f,a,b) NONE
            ==> weierstrass_curve (f,a,b)
                (weierstrass_neg (f,a,b) NONE)) /\
           (!p1 p2.
                weierstrass_curve (f,a,b) (SOME (p1,p2))
                ==> weierstrass_curve (f,a,b)
                    (weierstrass_neg (f,a,b) (SOME (p1,p2))))) /\
          (((weierstrass_curve (f,a,b) NONE
             ==> weierstrass_curve (f,a,b)
                 (weierstrass_add (f,a,b) NONE NONE)) /\
            (!p1 p2.
                 weierstrass_curve (f,a,b) NONE /\
                 weierstrass_curve (f,a,b) (SOME (p1,p2))
                 ==> weierstrass_curve (f,a,b)
                     (weierstrass_add (f,a,b) NONE (SOME (p1,p2))))) /\
           (!p1 p2.
                (weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                 weierstrass_curve (f,a,b) NONE
                 ==> weierstrass_curve (f,a,b)
                     (weierstrass_add (f,a,b) (SOME (p1,p2)) NONE)) /\
                (!p1' p2'.
                     weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                     weierstrass_curve (f,a,b) (SOME (p1',p2'))
                     ==> weierstrass_curve (f,a,b)
                         (weierstrass_add (f,a,b) (SOME (p1,p2))
                         (SOME (p1',p2')))))) /\
          ((weierstrass_curve (f,a,b) NONE
            ==> weierstrass_add (f,a,b) NONE NONE = NONE) /\
           (!p1 p2.
                weierstrass_curve (f,a,b) (SOME (p1,p2))
                ==> weierstrass_add (f,a,b) NONE (SOME (p1,p2)) =
                    SOME (p1,p2))) /\
          ((weierstrass_curve (f,a,b) NONE
            ==> weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) NONE)
                NONE =
                NONE) /\
           (!p1 p2.
                weierstrass_curve (f,a,b) (SOME (p1,p2))
                ==> weierstrass_add (f,a,b)
                    (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                    (SOME (p1,p2)) =
                    NONE)) /\
          ((!p1 p2.
                weierstrass_curve (f,a,b) NONE /\
                weierstrass_curve (f,a,b) (SOME (p1,p2))
                ==> weierstrass_add (f,a,b) NONE (SOME (p1,p2)) =
                    weierstrass_add (f,a,b) (SOME (p1,p2)) NONE) /\
           (!p1 p2.
                (weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                 weierstrass_curve (f,a,b) NONE
                 ==> weierstrass_add (f,a,b) (SOME (p1,p2)) NONE =
                     weierstrass_add (f,a,b) NONE (SOME (p1,p2))) /\
                (!p1' p2'.
                     weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                     weierstrass_curve (f,a,b) (SOME (p1',p2'))
                     ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                         (SOME (p1',p2')) =
                         weierstrass_add (f,a,b) (SOME (p1',p2'))
                         (SOME (p1,p2))))) /\
          ((weierstrass_curve (f,a,b) NONE
            ==> weierstrass_neg (f,a,b) (weierstrass_neg (f,a,b) NONE) =
                NONE) /\
           (!p1 p2.
                weierstrass_curve (f,a,b) (SOME (p1,p2))
                ==> weierstrass_neg (f,a,b)
                    (weierstrass_neg (f,a,b) (SOME (p1,p2))) =
                    SOME (p1,p2))) /\
          (((weierstrass_curve (f,a,b) NONE
             ==> weierstrass_neg (f,a,b)
                 (weierstrass_add (f,a,b) NONE NONE) =
                 weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) NONE)
                 (weierstrass_neg (f,a,b) NONE)) /\
            (!p1 p2.
                 weierstrass_curve (f,a,b) NONE /\
                 weierstrass_curve (f,a,b) (SOME (p1,p2))
                 ==> weierstrass_neg (f,a,b)
                     (weierstrass_add (f,a,b) NONE (SOME (p1,p2))) =
                     weierstrass_add (f,a,b)
                     (weierstrass_neg (f,a,b) NONE)
                     (weierstrass_neg (f,a,b) (SOME (p1,p2))))) /\
           (!p1 p2.
                (weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                 weierstrass_curve (f,a,b) NONE
                 ==> weierstrass_neg (f,a,b)
                     (weierstrass_add (f,a,b) (SOME (p1,p2)) NONE) =
                     weierstrass_add (f,a,b)
                     (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                     (weierstrass_neg (f,a,b) NONE)) /\
                (!p1' p2'.
                     weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                     weierstrass_curve (f,a,b) (SOME (p1',p2'))
                     ==> weierstrass_neg (f,a,b)
                         (weierstrass_add (f,a,b) (SOME (p1,p2))
                         (SOME (p1',p2'))) =
                         weierstrass_add (f,a,b)
                         (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                         (weierstrass_neg (f,a,b) (SOME (p1',p2')))))) /\
          (((weierstrass_curve (f,a,b) NONE
             ==> weierstrass_add (f,a,b) NONE
                 (weierstrass_add (f,a,b) NONE NONE) =
                 weierstrass_add (f,a,b)
                 (weierstrass_add (f,a,b) NONE NONE)
                 NONE) /\
            (!p1 p2.
                 weierstrass_curve (f,a,b) NONE /\
                 weierstrass_curve (f,a,b) (SOME (p1,p2))
                 ==> weierstrass_add (f,a,b) NONE
                     (weierstrass_add (f,a,b) NONE (SOME (p1,p2))) =
                     weierstrass_add (f,a,b)
                     (weierstrass_add (f,a,b) NONE NONE)
                     (SOME (p1,p2)))) /\
           (!p1 p2.
                (weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                 weierstrass_curve (f,a,b) NONE
                 ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                     (weierstrass_add (f,a,b) (SOME (p1,p2)) NONE) =
                     weierstrass_add (f,a,b)
                     (weierstrass_add (f,a,b) (SOME (p1,p2))
                     (SOME (p1,p2)))
                     NONE) /\
                (!p1' p2'.
                     weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                     weierstrass_curve (f,a,b) (SOME (p1',p2'))
                     ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                         (weierstrass_add (f,a,b) (SOME (p1,p2))
                         (SOME (p1',p2'))) =
                         weierstrass_add (f,a,b)
                         (weierstrass_add (f,a,b) (SOME (p1,p2))
                         (SOME (p1,p2)))
                         (SOME (p1',p2'))))) /\
          (((weierstrass_curve (f,a,b) NONE
             ==> weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) NONE)
                 (weierstrass_add (f,a,b) NONE NONE) =
                 NONE) /\
            (!p1 p2.
                 weierstrass_curve (f,a,b) NONE /\
                 weierstrass_curve (f,a,b) (SOME (p1,p2))
                 ==> weierstrass_add (f,a,b)
                     (weierstrass_neg (f,a,b) NONE)
                     (weierstrass_add (f,a,b) NONE (SOME (p1,p2))) =
                     SOME (p1,p2))) /\
           (!p1 p2.
                (weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                 weierstrass_curve (f,a,b) NONE
                 ==> weierstrass_add (f,a,b)
                     (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                     (weierstrass_add (f,a,b) (SOME (p1,p2)) NONE) =
                     NONE) /\
                (!p1' p2'.
                     weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
                     weierstrass_curve (f,a,b) (SOME (p1',p2'))
                     ==> weierstrass_add (f,a,b)
                         (weierstrass_neg (f,a,b) (SOME (p1,p2)))
                         (weierstrass_add (f,a,b) (SOME (p1,p2))
                         (SOME (p1',p2'))) =
                         SOME (p1',p2')))) /\
          (!p1 p2 p1' p2' p1'' p2'' p1''' p2''' p1'''' p2''''.
               weierstrass_curve (f,a,b) (SOME (p1,p2)) /\
               weierstrass_curve (f,a,b) (SOME (p1',p2')) /\
               weierstrass_curve (f,a,b) (SOME (p1'',p2'')) /\
               weierstrass_curve (f,a,b) (SOME (p1''',p2''')) /\
               weierstrass_curve (f,a,b) (SOME (p1'''',p2''''))
               ==> ~(SOME (p1,p2) = NONE) /\
                   ~(SOME (p1',p2') = NONE) /\
                   ~(SOME (p1'',p2'') = NONE) /\
                   ~(SOME (p1''',p2''') = NONE) /\
                   ~(SOME (p1'''',p2'''') = NONE) /\
                   ~(SOME (p1',p2') = SOME (p1,p2) \/
                     SOME (p1',p2') =
                     weierstrass_neg (f,a,b) (SOME (p1,p2))) /\
                   ~(SOME (p1'',p2'') = SOME (p1',p2') \/
                     SOME (p1'',p2'') =
                     weierstrass_neg (f,a,b) (SOME (p1',p2'))) /\
                   ~(SOME (p1'',p2'') = SOME (p1,p2) \/
                     SOME (p1'',p2'') =
                     weierstrass_neg (f,a,b) (SOME (p1,p2))) /\
                   ~(SOME (p1'',p2'') = SOME (p1''',p2''') \/
                     SOME (p1'',p2'') =
                     weierstrass_neg (f,a,b) (SOME (p1''',p2'''))) /\
                   ~(SOME (p1,p2) = SOME (p1'''',p2'''') \/
                     SOME (p1,p2) =
                     weierstrass_neg (f,a,b) (SOME (p1'''',p2'''')))
               ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1',p2')) =
                   SOME (p1''',p2''') /\
                   weierstrass_add (f,a,b) (SOME (p1',p2'))
                   (SOME (p1'',p2'')) =
                   SOME (p1'''',p2'''')
               ==> weierstrass_add (f,a,b) (SOME (p1,p2))
                   (SOME (p1'''',p2'''')) =
                   weierstrass_add (f,a,b) (SOME (p1''',p2'''))
                   (SOME (p1'',p2''))) [1563]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  (Stdlib.List.cons (CONJUNCT1 weierstrass_curve)
     (Stdlib.List.cons (CONJUNCT1 weierstrass_neg)
        (fst (chop_list 2 (CONJUNCTS weierstrass_add)))))),6,5,4,11,10,9,1562;
          weierstrass_curve (f,a,b) NONE /\
          (!p.
               weierstrass_curve (f,a,b) p
               ==> weierstrass_curve (f,a,b)
                   (weierstrass_neg (f,a,b) p)) /\
          (!p q.
               weierstrass_curve (f,a,b) p /\
               weierstrass_curve (f,a,b) q
               ==> weierstrass_curve (f,a,b)
                   (weierstrass_add (f,a,b) p q)) /\
          (!p.
               weierstrass_curve (f,a,b) p
               ==> weierstrass_add (f,a,b) NONE p = p) /\
          (!p.
               weierstrass_curve (f,a,b) p
               ==> weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) p)
                   p =
                   NONE) /\
          (!p q.
               weierstrass_curve (f,a,b) p /\
               weierstrass_curve (f,a,b) q
               ==> weierstrass_add (f,a,b) p q =
                   weierstrass_add (f,a,b) q p) /\
          (!p.
               weierstrass_curve (f,a,b) p
               ==> weierstrass_neg (f,a,b) (weierstrass_neg (f,a,b) p) =
                   p) /\
          (!p q.
               weierstrass_curve (f,a,b) p /\
               weierstrass_curve (f,a,b) q
               ==> weierstrass_neg (f,a,b)
                   (weierstrass_add (f,a,b) p q) =
                   weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) p)
                   (weierstrass_neg (f,a,b) q)) /\
          (!p q.
               weierstrass_curve (f,a,b) p /\
               weierstrass_curve (f,a,b) q
               ==> weierstrass_add (f,a,b) p
                   (weierstrass_add (f,a,b) p q) =
                   weierstrass_add (f,a,b)
                   (weierstrass_add (f,a,b) p p)
                   q) /\
          (!p q.
               weierstrass_curve (f,a,b) p /\
               weierstrass_curve (f,a,b) q
               ==> weierstrass_add (f,a,b) (weierstrass_neg (f,a,b) p)
                   (weierstrass_add (f,a,b) p q) =
                   q) /\
          (!p q r u v.
               weierstrass_curve (f,a,b) p /\
               weierstrass_curve (f,a,b) q /\
               weierstrass_curve (f,a,b) r /\
               weierstrass_curve (f,a,b) u /\
               weierstrass_curve (f,a,b) v
               ==> ~(p = NONE) /\
                   ~(q = NONE) /\
                   ~(r = NONE) /\
                   ~(u = NONE) /\
                   ~(v = NONE) /\
                   ~(q = p \/ q = weierstrass_neg (f,a,b) p) /\
                   ~(r = q \/ r = weierstrass_neg (f,a,b) q) /\
                   ~(r = p \/ r = weierstrass_neg (f,a,b) p) /\
                   ~(r = u \/ r = weierstrass_neg (f,a,b) u) /\
                   ~(p = v \/ p = weierstrass_neg (f,a,b) v)
               ==> weierstrass_add (f,a,b) p q = u /\
                   weierstrass_add (f,a,b) q r = v
               ==> weierstrass_add (f,a,b) p v =
                   weierstrass_add (f,a,b) u r) [1564]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM]),6,5,4,11,10,9,1563;
          ?neg id.
              weierstrass_curve (f,a,b) id /\
              (!p.
                   weierstrass_curve (f,a,b) p
                   ==> weierstrass_curve (f,a,b) (neg p)) /\
              (!p q.
                   weierstrass_curve (f,a,b) p /\
                   weierstrass_curve (f,a,b) q
                   ==> weierstrass_curve (f,a,b)
                       (weierstrass_add (f,a,b) p q)) /\
              (!p.
                   weierstrass_curve (f,a,b) p
                   ==> weierstrass_add (f,a,b) id p = p) /\
              (!p.
                   weierstrass_curve (f,a,b) p
                   ==> weierstrass_add (f,a,b) (neg p) p = id) /\
              (!p q.
                   weierstrass_curve (f,a,b) p /\
                   weierstrass_curve (f,a,b) q
                   ==> weierstrass_add (f,a,b) p q =
                       weierstrass_add (f,a,b) q p) /\
              (!p. weierstrass_curve (f,a,b) p ==> neg (neg p) = p) /\
              (!p q.
                   weierstrass_curve (f,a,b) p /\
                   weierstrass_curve (f,a,b) q
                   ==> neg (weierstrass_add (f,a,b) p q) =
                       weierstrass_add (f,a,b) (neg p) (neg q)) /\
              (!p q.
                   weierstrass_curve (f,a,b) p /\
                   weierstrass_curve (f,a,b) q
                   ==> weierstrass_add (f,a,b) p
                       (weierstrass_add (f,a,b) p q) =
                       weierstrass_add (f,a,b)
                       (weierstrass_add (f,a,b) p p)
                       q) /\
              (!p q.
                   weierstrass_curve (f,a,b) p /\
                   weierstrass_curve (f,a,b) q
                   ==> weierstrass_add (f,a,b) (neg p)
                       (weierstrass_add (f,a,b) p q) =
                       q) /\
              (!p q r u v.
                   weierstrass_curve (f,a,b) p /\
                   weierstrass_curve (f,a,b) q /\
                   weierstrass_curve (f,a,b) r /\
                   weierstrass_curve (f,a,b) u /\
                   weierstrass_curve (f,a,b) v
                   ==> ~(p = id) /\
                       ~(q = id) /\
                       ~(r = id) /\
                       ~(u = id) /\
                       ~(v = id) /\
                       ~(q = p \/ q = neg p) /\
                       ~(r = q \/ r = neg q) /\
                       ~(r = p \/ r = neg p) /\
                       ~(r = u \/ r = neg u) /\
                       ~(p = v \/ p = neg v)
                   ==> weierstrass_add (f,a,b) p q = u /\
                       weierstrass_add (f,a,b) q r = v
                   ==> weierstrass_add (f,a,b) p v =
                       weierstrass_add (f,a,b) u r) [1565]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "weierstrass_neg(f,a:A,b)"; parse_term "NONE:(A#A)option"]),6,5,4,11,10,9,1564;
          !p q r.
              weierstrass_curve (f,a,b) p /\
              weierstrass_curve (f,a,b) q /\
              weierstrass_curve (f,a,b) r
              ==> weierstrass_add (f,a,b) p
                  (weierstrass_add (f,a,b) q r) =
                  weierstrass_add (f,a,b) (weierstrass_add (f,a,b) p q)
                  r [1566]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ASSOCIATIVITY_LEMMA),6,5,4,11,10,9,1565;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP; GSYM CONJ_ASSOC; RIGHT_IMP_FORALL_THM]),6,5,4,11,10,9,1566;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT DISCH_TAC),6,5,4,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:A"; parse_term "b:A"]),6,5,4,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
  !(f :(A)ring) a b p q r.
      field (f :(A)ring) /\
      ~num_divides (ring_char (f :(A)ring)) 2 /\
      ~num_divides (ring_char (f :(A)ring)) 3 /\
      weierstrass_nonsingular ((f :(A)ring),a,b) /\
      a IN ring_carrier (f :(A)ring) /\
      b IN ring_carrier (f :(A)ring) /\
      weierstrass_curve ((f :(A)ring),a,b) p /\
      weierstrass_curve ((f :(A)ring),a,b) q /\
      weierstrass_curve ((f :(A)ring),a,b) r
      ==> weierstrass_add ((f :(A)ring),a,b) p
          (weierstrass_add ((f :(A)ring),a,b) q r) =
          weierstrass_add ((f :(A)ring),a,b)
          (weierstrass_add ((f :(A)ring),a,b) p q)
          r [1567]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FIELD_CHAR_NOT23]),1567;
|miz}));;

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

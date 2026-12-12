(* ========================================================================= *)
(* The SECG-recommended elliptic curve secp256k1.                            *)
(* ========================================================================= *)

needs "EC/weierstrass.ml";;
needs "EC/excluderoots.ml";;
needs "EC/computegroup.ml";;

add_curve weierstrass_curve;;
add_curveneg weierstrass_neg;;
add_curveadd weierstrass_add;;

(* ------------------------------------------------------------------------- *)
(* The SECG curve parameters, copied from the SEC 2 document.                *)
(* See https://www.secg.org/sec2-v2.pdf                                      *)
(* ------------------------------------------------------------------------- *)

let p_256k1 = define `p_256k1 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F`;;
let n_256k1 = define `n_256k1 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141`;;
let G_256K1 = define `G_256K1 = SOME(&0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798:int,&0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8:int)`;;

let secp256k1 = define
 `secp256k1 = (integer_mod_ring p_256k1,&0:int,&7:int)`;;

(* ------------------------------------------------------------------------- *)
(* Also parameters beta and lambda for an endomorphism.                      *)
(* ------------------------------------------------------------------------- *)

let p256k1_beta = define `p256k1_beta = 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee`;;
let p256k1_lambda = define `p256k1_lambda = 0x5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72`;;

(* ------------------------------------------------------------------------- *)
(* Primality of the field characteristic and group order.                    *)
(* ------------------------------------------------------------------------- *)

let P_256K1 = Miz3_inline.prove
 (`p_256k1 = 2 EXP 256 - 2 EXP 32 - 977`,
  ("@binding:EC/secp256k1.ml:36:4:P_256K1:0", {miz|p_256k1 = 2 EXP 256 - 2 EXP 32 - 977 by (REWRITE_TAC [p_256k1] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let P_256K1_ALT = Miz3_inline.prove
 (`p_256k1 =
   2 EXP 256 - 2 EXP 32 - 2 EXP 9 - 2 EXP 8 - 2 EXP 7 - 2 EXP 6 - 2 EXP 4 - 1`,
  ("@binding:EC/secp256k1.ml:40:4:P_256K1_ALT:0", {miz|p_256k1 =
2 EXP 256 -
2 EXP 32 -
2 EXP 9 -
2 EXP 8 -
2 EXP 7 -
2 EXP 6 -
2 EXP 4 -
1 by (REWRITE_TAC [p_256k1] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let PRIME_P256K1 = time Miz3_inline.prove
 (`prime p_256k1`,
  ("@binding:EC/secp256k1.ml:45:4:PRIME_P256K1:0", {miz|prime p_256k1
proof
  prime
  115792089237316195423570985008687907853269984665640564039457584007908834671663 [sufficient] by (o) CONV_TAC PRIME_RULE
    ["2";
    "3";
    "5";
    "7";
    "11";
    "13";
    "17";
    "19";
    "29";
    "31";
    "41";
    "53";
    "67";
    "83";
    "97";
    "101";
    "103";
    "131";
    "239";
    "271";
    "419";
    "443";
    "887";
    "971";
    "1373";
    "1627";
    "2621";
    "2657";
    "4423";
    "5323";
    "7723";
    "13441";
    "20113";
    "24809";
    "41201";
    "96557";
    "1206781";
    "7240687";
    "13331831";
    "107590001";
    "173378833005251801";
    "22149492674086928081353";
    "132896956044521568488119";
    "255515944373312847190720520512484175977";
    "205115282021455665897114700593932402728804164701536103180137503955397371"];
qed by REWRITE_TAC [p_256k1], sufficient;
|miz}));;

let PRIME_N256K1 = time Miz3_inline.prove
 (`prime n_256k1`,
  ("@binding:EC/secp256k1.ml:57:4:PRIME_N256K1:0", {miz|prime n_256k1
proof
  prime
  115792089237316195423570985008687907852837564279074904382605163141518161494337 [sufficient] by (o) CONV_TAC PRIME_RULE
    ["2";
    "3";
    "5";
    "7";
    "11";
    "13";
    "17";
    "19";
    "23";
    "29";
    "37";
    "41";
    "59";
    "67";
    "73";
    "97";
    "109";
    "113";
    "149";
    "199";
    "293";
    "461";
    "631";
    "797";
    "1409";
    "1871";
    "2011";
    "2731";
    "2861";
    "4051";
    "9349";
    "16699";
    "28181";
    "85831";
    "120233";
    "305873";
    "1627771";
    "4681609";
    "44706919";
    "545358713";
    "297159362677";
    "107361793816595537";
    "174723607534414371449";
    "29047611873442575647497758179";
    "341948486974166000522343609283189"];
qed by REWRITE_TAC [n_256k1], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group and proof of its key properties.            *)
(* ------------------------------------------------------------------------- *)

let p256k1_group = define
 `p256k1_group = weierstrass_group(integer_mod_ring p_256k1,&0,&7)`;;

let P256K1_GROUP = Miz3_inline.prove
 (`group_carrier p256k1_group =
     weierstrass_curve(integer_mod_ring p_256k1,&0,&7) /\
   group_id p256k1_group =
     NONE /\
   group_inv p256k1_group =
     weierstrass_neg(integer_mod_ring p_256k1,&0,&7) /\
   group_mul p256k1_group =
     weierstrass_add(integer_mod_ring p_256k1,&0,&7)`,
  ("@binding:EC/secp256k1.ml:76:4:P256K1_GROUP:0", {miz|group_carrier p256k1_group =
weierstrass_curve (integer_mod_ring p_256k1,&0,&7) /\
group_id p256k1_group = NONE /\
group_inv p256k1_group =
weierstrass_neg (integer_mod_ring p_256k1,&0,&7) /\
group_mul p256k1_group =
weierstrass_add (integer_mod_ring p_256k1,&0,&7)
proof
  ~(115792089237316195423570985008687907853269984665640564039457584007908834671663 =
    2) /\
  ~(115792089237316195423570985008687907853269984665640564039457584007908834671663 =
    3) /\
  &0 IN
  ring_carrier
  (integer_mod_ring
  115792089237316195423570985008687907853269984665640564039457584007908834671663) /\
  &7 IN
  ring_carrier
  (integer_mod_ring
  115792089237316195423570985008687907853269984665640564039457584007908834671663) /\
  ~(ring_add
    (integer_mod_ring
    115792089237316195423570985008687907853269984665640564039457584007908834671663)
    (ring_mul
     (integer_mod_ring
     115792089237316195423570985008687907853269984665640564039457584007908834671663)
     (ring_of_num
      (integer_mod_ring
      115792089237316195423570985008687907853269984665640564039457584007908834671663)
     4)
    (ring_pow
     (integer_mod_ring
     115792089237316195423570985008687907853269984665640564039457584007908834671663)
     (&0)
    3))
    (ring_mul
     (integer_mod_ring
     115792089237316195423570985008687907853269984665640564039457584007908834671663)
     (ring_of_num
      (integer_mod_ring
      115792089237316195423570985008687907853269984665640564039457584007908834671663)
     27)
    (ring_pow
     (integer_mod_ring
     115792089237316195423570985008687907853269984665640564039457584007908834671663)
     (&7)
    2)) =
    ring_0
    (integer_mod_ring
    115792089237316195423570985008687907853269984665640564039457584007908834671663)) [sufficient4] by (SIMP_TAC [INTEGER_MOD_RING_CLAUSES; ARITH; IN_ELIM_THM] THEN CONV_TAC INT_REDUCE_CONV);
  ~(p_256k1 = 2) /\
  ~(p_256k1 = 3) /\
  &0 IN ring_carrier (integer_mod_ring p_256k1) /\
  &7 IN ring_carrier (integer_mod_ring p_256k1) /\
  weierstrass_nonsingular (integer_mod_ring p_256k1,&0,&7) [sufficient3] by REWRITE_TAC [p_256k1; weierstrass_nonsingular], sufficient4;
  field (integer_mod_ring p_256k1) /\
  ~(ring_char (integer_mod_ring p_256k1) = 2) /\
  ~(ring_char (integer_mod_ring p_256k1) = 3) /\
  &0 IN ring_carrier (integer_mod_ring p_256k1) /\
  &7 IN ring_carrier (integer_mod_ring p_256k1) /\
  weierstrass_nonsingular (integer_mod_ring p_256k1,&0,&7) [sufficient2] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_P256K1], sufficient3;
  group_carrier (weierstrass_group (integer_mod_ring p_256k1,&0,&7)) =
  weierstrass_curve (integer_mod_ring p_256k1,&0,&7) /\
  group_id (weierstrass_group (integer_mod_ring p_256k1,&0,&7)) = NONE /\
  group_inv (weierstrass_group (integer_mod_ring p_256k1,&0,&7)) =
  weierstrass_neg (integer_mod_ring p_256k1,&0,&7) /\
  group_mul (weierstrass_group (integer_mod_ring p_256k1,&0,&7)) =
  weierstrass_add (integer_mod_ring p_256k1,&0,&7) [sufficient] by MATCH_MP_TAC WEIERSTRASS_GROUP, sufficient2;
qed by REWRITE_TAC [p256k1_group], sufficient;
|miz}));;

add_ecgroup [p_256k1] P256K1_GROUP;;

let NO_ROOTS_256K1 = Miz3_inline.prove
 (`!x:int. ~((x pow 3 + &7 == &0) (mod &p_256k1))`,
  ("@binding:EC/secp256k1.ml:94:4:NO_ROOTS_256K1:0", {miz|!(x:int).
    ~((int_add:int->int->int) ((int_pow:int->num->int) (x:int) 3)
      ((int_of_num:num->int)7) ==
      (int_of_num:num->int)0)
     ((int_mod:int->int->int->bool)
     ((int_of_num:num->int)(p_256k1:num))) [1] by EXCLUDE_MODULAR_CUBIC_ROOTS_TAC PRIME_P256K1 [p_256k1];
|miz}));;

let GENERATOR_IN_GROUP_CARRIER_256K1 = Miz3_inline.prove
 (`G_256K1 IN group_carrier p256k1_group`,
  ("@binding:EC/secp256k1.ml:98:4:GENERATOR_IN_GROUP_CARRIER_256K1:0", {miz|G_256K1 IN group_carrier p256k1_group by (REWRITE_TAC [G_256K1] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_G256K1 = Miz3_inline.prove
 (`group_element_order p256k1_group G_256K1 = n_256k1`,
  ("@binding:EC/secp256k1.ml:102:4:GROUP_ELEMENT_ORDER_G256K1:0", {miz|(group_element_order:((int#int)option)group->(int#int)option->num)
(p256k1_group:((int#int)option)group)
(G_256K1:(int#int)option) =
(n_256k1:num) [1]
proof
  (NONE:(int#int)option) = (NONE:(int#int)option) [2] by REFL_TAC;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p256k1_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)55066263022277343669578718895168534326250603453777594175500187360389116729240,
   (int_of_num:num->int)32670510020758816978083085130507043184471273380659243275938904335757337482424))
  115792089237316195423570985008687907852837564279074904382605163141518161494337 =
  (NONE:(int#int)option) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV ECGROUP_POW_CONV)),2;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p256k1_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)55066263022277343669578718895168534326250603453777594175500187360389116729240,
   (int_of_num:num->int)32670510020758816978083085130507043184471273380659243275938904335757337482424))
  (n_256k1:num) =
  (NONE:(int#int)option) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [n_256k1]),3;
  ~((G_256K1:(int#int)option) =
    (group_id:((int#int)option)group->(int#int)option)
    (p256k1_group:((int#int)option)group)) /\
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p256k1_group:((int#int)option)group)
  (G_256K1:(int#int)option)
  (n_256k1:num) =
  (group_id:((int#int)option)group->(int#int)option)
  (p256k1_group:((int#int)option)group) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [G_256K1; el 1 (CONJUNCTS P256K1_GROUP); option_DISTINCT]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [GROUP_ELEMENT_ORDER_UNIQUE_PRIME;
  GENERATOR_IN_GROUP_CARRIER_256K1;
  PRIME_N256K1]),5;
|miz}));;

let FINITE_GROUP_CARRIER_P256K1 = Miz3_inline.prove
 (`FINITE(group_carrier p256k1_group)`,
  ("@binding:EC/secp256k1.ml:111:4:FINITE_GROUP_CARRIER_P256K1:0", {miz|FINITE (group_carrier p256k1_group)
proof
  ~(p_256k1 = 0) [sufficient3] by (REWRITE_TAC [p_256k1] THEN CONV_TAC NUM_REDUCE_CONV);
  field (integer_mod_ring p_256k1) /\
  FINITE (ring_carrier (integer_mod_ring p_256k1)) [sufficient2] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING; PRIME_P256K1], sufficient3;
  FINITE (weierstrass_curve (integer_mod_ring p_256k1,&0,&7)) [sufficient] by MATCH_MP_TAC FINITE_WEIERSTRASS_CURVE, sufficient2;
qed by REWRITE_TAC [P256K1_GROUP], sufficient;
|miz}));;

let SIZE_P256K1_GROUP = Miz3_inline.prove
 (`group_carrier p256k1_group HAS_SIZE n_256k1`,
  ("@binding:EC/secp256k1.ml:118:4:SIZE_P256K1_GROUP:0", {miz|group_carrier p256k1_group HAS_SIZE n_256k1
proof
  exists a.
      FINITE (group_carrier p256k1_group) /\
      CARD (group_carrier p256k1_group) < 3 * n_256k1 /\
      (forall x.
           x IN group_carrier p256k1_group /\
           group_inv p256k1_group x = x
           ==> x = group_id p256k1_group) /\
      a IN group_carrier p256k1_group /\
      group_element_order p256k1_group a = n_256k1 [sufficient]
  proof
    take G_256K1;
    CARD (weierstrass_curve (integer_mod_ring p_256k1,&0,&7)) < 3 * n_256k1 /\
    (forall x.
         x IN weierstrass_curve (integer_mod_ring p_256k1,&0,&7) /\
         weierstrass_neg (integer_mod_ring p_256k1,&0,&7) x = x
         ==> x = NONE) [sufficient3]
    proof
      thus CARD (weierstrass_curve (integer_mod_ring p_256k1,&0,&7)) < 3 * n_256k1
      proof
        ~(p_256k1 = 0) [first2] by (REWRITE_TAC [p_256k1] THEN CONV_TAC NUM_REDUCE_CONV);
        CARD (weierstrass_curve (integer_mod_ring p_256k1,&0,&7)) <=
        2 * CARD (ring_carrier (integer_mod_ring p_256k1)) + 1
        ==> CARD (weierstrass_curve (integer_mod_ring p_256k1,&0,&7)) <
            3 * n_256k1 [second2]
        proof
          231584178474632390847141970017375815706539969331281128078915168015817669343327 <
          3 * n_256k1 [sufficient25] by (REWRITE_TAC [n_256k1] THEN CONV_TAC NUM_REDUCE_CONV);
          2 * CARD (ring_carrier (integer_mod_ring p_256k1)) + 1 < 3 * n_256k1 [sufficient24] by SIMP_TAC [CARD_INTEGER_MOD_RING; p_256k1; ARITH], sufficient25;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] LET_TRANS), sufficient24;
        (~(p_256k1 = 0)
         ==> CARD (weierstrass_curve (integer_mod_ring p_256k1,&0,&7)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_256k1)) + 1)
        ==> CARD (weierstrass_curve (integer_mod_ring p_256k1,&0,&7)) <
            3 * n_256k1 [sufficient23] by ANTS_TAC, first2, second2;
        (prime p_256k1 /\ ~(p_256k1 = 0)
         ==> CARD (weierstrass_curve (integer_mod_ring p_256k1,&0,&7)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_256k1)) + 1)
        ==> CARD (weierstrass_curve (integer_mod_ring p_256k1,&0,&7)) <
            3 * n_256k1 [sufficient22] by REWRITE_TAC [PRIME_P256K1], sufficient23;
        (field (integer_mod_ring p_256k1) /\
         FINITE (ring_carrier (integer_mod_ring p_256k1))
         ==> CARD (weierstrass_curve (integer_mod_ring p_256k1,&0,&7)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_256k1)) + 1)
        ==> CARD (weierstrass_curve (integer_mod_ring p_256k1,&0,&7)) <
            3 * n_256k1 [sufficient21] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING], sufficient22;
      qed by W
        ((o)
           ((o)
              ((o) MP_TAC
                 (PART_MATCH ((o) lhand rand) CARD_BOUND_WEIERSTRASS_CURVE)) lhand)
           snd), sufficient21;
      thus forall x.
          x IN weierstrass_curve (integer_mod_ring p_256k1,&0,&7) /\
          weierstrass_neg (integer_mod_ring p_256k1,&0,&7) x = x
          ==> x = NONE
      proof
        now [sufficient6]
          let x y be int;
          thus ~((x IN ring_carrier (integer_mod_ring p_256k1) /\
             y IN ring_carrier (integer_mod_ring p_256k1) /\
             ring_pow (integer_mod_ring p_256k1) y 2 =
             ring_add (integer_mod_ring p_256k1)
             (ring_pow (integer_mod_ring p_256k1) x 3)
             (ring_add (integer_mod_ring p_256k1)
              (ring_mul (integer_mod_ring p_256k1) (&0) x)
             (&7))) /\
            SOME (x,ring_neg (integer_mod_ring p_256k1) y) = SOME (x,y))
          proof
            ~(((&0 <= x /\
                x <
                &115792089237316195423570985008687907853269984665640564039457584007908834671663) /\
               (&0 <= y /\
                y <
                &115792089237316195423570985008687907853269984665640564039457584007908834671663) /\
               y pow 2 rem
               &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
               (x pow 3 + &0 * x + &7) rem
               &115792089237316195423570985008687907853269984665640564039457584007908834671663) /\
              --y rem
              &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
              y) [sufficient11]
            proof
              cases;
              suppose y = &0 [case_hyp];
                now [sufficient14]
                  assume &0 <= x [hyp];
                  assume x <
                  &115792089237316195423570985008687907853269984665640564039457584007908834671663 [hyp2];
                  thus (x pow 3 + &0 * x + &7) rem
                  &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
                  &0
                  ==> false
                  proof
                    ~(x pow 3 + &7 == &0) (mod &p_256k1)
                    ==> (x pow 3 + &0 * x + &7) rem
                        &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
                        &0
                    ==> false [sufficient15] by REWRITE_TAC [INT_MUL_LZERO; INT_ADD_LID; GSYM INT_REM_EQ; p_256k1; INT_REM_ZERO];
                  qed by MP_TAC (SPEC `x:int` NO_ROOTS_256K1), case_hyp, hyp, hyp2, sufficient15;
                end;
                ~((&0 <= x /\
                   x <
                   &115792089237316195423570985008687907853269984665640564039457584007908834671663) /\
                  &0 =
                  (x pow 3 + &0 * x + &7) rem
                  &115792089237316195423570985008687907853269984665640564039457584007908834671663) [sufficient13] by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ((o) MP_TAC SYM)), case_hyp, sufficient14;
                ~((((&0 :int) <= x /\
                    x <
                    &115792089237316195423570985008687907853269984665640564039457584007908834671663) /\
                   ((&0 :int) <= (&0 :int) /\
                    (&0 :int) <
                    &115792089237316195423570985008687907853269984665640564039457584007908834671663) /\
                   (&0 :int) pow 2 rem
                   &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
                   (x pow 3 + (&0 :int) * x + &7) rem
                   &115792089237316195423570985008687907853269984665640564039457584007908834671663) /\
                  -- (&0 :int) rem
                  &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
                  (&0 :int)) [sufficient12] by CONV_TAC INT_REDUCE_CONV, case_hyp, sufficient13;
              qed by ASM_REWRITE_TAC [], case_hyp, sufficient12;
              suppose ~(y = &0) [case_hyp2];
                now [sufficient16]
                  assume &0 <= x [hyp3];
                  assume x <
                  &115792089237316195423570985008687907853269984665640564039457584007908834671663 [hyp4];
                  assume &0 <= y [hyp5];
                  assume y <
                  &115792089237316195423570985008687907853269984665640564039457584007908834671663 [hyp6];
                  assume y pow 2 rem
                  &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
                  (x pow 3 + &0 * x + &7) rem
                  &115792089237316195423570985008687907853269984665640564039457584007908834671663 [hyp7];
                  assume --y rem
                  &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
                  y [hyp8];
                  thus false
                  proof
                    y rem
                    &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
                    y
                    ==> --y rem
                        &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
                        y rem
                        &115792089237316195423570985008687907853269984665640564039457584007908834671663 [fact] by MATCH_MP
                      (INT_ARITH
                         `--y rem p = y ==> y rem p = y ==> (--y rem p = y rem p)`), hyp8;
                    y rem
                    &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
                    y [first] by ASM_SIMP_TAC [INT_REM_LT], case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                    --y rem
                    &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
                    y rem
                    &115792089237316195423570985008687907853269984665640564039457584007908834671663
                    ==> false [second]
                    proof
                      ~(&115792089237316195423570985008687907853269984665640564039457584007908834671663 divides
                        y) [sufficient20] by (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE)) THEN ASM_INT_ARITH_TAC), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                      (coprime
                       (&2,
                        &115792089237316195423570985008687907853269984665640564039457584007908834671663)
                       ==> &115792089237316195423570985008687907853269984665640564039457584007908834671663 divides
                           y)
                      ==> false [sufficient19] by REWRITE_TAC [GSYM num_coprime; ARITH; COPRIME_2], sufficient20;
                      ~(&115792089237316195423570985008687907853269984665640564039457584007908834671663 divides
                        &2 * y) [sufficient18] by DISCH_THEN
                        ((o) MP_TAC
                           (MATCH_MP
                              (INTEGER_RULE
                                 `p divides (a * b:int) ==> coprime(a,p) ==> p divides b`))), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient19;
                    qed by REWRITE_TAC
                      [INT_REM_EQ;
                      INTEGER_RULE `(--y:int == y) (mod p) <=> p divides (&2 * y)`], sufficient18;
                    (y rem
                     &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
                     y
                     ==> --y rem
                         &115792089237316195423570985008687907853269984665640564039457584007908834671663 =
                         y rem
                         &115792089237316195423570985008687907853269984665640564039457584007908834671663)
                    ==> false [sufficient17] by ANTS_TAC, case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first, second;
                  qed by MATCH_MP_TAC, sufficient17, fact;
                end;
              qed by STRIP_TAC, case_hyp2, sufficient16;
            end;
            ~((((&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int) =
                &0 \/
                &0 <= x /\
                x <
                (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int)) /\
               ((&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int) =
                &0 \/
                &0 <= y /\
                y <
                (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int)) /\
               y pow 2 rem
               (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int) =
               (x pow 3 + &0 * x + &7) rem
               (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int)) /\
              --y rem
              (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int) =
              y) [sufficient10] by CONV_TAC INT_REDUCE_CONV, sufficient11;
            ~(((&p_256k1 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_256k1) /\
               (&p_256k1 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_256k1) /\
               y pow 2 rem &p_256k1 = (x pow 3 + (&0 :int) * x + &7) rem &p_256k1) /\
              x,--y rem &p_256k1 = x,y) [sufficient9] by REWRITE_TAC [p_256k1; PAIR_EQ], sufficient10;
            ~(((&p_256k1 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_256k1) /\
               (&p_256k1 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_256k1) /\
               y pow 2 rem &p_256k1 =
               (x pow 3 rem &p_256k1 +
                (((&0 :int) * x) rem &p_256k1 + &7) rem &p_256k1) rem
               &p_256k1) /\
              x,--y rem &p_256k1 = x,y) [sufficient8] by CONV_TAC INT_REM_DOWN_CONV, sufficient9;
            ~((x IN ring_carrier (integer_mod_ring p_256k1) /\
               y IN ring_carrier (integer_mod_ring p_256k1) /\
               ring_pow (integer_mod_ring p_256k1) y 2 =
               ring_add (integer_mod_ring p_256k1)
               (ring_pow (integer_mod_ring p_256k1) x 3)
               (ring_add (integer_mod_ring p_256k1)
                (ring_mul (integer_mod_ring p_256k1) (&0) x)
               (&7))) /\
              x,ring_neg (integer_mod_ring p_256k1) y = x,y) [sufficient7] by REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES], sufficient8;
          qed by REWRITE_TAC [option_INJ], sufficient7;
        end;
        forall p1 p2.
            ~((p1 IN ring_carrier (integer_mod_ring p_256k1) /\
               p2 IN ring_carrier (integer_mod_ring p_256k1) /\
               ring_pow (integer_mod_ring p_256k1) p2 2 =
               ring_add (integer_mod_ring p_256k1)
               (ring_pow (integer_mod_ring p_256k1) p1 3)
               (ring_add (integer_mod_ring p_256k1)
                (ring_mul (integer_mod_ring p_256k1) (&0) p1)
               (&7))) /\
              SOME (p1,ring_neg (integer_mod_ring p_256k1) p2) = SOME (p1,p2)) [sufficient5] by MAP_EVERY X_GEN_TAC [`x:int`; `y:int`], sufficient6;
        forall p1 p2.
            weierstrass_curve (integer_mod_ring p_256k1,&0,&7) (SOME (p1,p2)) /\
            weierstrass_neg (integer_mod_ring p_256k1,&0,&7) (SOME (p1,p2)) =
            SOME (p1,p2)
            ==> SOME (p1,p2) = NONE [sufficient4] by REWRITE_TAC [weierstrass_curve; weierstrass_neg; option_DISTINCT], sufficient5;
      qed by REWRITE_TAC [FORALL_OPTION_THM; IN; FORALL_PAIR_THM], sufficient4;
    end;
    CARD (group_carrier p256k1_group) < 3 * n_256k1 /\
    (forall x.
         x IN group_carrier p256k1_group /\ group_inv p256k1_group x = x
         ==> x = group_id p256k1_group) [sufficient2] by REWRITE_TAC [P256K1_GROUP], sufficient3;
  qed by REWRITE_TAC
    [GENERATOR_IN_GROUP_CARRIER_256K1;
    GROUP_ELEMENT_ORDER_G256K1;
    FINITE_GROUP_CARRIER_P256K1], sufficient2;
qed by MATCH_MP_TAC GROUP_ADHOC_ORDER_UNIQUE_LEMMA, sufficient;
|miz}));;

let P256K1_GROUP_ORDER = Miz3_inline.prove
 (`CARD(group_carrier p256k1_group) = n_256k1`,
  ("@binding:EC/secp256k1.ml:156:4:P256K1_GROUP_ORDER:0", {miz|CARD (group_carrier p256k1_group) = n_256k1 by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] SIZE_P256K1_GROUP];
|miz}));;

let P256K1_GROUP_ELEMENT_ORDER = Miz3_inline.prove
 (`!P. P IN group_carrier p256k1_group
       ==> group_element_order p256k1_group P =
           if P = group_id p256k1_group then 1 else n_256k1`,
  ("@binding:EC/secp256k1.ml:160:4:P256K1_GROUP_ELEMENT_ORDER:0", {miz|forall P.
    P IN group_carrier p256k1_group
    ==> group_element_order p256k1_group P =
        (if P = group_id p256k1_group then 1 else n_256k1) by MESON_TAC
  [SIZE_P256K1_GROUP; HAS_SIZE; GROUP_ELEMENT_ORDER_PRIME; PRIME_N256K1];
|miz}));;

let GENERATED_P256K1_GROUP = Miz3_inline.prove
 (`subgroup_generated p256k1_group {G_256K1} = p256k1_group`,
  ("@binding:EC/secp256k1.ml:167:4:GENERATED_P256K1_GROUP:0", {miz|subgroup_generated p256k1_group {G_256K1} = p256k1_group
proof
  group_element_order p256k1_group G_256K1 =
  CARD (group_carrier p256k1_group) [sufficient] by REWRITE_TAC
    [GROUP_ELEMENT_ORDER_G256K1; REWRITE_RULE [HAS_SIZE] SIZE_P256K1_GROUP];
qed by SIMP_TAC
  [SUBGROUP_GENERATED_ELEMENT_ORDER;
  GENERATOR_IN_GROUP_CARRIER_256K1;
  FINITE_GROUP_CARRIER_P256K1], sufficient;
|miz}));;

let CYCLIC_P256K1_GROUP = Miz3_inline.prove
 (`cyclic_group p256k1_group`,
  ("@binding:EC/secp256k1.ml:175:4:CYCLIC_P256K1_GROUP:0", {miz|cyclic_group p256k1_group by MESON_TAC [CYCLIC_GROUP_ALT; GENERATED_P256K1_GROUP];
|miz}));;

let ABELIAN_P256K1_GROUP = Miz3_inline.prove
 (`abelian_group p256k1_group`,
  ("@binding:EC/secp256k1.ml:179:4:ABELIAN_P256K1_GROUP:0", {miz|abelian_group p256k1_group by MESON_TAC [CYCLIC_P256K1_GROUP; CYCLIC_IMP_ABELIAN_GROUP];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Easily computable endomorphism of secp256k1 curve.                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_ENDOMORPHISM_TRIPLEX_BETA = Miz3_inline.prove
 (`group_endomorphism p256k1_group
        (weierstrass_triplex (integer_mod_ring p_256k1) (&p256k1_beta))`,
  ("@binding:EC/secp256k1.ml:187:4:GROUP_ENDOMORPHISM_TRIPLEX_BETA:0", {miz|group_endomorphism p256k1_group
(weierstrass_triplex (integer_mod_ring p_256k1) (&p256k1_beta))
proof
  prime
  115792089237316195423570985008687907853269984665640564039457584007908834671663 /\
  ((&0 :int) <= (&0 :int) /\
   (&0 :int) <
   (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int)) /\
  ((&0 :int) <= &7 /\
   &7 <
   (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int)) /\
  ~(((&4 rem
      (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int) *
      (&0 :int) pow 3 rem
      (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int)) rem
     (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int) +
     (&27 rem
      (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int) *
      &7 pow 2 rem
      (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int)) rem
     (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int)) rem
    (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int) =
    (&0 :int)) /\
  ((&0 :int) <=
   &55594575648329892869085402983802832744385952214688224221778511981742606582254 /\
   &55594575648329892869085402983802832744385952214688224221778511981742606582254 <
   (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int)) /\
  &55594575648329892869085402983802832744385952214688224221778511981742606582254 pow
  3 rem
  (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int) =
  &1 rem
  (&115792089237316195423570985008687907853269984665640564039457584007908834671663 :int) [sufficient3] by (REWRITE_TAC [REWRITE_RULE [p_256k1] PRIME_P256K1] THEN CONV_TAC INT_REDUCE_CONV);
  field (integer_mod_ring p_256k1) /\
  ~(ring_char (integer_mod_ring p_256k1) = 2) /\
  ~(ring_char (integer_mod_ring p_256k1) = 3) /\
  &0 IN ring_carrier (integer_mod_ring p_256k1) /\
  &7 IN ring_carrier (integer_mod_ring p_256k1) /\
  weierstrass_nonsingular (integer_mod_ring p_256k1,&0,&7) /\
  &p256k1_beta IN ring_carrier (integer_mod_ring p_256k1) /\
  ring_pow (integer_mod_ring p_256k1) (&p256k1_beta) 3 =
  ring_1 (integer_mod_ring p_256k1) /\
  &0 = ring_0 (integer_mod_ring p_256k1) [sufficient2] by SIMP_TAC
    [INTEGER_MOD_RING;
    INTEGER_MOD_RING_CHAR;
    INTEGER_MOD_RING_POW;
    p_256k1;
    IN_INSERT;
    FIELD_INTEGER_MOD_RING;
    ARITH;
    p256k1_beta;
    IN_ELIM_THM;
    weierstrass_nonsingular;
    INTEGER_MOD_RING_OF_NUM], sufficient3;
  group_endomorphism (weierstrass_group (integer_mod_ring p_256k1,&0,&7))
  (weierstrass_triplex (integer_mod_ring p_256k1) (&p256k1_beta)) [sufficient] by MATCH_MP_TAC GROUP_ENDOMORPHISM_TRIPLEX, sufficient2;
qed by REWRITE_TAC [p256k1_group], sufficient;
|miz}));;

let P256K1_TRIPLEX_BETA = Miz3_inline.prove
 (`!x. x IN group_carrier p256k1_group
       ==> weierstrass_triplex (integer_mod_ring p_256k1) (&p256k1_beta) x =
           group_pow p256k1_group x p256k1_lambda`,
  ("@binding:EC/secp256k1.ml:197:4:P256K1_TRIPLEX_BETA:0", {miz|!(x:(int#int)option).
    (x:(int#int)option) IN
    (group_carrier:((int#int)option)group->(int#int)option->bool)
    (p256k1_group:((int#int)option)group)
    ==> (weierstrass_triplex:(int)ring->int->(int#int)option->(int#int)option)
        ((integer_mod_ring:num->(int)ring) (p_256k1:num))
        ((int_of_num:num->int)(p256k1_beta:num))
        (x:(int#int)option) =
        (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
        (p256k1_group:((int#int)option)group)
        (x:(int#int)option)
        (p256k1_lambda:num) [1]
proof
  (G_256K1:(int#int)option) IN
  (group_carrier:((int#int)option)group->(int#int)option->bool)
  (p256k1_group:((int#int)option)group)
  ==> (weierstrass_triplex:(int)ring->int->(int#int)option->(int#int)option)
      ((integer_mod_ring:num->(int)ring) (p_256k1:num))
      ((int_of_num:num->int)(p256k1_beta:num))
      (G_256K1:(int#int)option) =
      (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
      (p256k1_group:((int#int)option)group)
      (G_256K1:(int#int)option)
      (p256k1_lambda:num) [2]
  proof
    assume (G_256K1:(int#int)option) IN
           (group_carrier:((int#int)option)group->(int#int)option->bool)
           (p256k1_group:((int#int)option)group) [3];
    (int_mul:int->int->int)
    ((int_of_num:num->int)55594575648329892869085402983802832744385952214688224221778511981742606582254)
    ((int_of_num:num->int)55066263022277343669578718895168534326250603453777594175500187360389116729240) rem
    (int_of_num:num->int)115792089237316195423570985008687907853269984665640564039457584007908834671663 =
    (int_of_num:num->int)85340279321737800624759429340272274763154997815782306132637707972559913914315 [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC INT_REDUCE_CONV),3;
    (ring_mul:(int)ring->int->int->int)
    ((integer_mod_ring:num->(int)ring) (p_256k1:num))
    ((int_of_num:num->int)55594575648329892869085402983802832744385952214688224221778511981742606582254)
    ((int_of_num:num->int)55066263022277343669578718895168534326250603453777594175500187360389116729240) =
    (int_of_num:num->int)85340279321737800624759429340272274763154997815782306132637707972559913914315 [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INTEGER_MOD_RING; p_256k1]),3,4;
    (SOME:int#int->(int#int)option)
    ((ring_mul:(int)ring->int->int->int)
    ((integer_mod_ring:num->(int)ring) (p_256k1:num))
    ((int_of_num:num->int)55594575648329892869085402983802832744385952214688224221778511981742606582254)
    ((int_of_num:num->int)55066263022277343669578718895168534326250603453777594175500187360389116729240),
    (int_of_num:num->int)32670510020758816978083085130507043184471273380659243275938904335757337482424) =
    (SOME:int#int->(int#int)option)
    ((int_of_num:num->int)85340279321737800624759429340272274763154997815782306132637707972559913914315,
    (int_of_num:num->int)32670510020758816978083085130507043184471273380659243275938904335757337482424) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [option_INJ; PAIR_EQ]),3,5;
    (SOME:int#int->(int#int)option)
    ((ring_mul:(int)ring->int->int->int)
    ((integer_mod_ring:num->(int)ring) (p_256k1:num))
    ((int_of_num:num->int)55594575648329892869085402983802832744385952214688224221778511981742606582254)
    ((int_of_num:num->int)55066263022277343669578718895168534326250603453777594175500187360389116729240),
    (int_of_num:num->int)32670510020758816978083085130507043184471273380659243275938904335757337482424) =
    (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
    (p256k1_group:((int#int)option)group)
    ((SOME:int#int->(int#int)option)
    ((int_of_num:num->int)55066263022277343669578718895168534326250603453777594175500187360389116729240,
    (int_of_num:num->int)32670510020758816978083085130507043184471273380659243275938904335757337482424))
    37718080363155996902926221483475020450927657555482586988616620542887997980018 [7]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (RAND_CONV ECGROUP_POW_CONV)),3,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [weierstrass_triplex; p256k1_beta; p256k1_lambda; G_256K1]),3,7;
  !(x:(int#int)option).
      (x:(int#int)option) IN
      (group_carrier:((int#int)option)group->(int#int)option->bool)
      (p256k1_group:((int#int)option)group) /\
      (x:(int#int)option) IN {(G_256K1:(int#int)option)}
      ==> (weierstrass_triplex:(int)ring->int->(int#int)option->(int#int)option)
          ((integer_mod_ring:num->(int)ring) (p_256k1:num))
          ((int_of_num:num->int)(p256k1_beta:num))
          (x:(int#int)option) =
          (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
          (p256k1_group:((int#int)option)group)
          (x:(int#int)option)
          (p256k1_lambda:num) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ_ALT; IN_SING; FORALL_UNWIND_THM2]),2;
  (group_endomorphism:((int#int)option)group->((int#int)option->(int#int)option)->bool)
  (p256k1_group:((int#int)option)group)
  (\(x:(int#int)option).
       (weierstrass_triplex:(int)ring->int->(int#int)option->(int#int)option)
       ((integer_mod_ring:num->(int)ring) (p_256k1:num))
       ((int_of_num:num->int)(p256k1_beta:num))
       (x:(int#int)option)) /\
  (!(x:(int#int)option).
       (x:(int#int)option) IN
       (group_carrier:((int#int)option)group->(int#int)option->bool)
       (p256k1_group:((int#int)option)group) /\
       (x:(int#int)option) IN {(G_256K1:(int#int)option)}
       ==> (weierstrass_triplex:(int)ring->int->(int#int)option->(int#int)option)
           ((integer_mod_ring:num->(int)ring) (p_256k1:num))
           ((int_of_num:num->int)(p256k1_beta:num))
           (x:(int#int)option) =
           (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
           (p256k1_group:((int#int)option)group)
           (x:(int#int)option)
           (p256k1_lambda:num)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GROUP_ENDOMORPHISM_TRIPLEX_BETA; ETA_AX]),8;
  (group_homomorphism:((int#int)option)group#((int#int)option)group->((int#int)option->(int#int)option)->bool)
  ((p256k1_group:((int#int)option)group),
   (p256k1_group:((int#int)option)group))
  (\(x:(int#int)option).
       (weierstrass_triplex:(int)ring->int->(int#int)option->(int#int)option)
       ((integer_mod_ring:num->(int)ring) (p_256k1:num))
       ((int_of_num:num->int)(p256k1_beta:num))
       (x:(int#int)option)) /\
  (!(x:(int#int)option).
       (x:(int#int)option) IN
       (group_carrier:((int#int)option)group->(int#int)option->bool)
       (p256k1_group:((int#int)option)group) /\
       (x:(int#int)option) IN {(G_256K1:(int#int)option)}
       ==> (weierstrass_triplex:(int)ring->int->(int#int)option->(int#int)option)
           ((integer_mod_ring:num->(int)ring) (p_256k1:num))
           ((int_of_num:num->int)(p256k1_beta:num))
           (x:(int#int)option) =
           (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
           (p256k1_group:((int#int)option)group)
           (x:(int#int)option)
           (p256k1_lambda:num)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM group_endomorphism]),9;
  (group_homomorphism:((int#int)option)group#((int#int)option)group->((int#int)option->(int#int)option)->bool)
  ((p256k1_group:((int#int)option)group),
   (p256k1_group:((int#int)option)group))
  (\(x:(int#int)option).
       (weierstrass_triplex:(int)ring->int->(int#int)option->(int#int)option)
       ((integer_mod_ring:num->(int)ring) (p_256k1:num))
       ((int_of_num:num->int)(p256k1_beta:num))
       (x:(int#int)option)) /\
  (group_homomorphism:((int#int)option)group#((int#int)option)group->((int#int)option->(int#int)option)->bool)
  ((p256k1_group:((int#int)option)group),
   (p256k1_group:((int#int)option)group))
  (\(x:(int#int)option).
       (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
       (p256k1_group:((int#int)option)group)
       (x:(int#int)option)
       (p256k1_lambda:num)) /\
  (!(x:(int#int)option).
       (x:(int#int)option) IN
       (group_carrier:((int#int)option)group->(int#int)option->bool)
       (p256k1_group:((int#int)option)group) /\
       (x:(int#int)option) IN {(G_256K1:(int#int)option)}
       ==> (weierstrass_triplex:(int)ring->int->(int#int)option->(int#int)option)
           ((integer_mod_ring:num->(int)ring) (p_256k1:num))
           ((int_of_num:num->int)(p256k1_beta:num))
           (x:(int#int)option) =
           (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
           (p256k1_group:((int#int)option)group)
           (x:(int#int)option)
           (p256k1_lambda:num)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_P256K1_GROUP]),10;
  ?(H:((int#int)option)group).
      (group_homomorphism:((int#int)option)group#((int#int)option)group->((int#int)option->(int#int)option)->bool)
      ((p256k1_group:((int#int)option)group),
       (H:((int#int)option)group))
      (\(x:(int#int)option).
           (weierstrass_triplex:(int)ring->int->(int#int)option->(int#int)option)
           ((integer_mod_ring:num->(int)ring) (p_256k1:num))
           ((int_of_num:num->int)(p256k1_beta:num))
           (x:(int#int)option)) /\
      (group_homomorphism:((int#int)option)group#((int#int)option)group->((int#int)option->(int#int)option)->bool)
      ((p256k1_group:((int#int)option)group),
       (H:((int#int)option)group))
      (\(x:(int#int)option).
           (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
           (p256k1_group:((int#int)option)group)
           (x:(int#int)option)
           (p256k1_lambda:num)) /\
      (!(x:(int#int)option).
           (x:(int#int)option) IN
           (group_carrier:((int#int)option)group->(int#int)option->bool)
           (p256k1_group:((int#int)option)group) /\
           (x:(int#int)option) IN {(G_256K1:(int#int)option)}
           ==> (weierstrass_triplex:(int)ring->int->(int#int)option->(int#int)option)
               ((integer_mod_ring:num->(int)ring) (p_256k1:num))
               ((int_of_num:num->int)(p256k1_beta:num))
               (x:(int#int)option) =
               (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
               (p256k1_group:((int#int)option)group)
               (x:(int#int)option)
               (p256k1_lambda:num)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "p256k1_group")),11;
  !(x:(int#int)option).
      (x:(int#int)option) IN
      (group_carrier:((int#int)option)group->(int#int)option->bool)
      ((subgroup_generated:((int#int)option)group->((int#int)option->bool)->((int#int)option)group)
       (p256k1_group:((int#int)option)group)
      {(G_256K1:(int#int)option)})
      ==> (weierstrass_triplex:(int)ring->int->(int#int)option->(int#int)option)
          ((integer_mod_ring:num->(int)ring) (p_256k1:num))
          ((int_of_num:num->int)(p256k1_beta:num))
          (x:(int#int)option) =
          (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
          (p256k1_group:((int#int)option)group)
          (x:(int#int)option)
          (p256k1_lambda:num) [13]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GROUP_HOMOMORPHISMS_EQ_ON_GENERATORS),12;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) ((o) BINDER_CONV LAND_CONV) ONCE_DEPTH_CONV)
  [GSYM GENERATED_P256K1_GROUP]),13;
|miz}));;

(* ========================================================================= *)
(* The NIST-recommended elliptic curve P-256, aka secp256r1.                 *)
(* ========================================================================= *)

needs "EC/weierstrass.ml";;
needs "EC/excluderoots.ml";;
needs "EC/computegroup.ml";;

add_curve weierstrass_curve;;
add_curveneg weierstrass_neg;;
add_curveadd weierstrass_add;;

(* ------------------------------------------------------------------------- *)
(* The NIST curve parameters, copied from the NIST FIPS 186-4 document.      *)
(* See https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-4.pdf            *)
(* ------------------------------------------------------------------------- *)

let p_256 = new_definition `p_256 = 115792089210356248762697446949407573530086143415290314195533631308867097853951`;;
let n_256 = new_definition `n_256 = 115792089210356248762697446949407573529996955224135760342422259061068512044369`;;
let SEED_256 = new_definition `SEED_256 = 0xc49d360886e704936a6678e1139d26b7819f7e90`;;
let c_256 = new_definition `c_256 = 0x7efba1662985be9403cb055c75d4f7e0ce8d84a9c5114abcaf3177680104fa0d`;;
let b_256 = new_definition `b_256 = 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b`;;
let G_256 = new_definition `G_256 = SOME(&0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296:int,&0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5:int)`;;

let nistp256 = define
 `nistp256 =
    (integer_mod_ring p_256,
     ring_neg (integer_mod_ring p_256) (&3),
     &b_256:int)`;;

(* ------------------------------------------------------------------------- *)
(* Primality of the field characteristic and group order.                    *)
(* ------------------------------------------------------------------------- *)

let P_256 = Miz3_inline.prove
 (`p_256 = 2 EXP 256 - 2 EXP 224 + 2 EXP 192 + 2 EXP 96 - 1`,
  ("@binding:EC/nistp256.ml:35:4:P_256:0", {miz|p_256 = 2 EXP 256 - 2 EXP 224 + 2 EXP 192 + 2 EXP 96 - 1 by (REWRITE_TAC [p_256] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let PRIME_P256 = time Miz3_inline.prove
 (`prime p_256`,
  ("@binding:EC/nistp256.ml:39:4:PRIME_P256:0", {miz|prime p_256
proof
  prime
  115792089210356248762697446949407573530086143415290314195533631308867097853951 [sufficient] by (o) CONV_TAC PRIME_RULE
    ["2";
    "3";
    "5";
    "7";
    "11";
    "13";
    "17";
    "23";
    "43";
    "53";
    "107";
    "157";
    "173";
    "181";
    "197";
    "241";
    "257";
    "313";
    "641";
    "661";
    "727";
    "757";
    "919";
    "1087";
    "1531";
    "2411";
    "3677";
    "3769";
    "4349";
    "17449";
    "18169";
    "65537";
    "78283";
    "490463";
    "704251";
    "6700417";
    "204061199";
    "34282281433";
    "66417393611";
    "11290956913871";
    "46076956964474543";
    "774023187263532362759620327192479577272145303";
    "835945042244614951780389953367877943453916927241"];
qed by REWRITE_TAC [p_256], sufficient;
|miz}));;

let PRIME_N256 = time Miz3_inline.prove
 (`prime n_256`,
  ("@binding:EC/nistp256.ml:51:4:PRIME_N256:0", {miz|prime n_256
proof
  prime
  115792089210356248762697446949407573529996955224135760342422259061068512044369 [sufficient] by (o) CONV_TAC PRIME_RULE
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
    "37";
    "41";
    "43";
    "71";
    "97";
    "127";
    "131";
    "151";
    "229";
    "263";
    "311";
    "337";
    "373";
    "727";
    "1201";
    "1297";
    "1511";
    "3023";
    "3407";
    "9547";
    "16879";
    "17449";
    "38189";
    "104471";
    "126241";
    "155317";
    "3969899";
    "9350987";
    "187019741";
    "191039911";
    "311245691";
    "622491383";
    "1002328039319";
    "208150935158385979";
    "2624747550333869278416773953"];
qed by REWRITE_TAC [n_256], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic sanity check on the (otherwise unused) c parameter.                 *)
(* ------------------------------------------------------------------------- *)

let SANITY_CHECK_256 = Miz3_inline.prove
 (`(&b_256 pow 2 * &c_256:int == -- &27) (mod &p_256)`,
  ("@binding:EC/nistp256.ml:66:4:SANITY_CHECK_256:0", {miz|(&b_256 pow 2 * &c_256 == -- (&27 :int)) (mod &p_256)
proof
  ((&41058363725152142129326129780047268409114441015993725554835256314039467401291 :int) pow
   2 *
   &57436011470200155964173534038266061871440426244159038175955947309464595790349 ==
   -- &27)
  (mod &115792089210356248762697446949407573530086143415290314195533631308867097853951) [sufficient] by (REWRITE_TAC [GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV);
qed by REWRITE_TAC [G_256; p_256; b_256; c_256], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group and proof of its key properties.            *)
(* ------------------------------------------------------------------------- *)

let p256_group = define
 `p256_group =
   weierstrass_group
    (integer_mod_ring p_256,
     ring_neg (integer_mod_ring p_256) (&3),
     &b_256)`;;

let P256_GROUP = Miz3_inline.prove
 (`group_carrier p256_group =
     weierstrass_curve
      (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256) /\
   group_id p256_group =
     NONE /\
   group_inv p256_group =
     weierstrass_neg
      (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256) /\
   group_mul p256_group =
     weierstrass_add
      (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256)`,
  ("@binding:EC/nistp256.ml:82:4:P256_GROUP:0", {miz|group_carrier p256_group =
weierstrass_curve
(integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256) /\
group_id p256_group = NONE /\
group_inv p256_group =
weierstrass_neg
(integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256) /\
group_mul p256_group =
weierstrass_add
(integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256)
proof
  ~(115792089210356248762697446949407573530086143415290314195533631308867097853951 =
    2) /\
  ~(115792089210356248762697446949407573530086143415290314195533631308867097853951 =
    3) /\
  ring_neg
  (integer_mod_ring
  115792089210356248762697446949407573530086143415290314195533631308867097853951)
  (&3) IN
  ring_carrier
  (integer_mod_ring
  115792089210356248762697446949407573530086143415290314195533631308867097853951) /\
  &41058363725152142129326129780047268409114441015993725554835256314039467401291 IN
  ring_carrier
  (integer_mod_ring
  115792089210356248762697446949407573530086143415290314195533631308867097853951) /\
  ~(ring_add
    (integer_mod_ring
    115792089210356248762697446949407573530086143415290314195533631308867097853951)
    (ring_mul
     (integer_mod_ring
     115792089210356248762697446949407573530086143415290314195533631308867097853951)
     (ring_of_num
      (integer_mod_ring
      115792089210356248762697446949407573530086143415290314195533631308867097853951)
     4)
    (ring_pow
     (integer_mod_ring
     115792089210356248762697446949407573530086143415290314195533631308867097853951)
     (ring_neg
      (integer_mod_ring
      115792089210356248762697446949407573530086143415290314195533631308867097853951)
     (&3))
    3))
    (ring_mul
     (integer_mod_ring
     115792089210356248762697446949407573530086143415290314195533631308867097853951)
     (ring_of_num
      (integer_mod_ring
      115792089210356248762697446949407573530086143415290314195533631308867097853951)
     27)
    (ring_pow
     (integer_mod_ring
     115792089210356248762697446949407573530086143415290314195533631308867097853951)
     (&41058363725152142129326129780047268409114441015993725554835256314039467401291)
    2)) =
    ring_0
    (integer_mod_ring
    115792089210356248762697446949407573530086143415290314195533631308867097853951)) [sufficient4] by (SIMP_TAC [INTEGER_MOD_RING_CLAUSES; ARITH; IN_ELIM_THM] THEN CONV_TAC INT_REDUCE_CONV);
  ~(p_256 = 2) /\
  ~(p_256 = 3) /\
  ring_neg (integer_mod_ring p_256) (&3) IN
  ring_carrier (integer_mod_ring p_256) /\
  &b_256 IN ring_carrier (integer_mod_ring p_256) /\
  weierstrass_nonsingular
  (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256) [sufficient3] by REWRITE_TAC [p_256; b_256; weierstrass_nonsingular], sufficient4;
  field (integer_mod_ring p_256) /\
  ~(ring_char (integer_mod_ring p_256) = 2) /\
  ~(ring_char (integer_mod_ring p_256) = 3) /\
  ring_neg (integer_mod_ring p_256) (&3) IN
  ring_carrier (integer_mod_ring p_256) /\
  &b_256 IN ring_carrier (integer_mod_ring p_256) /\
  weierstrass_nonsingular
  (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256) [sufficient2] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_P256], sufficient3;
  group_carrier
  (weierstrass_group
  (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256)) =
  weierstrass_curve
  (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256) /\
  group_id
  (weierstrass_group
  (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256)) =
  NONE /\
  group_inv
  (weierstrass_group
  (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256)) =
  weierstrass_neg
  (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256) /\
  group_mul
  (weierstrass_group
  (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256)) =
  weierstrass_add
  (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256) [sufficient] by MATCH_MP_TAC WEIERSTRASS_GROUP, sufficient2;
qed by REWRITE_TAC [p256_group], sufficient;
|miz}));;

add_ecgroup [p_256; b_256] P256_GROUP;;

let NO_ROOTS_P256 = Miz3_inline.prove
 (`!x:int. ~((x pow 3 - &3 * x + &b_256 == &0) (mod &p_256))`,
  ("@binding:EC/nistp256.ml:103:4:NO_ROOTS_P256:0", {miz|!(x:int).
    ~((int_add:int->int->int)
      ((int_sub:int->int->int) ((int_pow:int->num->int) (x:int) 3)
      ((int_mul:int->int->int) ((int_of_num:num->int)3) (x:int)))
      ((int_of_num:num->int)(b_256:num)) ==
      (int_of_num:num->int)0)
     ((int_mod:int->int->int->bool) ((int_of_num:num->int)(p_256:num))) [1] by EXCLUDE_MODULAR_CUBIC_ROOTS_TAC PRIME_P256 [p_256; b_256];
|miz}));;

let GENERATOR_IN_GROUP_CARRIER_256 = Miz3_inline.prove
 (`G_256 IN group_carrier p256_group`,
  ("@binding:EC/nistp256.ml:107:4:GENERATOR_IN_GROUP_CARRIER_256:0", {miz|G_256 IN group_carrier p256_group by (REWRITE_TAC [G_256] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_G256 = Miz3_inline.prove
 (`group_element_order p256_group G_256 = n_256`,
  ("@binding:EC/nistp256.ml:111:4:GROUP_ELEMENT_ORDER_G256:0", {miz|(group_element_order:((int#int)option)group->(int#int)option->num)
(p256_group:((int#int)option)group)
(G_256:(int#int)option) =
(n_256:num) [1]
proof
  (NONE:(int#int)option) = (NONE:(int#int)option) [2] by REFL_TAC;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p256_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)48439561293906451759052585252797914202762949526041747995844080717082404635286,
   (int_of_num:num->int)36134250956749795798585127919587881956611106672985015071877198253568414405109))
  115792089210356248762697446949407573529996955224135760342422259061068512044369 =
  (NONE:(int#int)option) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV ECGROUP_POW_CONV)),2;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p256_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)48439561293906451759052585252797914202762949526041747995844080717082404635286,
   (int_of_num:num->int)36134250956749795798585127919587881956611106672985015071877198253568414405109))
  (n_256:num) =
  (NONE:(int#int)option) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [n_256]),3;
  ~((G_256:(int#int)option) =
    (group_id:((int#int)option)group->(int#int)option)
    (p256_group:((int#int)option)group)) /\
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p256_group:((int#int)option)group)
  (G_256:(int#int)option)
  (n_256:num) =
  (group_id:((int#int)option)group->(int#int)option)
  (p256_group:((int#int)option)group) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [G_256; el 1 (CONJUNCTS P256_GROUP); option_DISTINCT]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [GROUP_ELEMENT_ORDER_UNIQUE_PRIME;
  GENERATOR_IN_GROUP_CARRIER_256;
  PRIME_N256]),5;
|miz}));;

let FINITE_GROUP_CARRIER_P256 = Miz3_inline.prove
 (`FINITE(group_carrier p256_group)`,
  ("@binding:EC/nistp256.ml:119:4:FINITE_GROUP_CARRIER_P256:0", {miz|FINITE (group_carrier p256_group)
proof
  ~(p_256 = 0) [sufficient3] by (REWRITE_TAC [p_256] THEN CONV_TAC NUM_REDUCE_CONV);
  field (integer_mod_ring p_256) /\
  FINITE (ring_carrier (integer_mod_ring p_256)) [sufficient2] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING; PRIME_P256], sufficient3;
  FINITE
  (weierstrass_curve
  (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256)) [sufficient] by MATCH_MP_TAC FINITE_WEIERSTRASS_CURVE, sufficient2;
qed by REWRITE_TAC [P256_GROUP], sufficient;
|miz}));;

let SIZE_P256_GROUP = Miz3_inline.prove
 (`group_carrier p256_group HAS_SIZE n_256`,
  ("@binding:EC/nistp256.ml:125:4:SIZE_P256_GROUP:0", {miz|group_carrier p256_group HAS_SIZE n_256
proof
  exists a.
      FINITE (group_carrier p256_group) /\
      CARD (group_carrier p256_group) < 3 * n_256 /\
      (forall x.
           x IN group_carrier p256_group /\ group_inv p256_group x = x
           ==> x = group_id p256_group) /\
      a IN group_carrier p256_group /\
      group_element_order p256_group a = n_256 [sufficient]
  proof
    take G_256;
    CARD
    (weierstrass_curve
    (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256)) <
    3 * n_256 /\
    (forall x.
         x IN
         weierstrass_curve
         (integer_mod_ring p_256,
          ring_neg (integer_mod_ring p_256) (&3),
          &b_256) /\
         weierstrass_neg
         (integer_mod_ring p_256,
          ring_neg (integer_mod_ring p_256) (&3),
          &b_256)
         x =
         x
         ==> x = NONE) [sufficient3]
    proof
      thus CARD
      (weierstrass_curve
      (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256)) <
      3 * n_256
      proof
        ~(p_256 = 0) [first2] by (REWRITE_TAC [p_256] THEN CONV_TAC NUM_REDUCE_CONV);
        CARD
        (weierstrass_curve
        (integer_mod_ring p_256,ring_neg (integer_mod_ring p_256) (&3),&b_256)) <=
        2 * CARD (ring_carrier (integer_mod_ring p_256)) + 1
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_256,
             ring_neg (integer_mod_ring p_256) (&3),
             &b_256)) <
            3 * n_256 [second2]
        proof
          231584178420712497525394893898815147060172286830580628391067262617734195707903 <
          3 * n_256 [sufficient25] by (REWRITE_TAC [n_256] THEN CONV_TAC NUM_REDUCE_CONV);
          2 * CARD (ring_carrier (integer_mod_ring p_256)) + 1 < 3 * n_256 [sufficient24] by SIMP_TAC [CARD_INTEGER_MOD_RING; p_256; ARITH], sufficient25;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] LET_TRANS), sufficient24;
        (~(p_256 = 0)
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_256,
              ring_neg (integer_mod_ring p_256) (&3),
              &b_256)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_256)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_256,
             ring_neg (integer_mod_ring p_256) (&3),
             &b_256)) <
            3 * n_256 [sufficient23] by ANTS_TAC, first2, second2;
        (prime p_256 /\ ~(p_256 = 0)
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_256,
              ring_neg (integer_mod_ring p_256) (&3),
              &b_256)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_256)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_256,
             ring_neg (integer_mod_ring p_256) (&3),
             &b_256)) <
            3 * n_256 [sufficient22] by REWRITE_TAC [PRIME_P256], sufficient23;
        (field (integer_mod_ring p_256) /\
         FINITE (ring_carrier (integer_mod_ring p_256))
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_256,
              ring_neg (integer_mod_ring p_256) (&3),
              &b_256)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_256)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_256,
             ring_neg (integer_mod_ring p_256) (&3),
             &b_256)) <
            3 * n_256 [sufficient21] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING], sufficient22;
      qed by W
        ((o)
           ((o)
              ((o) MP_TAC
                 (PART_MATCH ((o) lhand rand) CARD_BOUND_WEIERSTRASS_CURVE)) lhand)
           snd), sufficient21;
      thus forall x.
          x IN
          weierstrass_curve
          (integer_mod_ring p_256,
           ring_neg (integer_mod_ring p_256) (&3),
           &b_256) /\
          weierstrass_neg
          (integer_mod_ring p_256,
           ring_neg (integer_mod_ring p_256) (&3),
           &b_256)
          x =
          x
          ==> x = NONE
      proof
        now [sufficient6]
          let x y be int;
          thus ~((x IN ring_carrier (integer_mod_ring p_256) /\
             y IN ring_carrier (integer_mod_ring p_256) /\
             ring_pow (integer_mod_ring p_256) y 2 =
             ring_add (integer_mod_ring p_256)
             (ring_pow (integer_mod_ring p_256) x 3)
             (ring_add (integer_mod_ring p_256)
              (ring_mul (integer_mod_ring p_256)
               (ring_neg (integer_mod_ring p_256) (&3))
              x)
             (&b_256))) /\
            SOME (x,ring_neg (integer_mod_ring p_256) y) = SOME (x,y))
          proof
            ~(((&0 <= x /\
                x <
                &115792089210356248762697446949407573530086143415290314195533631308867097853951) /\
               (&0 <= y /\
                y <
                &115792089210356248762697446949407573530086143415290314195533631308867097853951) /\
               y pow 2 rem
               &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
               (x pow 3 + -- &3 * x + &b_256) rem
               &115792089210356248762697446949407573530086143415290314195533631308867097853951) /\
              --y rem
              &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
              y) [sufficient11]
            proof
              cases;
              suppose y = &0 [case_hyp];
                now [sufficient14]
                  assume &0 <= x [hyp];
                  assume x <
                  &115792089210356248762697446949407573530086143415290314195533631308867097853951 [hyp2];
                  thus (x pow 3 + -- &3 * x + &b_256) rem
                  &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
                  &0
                  ==> false
                  proof
                    ~(x pow 3 - &3 * x + &b_256 == &0) (mod &p_256)
                    ==> (x pow 3 + -- &3 * x + &b_256) rem
                        &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
                        &0
                    ==> false [sufficient15] by REWRITE_TAC [INT_ARITH `y - &3 * x + b:int = y + (-- &3) * x + b`; GSYM INT_REM_EQ; p_256; INT_REM_ZERO];
                  qed by MP_TAC (SPEC `x:int` NO_ROOTS_P256), case_hyp, hyp, hyp2, sufficient15;
                end;
                ~((&0 <= x /\
                   x <
                   &115792089210356248762697446949407573530086143415290314195533631308867097853951) /\
                  &0 =
                  (x pow 3 + -- &3 * x + &b_256) rem
                  &115792089210356248762697446949407573530086143415290314195533631308867097853951) [sufficient13] by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ((o) MP_TAC SYM)), case_hyp, sufficient14;
                ~((((&0 :int) <= x /\
                    x <
                    &115792089210356248762697446949407573530086143415290314195533631308867097853951) /\
                   ((&0 :int) <= (&0 :int) /\
                    (&0 :int) <
                    &115792089210356248762697446949407573530086143415290314195533631308867097853951) /\
                   (&0 :int) pow 2 rem
                   &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
                   (x pow 3 + -- &3 * x + &b_256) rem
                   &115792089210356248762697446949407573530086143415290314195533631308867097853951) /\
                  -- (&0 :int) rem
                  &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
                  (&0 :int)) [sufficient12] by CONV_TAC INT_REDUCE_CONV, case_hyp, sufficient13;
              qed by ASM_REWRITE_TAC [], case_hyp, sufficient12;
              suppose ~(y = &0) [case_hyp2];
                now [sufficient16]
                  assume &0 <= x [hyp3];
                  assume x <
                  &115792089210356248762697446949407573530086143415290314195533631308867097853951 [hyp4];
                  assume &0 <= y [hyp5];
                  assume y <
                  &115792089210356248762697446949407573530086143415290314195533631308867097853951 [hyp6];
                  assume y pow 2 rem
                  &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
                  (x pow 3 + -- &3 * x + &b_256) rem
                  &115792089210356248762697446949407573530086143415290314195533631308867097853951 [hyp7];
                  assume --y rem
                  &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
                  y [hyp8];
                  thus false
                  proof
                    y rem
                    &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
                    y
                    ==> --y rem
                        &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
                        y rem
                        &115792089210356248762697446949407573530086143415290314195533631308867097853951 [fact] by MATCH_MP
                      (INT_ARITH
                         `--y rem p = y ==> y rem p = y ==> (--y rem p = y rem p)`), hyp8;
                    y rem
                    &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
                    y [first] by ASM_SIMP_TAC [INT_REM_LT], case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                    --y rem
                    &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
                    y rem
                    &115792089210356248762697446949407573530086143415290314195533631308867097853951
                    ==> false [second]
                    proof
                      ~(&115792089210356248762697446949407573530086143415290314195533631308867097853951 divides
                        y) [sufficient20] by (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE)) THEN ASM_INT_ARITH_TAC), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                      (coprime
                       (&2,
                        &115792089210356248762697446949407573530086143415290314195533631308867097853951)
                       ==> &115792089210356248762697446949407573530086143415290314195533631308867097853951 divides
                           y)
                      ==> false [sufficient19] by REWRITE_TAC [GSYM num_coprime; ARITH; COPRIME_2], sufficient20;
                      ~(&115792089210356248762697446949407573530086143415290314195533631308867097853951 divides
                        &2 * y) [sufficient18] by DISCH_THEN
                        ((o) MP_TAC
                           (MATCH_MP
                              (INTEGER_RULE
                                 `p divides (a * b:int) ==> coprime(a,p) ==> p divides b`))), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient19;
                    qed by REWRITE_TAC
                      [INT_REM_EQ;
                      INTEGER_RULE `(--y:int == y) (mod p) <=> p divides (&2 * y)`], sufficient18;
                    (y rem
                     &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
                     y
                     ==> --y rem
                         &115792089210356248762697446949407573530086143415290314195533631308867097853951 =
                         y rem
                         &115792089210356248762697446949407573530086143415290314195533631308867097853951)
                    ==> false [sufficient17] by ANTS_TAC, case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first, second;
                  qed by MATCH_MP_TAC, sufficient17, fact;
                end;
              qed by STRIP_TAC, case_hyp2, sufficient16;
            end;
            ~((((&115792089210356248762697446949407573530086143415290314195533631308867097853951 :int) =
                &0 \/
                &0 <= x /\
                x <
                (&115792089210356248762697446949407573530086143415290314195533631308867097853951 :int)) /\
               ((&115792089210356248762697446949407573530086143415290314195533631308867097853951 :int) =
                &0 \/
                &0 <= y /\
                y <
                (&115792089210356248762697446949407573530086143415290314195533631308867097853951 :int)) /\
               y pow 2 rem
               (&115792089210356248762697446949407573530086143415290314195533631308867097853951 :int) =
               (x pow 3 + -- &3 * x + &b_256) rem
               (&115792089210356248762697446949407573530086143415290314195533631308867097853951 :int)) /\
              --y rem
              (&115792089210356248762697446949407573530086143415290314195533631308867097853951 :int) =
              y) [sufficient10] by CONV_TAC INT_REDUCE_CONV, sufficient11;
            ~(((&p_256 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_256) /\
               (&p_256 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_256) /\
               y pow 2 rem &p_256 = (x pow 3 + -- &3 * x + &b_256) rem &p_256) /\
              x,--y rem &p_256 = x,y) [sufficient9] by REWRITE_TAC [p_256; PAIR_EQ], sufficient10;
            ~(((&p_256 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_256) /\
               (&p_256 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_256) /\
               y pow 2 rem &p_256 =
               (x pow 3 rem &p_256 +
                ((-- &3 rem &p_256 * x) rem &p_256 + &b_256) rem &p_256) rem
               &p_256) /\
              x,--y rem &p_256 = x,y) [sufficient8] by CONV_TAC INT_REM_DOWN_CONV, sufficient9;
            ~((x IN ring_carrier (integer_mod_ring p_256) /\
               y IN ring_carrier (integer_mod_ring p_256) /\
               ring_pow (integer_mod_ring p_256) y 2 =
               ring_add (integer_mod_ring p_256)
               (ring_pow (integer_mod_ring p_256) x 3)
               (ring_add (integer_mod_ring p_256)
                (ring_mul (integer_mod_ring p_256)
                 (ring_neg (integer_mod_ring p_256) (&3))
                x)
               (&b_256))) /\
              x,ring_neg (integer_mod_ring p_256) y = x,y) [sufficient7] by REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES], sufficient8;
          qed by REWRITE_TAC [option_INJ], sufficient7;
        end;
        forall p1 p2.
            ~((p1 IN ring_carrier (integer_mod_ring p_256) /\
               p2 IN ring_carrier (integer_mod_ring p_256) /\
               ring_pow (integer_mod_ring p_256) p2 2 =
               ring_add (integer_mod_ring p_256)
               (ring_pow (integer_mod_ring p_256) p1 3)
               (ring_add (integer_mod_ring p_256)
                (ring_mul (integer_mod_ring p_256)
                 (ring_neg (integer_mod_ring p_256) (&3))
                p1)
               (&b_256))) /\
              SOME (p1,ring_neg (integer_mod_ring p_256) p2) = SOME (p1,p2)) [sufficient5] by MAP_EVERY X_GEN_TAC [`x:int`; `y:int`], sufficient6;
        forall p1 p2.
            weierstrass_curve
            (integer_mod_ring p_256,
             ring_neg (integer_mod_ring p_256) (&3),
             &b_256)
            (SOME (p1,p2)) /\
            weierstrass_neg
            (integer_mod_ring p_256,
             ring_neg (integer_mod_ring p_256) (&3),
             &b_256)
            (SOME (p1,p2)) =
            SOME (p1,p2)
            ==> SOME (p1,p2) = NONE [sufficient4] by REWRITE_TAC [weierstrass_curve; weierstrass_neg; option_DISTINCT], sufficient5;
      qed by REWRITE_TAC [FORALL_OPTION_THM; IN; FORALL_PAIR_THM], sufficient4;
    end;
    CARD (group_carrier p256_group) < 3 * n_256 /\
    (forall x.
         x IN group_carrier p256_group /\ group_inv p256_group x = x
         ==> x = group_id p256_group) [sufficient2] by REWRITE_TAC [P256_GROUP], sufficient3;
  qed by REWRITE_TAC
    [GENERATOR_IN_GROUP_CARRIER_256;
    GROUP_ELEMENT_ORDER_G256;
    FINITE_GROUP_CARRIER_P256], sufficient2;
qed by MATCH_MP_TAC GROUP_ADHOC_ORDER_UNIQUE_LEMMA, sufficient;
|miz}));;

let P256_GROUP_ORDER = Miz3_inline.prove
 (`CARD(group_carrier p256_group) = n_256`,
  ("@binding:EC/nistp256.ml:162:4:P256_GROUP_ORDER:0", {miz|CARD (group_carrier p256_group) = n_256 by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] SIZE_P256_GROUP];
|miz}));;

let P256_GROUP_ELEMENT_ORDER = Miz3_inline.prove
 (`!P. P IN group_carrier p256_group
       ==> group_element_order p256_group P =
           if P = group_id p256_group then 1 else n_256`,
  ("@binding:EC/nistp256.ml:166:4:P256_GROUP_ELEMENT_ORDER:0", {miz|forall P.
    P IN group_carrier p256_group
    ==> group_element_order p256_group P =
        (if P = group_id p256_group then 1 else n_256) by MESON_TAC [SIZE_P256_GROUP; HAS_SIZE; GROUP_ELEMENT_ORDER_PRIME; PRIME_N256];
|miz}));;

let GENERATED_P256_GROUP = Miz3_inline.prove
 (`subgroup_generated p256_group {G_256} = p256_group`,
  ("@binding:EC/nistp256.ml:172:4:GENERATED_P256_GROUP:0", {miz|subgroup_generated p256_group {G_256} = p256_group
proof
  group_element_order p256_group G_256 = CARD (group_carrier p256_group) [sufficient] by REWRITE_TAC
    [GROUP_ELEMENT_ORDER_G256; REWRITE_RULE [HAS_SIZE] SIZE_P256_GROUP];
qed by SIMP_TAC
  [SUBGROUP_GENERATED_ELEMENT_ORDER;
  GENERATOR_IN_GROUP_CARRIER_256;
  FINITE_GROUP_CARRIER_P256], sufficient;
|miz}));;

let CYCLIC_P256_GROUP = Miz3_inline.prove
 (`cyclic_group p256_group`,
  ("@binding:EC/nistp256.ml:180:4:CYCLIC_P256_GROUP:0", {miz|cyclic_group p256_group by MESON_TAC [CYCLIC_GROUP_ALT; GENERATED_P256_GROUP];
|miz}));;

let ABELIAN_P256_GROUP = Miz3_inline.prove
 (`abelian_group p256_group`,
  ("@binding:EC/nistp256.ml:184:4:ABELIAN_P256_GROUP:0", {miz|abelian_group p256_group by MESON_TAC [CYCLIC_P256_GROUP; CYCLIC_IMP_ABELIAN_GROUP];
|miz}));;

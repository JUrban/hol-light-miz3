(* ========================================================================= *)
(* wei25519, a Weierstrass-coordinate version of curve25519, described in    *)
(* https://datatracker.ietf.org/doc/draft-ietf-lwig-curve-representations/   *)
(* ========================================================================= *)

needs "EC/weierstrass.ml";;
needs "EC/excluderoots.ml";;
needs "EC/computegroup.ml";;

add_curve weierstrass_curve;;
add_curveneg weierstrass_neg;;
add_curveadd weierstrass_add;;

(* ------------------------------------------------------------------------- *)
(* Parameters for the wei25519 curve, taken from the document                *)
(* https://datatracker.ietf.org/doc/draft-ietf-lwig-curve-representations/   *)
(* Here  n_25519 is the large prime factor of the group order, the full      *)
(* group order being 8 * n_25519. Likewise G_25519 is the generator of the   *)
(* prime order subgroup and GG_25519 is a generator for the full group.      *)
(* ------------------------------------------------------------------------- *)

let p_25519 = define`p_25519 = 57896044618658097711785492504343953926634992332820282019728792003956564819949`;;
let n_25519 = define`n_25519 = 7237005577332262213973186563042994240857116359379907606001950938285454250989`;;
let a_25519 = define`a_25519 = 19298681539552699237261830834781317975544997444273427339909597334573241639236`;;
let b_25519 = define`b_25519 = 55751746669818908907645289078257140818241103727901012315294400837956729358436`;;
let G_25519 = define `G_25519 = SOME(&0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad245a:int,&0x20ae19a1b8a086b4e01edd2c7748d14c923d4d7e6d7c61b229e9c5a27eced3d9:int)`;;
let GG_25519 = define `GG_25519 = SOME(&26209954324546670665403455918906049867068731898706945806410342575476729061509:int,&35197529511187359173101698576797651179158701633820552795916138355302448607023:int)`;;

(* ------------------------------------------------------------------------- *)
(* Primality of the field characteristic and (sub)group order.               *)
(* ------------------------------------------------------------------------- *)

let P_25519 = Miz3_inline.prove
 (`p_25519 = 2 EXP 255 - 19`,
  ("@binding:EC/wei25519.ml:33:4:P_25519:0", {miz|p_25519 = 2 EXP 255 - 19 by (REWRITE_TAC [p_25519] THEN ARITH_TAC);
|miz}));;

let N_25519 = Miz3_inline.prove
 (`n_25519 = 2 EXP 252 + 27742317777372353535851937790883648493`,
  ("@binding:EC/wei25519.ml:37:4:N_25519:0", {miz|n_25519 = 2 EXP 252 + 27742317777372353535851937790883648493 by (REWRITE_TAC [n_25519] THEN ARITH_TAC);
|miz}));;

let PRIME_P25519 = Miz3_inline.prove
 (`prime p_25519`,
  ("@binding:EC/wei25519.ml:41:4:PRIME_P25519:0", {miz|prime p_25519
proof
  prime
  57896044618658097711785492504343953926634992332820282019728792003956564819949 [sufficient] by (o) CONV_TAC PRIME_RULE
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
    "31";
    "37";
    "41";
    "43";
    "47";
    "53";
    "59";
    "83";
    "97";
    "103";
    "107";
    "127";
    "131";
    "173";
    "223";
    "239";
    "353";
    "419";
    "479";
    "487";
    "991";
    "1723";
    "2437";
    "3727";
    "4153";
    "9463";
    "32573";
    "37853";
    "57467";
    "65147";
    "75707";
    "132049";
    "430751";
    "569003";
    "1923133";
    "8574133";
    "2773320623";
    "72106336199";
    "1919519569386763";
    "31757755568855353";
    "75445702479781427272750846543864801";
    "74058212732561358302231226437062788676166966415465897661863160754340907"];
qed by REWRITE_TAC [p_25519], sufficient;
|miz}));;

let PRIME_N25519 = Miz3_inline.prove
 (`prime n_25519`,
  ("@binding:EC/wei25519.ml:53:4:PRIME_N25519:0", {miz|prime n_25519
proof
  prime
  7237005577332262213973186563042994240857116359379907606001950938285454250989 [sufficient] by (o) CONV_TAC PRIME_RULE
    ["2";
    "3";
    "5";
    "7";
    "11";
    "13";
    "17";
    "19";
    "23";
    "41";
    "43";
    "47";
    "67";
    "73";
    "79";
    "113";
    "269";
    "307";
    "1361";
    "1723";
    "2551";
    "2851";
    "2939";
    "3797";
    "5879";
    "17231";
    "22111";
    "30703";
    "34123";
    "41081";
    "82163";
    "132667";
    "137849";
    "409477";
    "531581";
    "1224481";
    "14741173";
    "58964693";
    "292386187";
    "213441916511";
    "1257559732178653";
    "4434155615661930479";
    "3044861653679985063343";
    "172054593956031949258510691";
    "198211423230930754013084525763697";
    "19757330305831588566944191468367130476339";
    "276602624281642239937218680557139826668747";
    "7237005577332262213973186563042994240857116359379907606001950938285454250989"];
qed by REWRITE_TAC [n_25519], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group and proof of its key properties.            *)
(* ------------------------------------------------------------------------- *)

let wei25519_group = define
 `wei25519_group =
    weierstrass_group(integer_mod_ring p_25519,&a_25519,&b_25519)`;;

let WEI25519_GROUP = Miz3_inline.prove
 (`group_carrier wei25519_group =
     weierstrass_curve(integer_mod_ring p_25519,&a_25519,&b_25519) /\
   group_id wei25519_group =
     NONE /\
   group_inv wei25519_group =
     weierstrass_neg(integer_mod_ring p_25519,&a_25519,&b_25519) /\
   group_mul wei25519_group =
     weierstrass_add(integer_mod_ring p_25519,&a_25519,&b_25519)`,
  ("@binding:EC/wei25519.ml:75:4:WEI25519_GROUP:0", {miz|group_carrier wei25519_group =
weierstrass_curve (integer_mod_ring p_25519,&a_25519,&b_25519) /\
group_id wei25519_group = NONE /\
group_inv wei25519_group =
weierstrass_neg (integer_mod_ring p_25519,&a_25519,&b_25519) /\
group_mul wei25519_group =
weierstrass_add (integer_mod_ring p_25519,&a_25519,&b_25519)
proof
  ~(57896044618658097711785492504343953926634992332820282019728792003956564819949 =
    2) /\
  ~(57896044618658097711785492504343953926634992332820282019728792003956564819949 =
    3) /\
  &19298681539552699237261830834781317975544997444273427339909597334573241639236 IN
  ring_carrier
  (integer_mod_ring
  57896044618658097711785492504343953926634992332820282019728792003956564819949) /\
  &55751746669818908907645289078257140818241103727901012315294400837956729358436 IN
  ring_carrier
  (integer_mod_ring
  57896044618658097711785492504343953926634992332820282019728792003956564819949) /\
  ~(ring_add
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
    (ring_mul
     (integer_mod_ring
     57896044618658097711785492504343953926634992332820282019728792003956564819949)
     (ring_of_num
      (integer_mod_ring
      57896044618658097711785492504343953926634992332820282019728792003956564819949)
     4)
    (ring_pow
     (integer_mod_ring
     57896044618658097711785492504343953926634992332820282019728792003956564819949)
     (&19298681539552699237261830834781317975544997444273427339909597334573241639236)
    3))
    (ring_mul
     (integer_mod_ring
     57896044618658097711785492504343953926634992332820282019728792003956564819949)
     (ring_of_num
      (integer_mod_ring
      57896044618658097711785492504343953926634992332820282019728792003956564819949)
     27)
    (ring_pow
     (integer_mod_ring
     57896044618658097711785492504343953926634992332820282019728792003956564819949)
     (&55751746669818908907645289078257140818241103727901012315294400837956729358436)
    2)) =
    ring_0
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)) [sufficient4] by (SIMP_TAC [INTEGER_MOD_RING_CLAUSES; ARITH; IN_ELIM_THM] THEN CONV_TAC INT_REDUCE_CONV);
  ~(p_25519 = 2) /\
  ~(p_25519 = 3) /\
  &a_25519 IN ring_carrier (integer_mod_ring p_25519) /\
  &b_25519 IN ring_carrier (integer_mod_ring p_25519) /\
  weierstrass_nonsingular (integer_mod_ring p_25519,&a_25519,&b_25519) [sufficient3] by REWRITE_TAC [a_25519; b_25519; p_25519; weierstrass_nonsingular], sufficient4;
  field (integer_mod_ring p_25519) /\
  ~(ring_char (integer_mod_ring p_25519) = 2) /\
  ~(ring_char (integer_mod_ring p_25519) = 3) /\
  &a_25519 IN ring_carrier (integer_mod_ring p_25519) /\
  &b_25519 IN ring_carrier (integer_mod_ring p_25519) /\
  weierstrass_nonsingular (integer_mod_ring p_25519,&a_25519,&b_25519) [sufficient2] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_P25519], sufficient3;
  group_carrier
  (weierstrass_group (integer_mod_ring p_25519,&a_25519,&b_25519)) =
  weierstrass_curve (integer_mod_ring p_25519,&a_25519,&b_25519) /\
  group_id
  (weierstrass_group (integer_mod_ring p_25519,&a_25519,&b_25519)) =
  NONE /\
  group_inv
  (weierstrass_group (integer_mod_ring p_25519,&a_25519,&b_25519)) =
  weierstrass_neg (integer_mod_ring p_25519,&a_25519,&b_25519) /\
  group_mul
  (weierstrass_group (integer_mod_ring p_25519,&a_25519,&b_25519)) =
  weierstrass_add (integer_mod_ring p_25519,&a_25519,&b_25519) [sufficient] by MATCH_MP_TAC WEIERSTRASS_GROUP, sufficient2;
qed by REWRITE_TAC [wei25519_group], sufficient;
|miz}));;

add_ecgroup [a_25519; b_25519; p_25519] WEI25519_GROUP;;

let FINITE_GROUP_CARRIER_WEI25519 = Miz3_inline.prove
 (`FINITE(group_carrier wei25519_group)`,
  ("@binding:EC/wei25519.ml:93:4:FINITE_GROUP_CARRIER_WEI25519:0", {miz|FINITE (group_carrier wei25519_group)
proof
  ~(p_25519 = 0) [sufficient3] by (REWRITE_TAC [p_25519] THEN CONV_TAC NUM_REDUCE_CONV);
  field (integer_mod_ring p_25519) /\
  FINITE (ring_carrier (integer_mod_ring p_25519)) [sufficient2] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING; PRIME_P25519], sufficient3;
  FINITE (weierstrass_curve (integer_mod_ring p_25519,&a_25519,&b_25519)) [sufficient] by MATCH_MP_TAC FINITE_WEIERSTRASS_CURVE, sufficient2;
qed by REWRITE_TAC [WEI25519_GROUP], sufficient;
|miz}));;

let GENERATOR_IN_GROUP_CARRIER_WEI25519 = Miz3_inline.prove
 (`G_25519 IN group_carrier wei25519_group`,
  ("@binding:EC/wei25519.ml:100:4:GENERATOR_IN_GROUP_CARRIER_WEI25519:0", {miz|G_25519 IN group_carrier wei25519_group by (REWRITE_TAC [G_25519] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_WEI25519_G25519 = Miz3_inline.prove
 (`group_element_order wei25519_group G_25519 = n_25519`,
  ("@binding:EC/wei25519.ml:104:4:GROUP_ELEMENT_ORDER_WEI25519_G25519:0", {miz|(group_element_order:((int#int)option)group->(int#int)option->num)
(wei25519_group:((int#int)option)group)
(G_25519:(int#int)option) =
(n_25519:num) [1]
proof
  (NONE:(int#int)option) = (NONE:(int#int)option) [2] by REFL_TAC;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (wei25519_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)19298681539552699237261830834781317975544997444273427339909597334652188435546,
   (int_of_num:num->int)14781619447589544791020593568409986887264606134616475288964881837755586237401))
  7237005577332262213973186563042994240857116359379907606001950938285454250989 =
  (NONE:(int#int)option) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV ECGROUP_POW_CONV)),2;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (wei25519_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)19298681539552699237261830834781317975544997444273427339909597334652188435546,
   (int_of_num:num->int)14781619447589544791020593568409986887264606134616475288964881837755586237401))
  (n_25519:num) =
  (NONE:(int#int)option) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [n_25519]),3;
  ~((G_25519:(int#int)option) =
    (group_id:((int#int)option)group->(int#int)option)
    (wei25519_group:((int#int)option)group)) /\
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (wei25519_group:((int#int)option)group)
  (G_25519:(int#int)option)
  (n_25519:num) =
  (group_id:((int#int)option)group->(int#int)option)
  (wei25519_group:((int#int)option)group) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [G_25519; el 1 (CONJUNCTS WEI25519_GROUP); option_DISTINCT]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [GROUP_ELEMENT_ORDER_UNIQUE_PRIME;
  GENERATOR_IN_GROUP_CARRIER_WEI25519;
  PRIME_N25519]),5;
|miz}));;

let FULLGENERATOR_IN_GROUP_CARRIER_WEI25519 = Miz3_inline.prove
 (`GG_25519 IN group_carrier wei25519_group`,
  ("@binding:EC/wei25519.ml:113:4:FULLGENERATOR_IN_GROUP_CARRIER_WEI25519:0", {miz|GG_25519 IN group_carrier wei25519_group by (REWRITE_TAC [GG_25519] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_WEI25519_GG25519 = Miz3_inline.prove
 (`group_element_order wei25519_group GG_25519 = 8 * n_25519`,
  ("@binding:EC/wei25519.ml:117:4:GROUP_ELEMENT_ORDER_WEI25519_GG25519:0", {miz|group_element_order wei25519_group GG_25519 = 8 * n_25519
proof
  set h = SOME
  ((&784994156384216107199399111990385161439916830893843497063691184659069321411 :int),
   (&10506421237558716435988711236408671798265365380393424752549290025458740468278 :int)) [definition];
  SOME
  (&784994156384216107199399111990385161439916830893843497063691184659069321411,
   &10506421237558716435988711236408671798265365380393424752549290025458740468278) =
  h [fold] by SYM, definition;
  h IN group_carrier wei25519_group /\
  group_element_order wei25519_group h = 8 [first]
  proof
    SOME
    (&784994156384216107199399111990385161439916830893843497063691184659069321411,
     &10506421237558716435988711236408671798265365380393424752549290025458740468278) IN
    group_carrier wei25519_group /\
    (SOME
     (&784994156384216107199399111990385161439916830893843497063691184659069321411,
      &10506421237558716435988711236408671798265365380393424752549290025458740468278) IN
     group_carrier wei25519_group
     ==> group_element_order wei25519_group
         (SOME
         (&784994156384216107199399111990385161439916830893843497063691184659069321411,
          &10506421237558716435988711236408671798265365380393424752549290025458740468278)) =
         8) [sufficient2]
    proof
      thus SOME
      (&784994156384216107199399111990385161439916830893843497063691184659069321411,
       &10506421237558716435988711236408671798265365380393424752549290025458740468278) IN
      group_carrier wei25519_group by CONV_TAC ECGROUP_CARRIER_CONV, fold;
      thus SOME
      (&784994156384216107199399111990385161439916830893843497063691184659069321411,
       &10506421237558716435988711236408671798265365380393424752549290025458740468278) IN
      group_carrier wei25519_group
      ==> group_element_order wei25519_group
          (SOME
          (&784994156384216107199399111990385161439916830893843497063691184659069321411,
           &10506421237558716435988711236408671798265365380393424752549290025458740468278)) =
          8
      proof
        SOME
        (&784994156384216107199399111990385161439916830893843497063691184659069321411,
         &10506421237558716435988711236408671798265365380393424752549290025458740468278) IN
        group_carrier wei25519_group
        ==> group_pow wei25519_group
            (SOME
            (&784994156384216107199399111990385161439916830893843497063691184659069321411,
             &10506421237558716435988711236408671798265365380393424752549290025458740468278))
            8 =
            group_id wei25519_group /\
            (forall m.
                 0 < m /\ m < 8
                 ==> ~(group_pow wei25519_group
                       (SOME
                       (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                        &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                       m =
                       group_id wei25519_group)) [sufficient3]
        proof
          assume SOME
          (&784994156384216107199399111990385161439916830893843497063691184659069321411,
           &10506421237558716435988711236408671798265365380393424752549290025458740468278) IN
          group_carrier wei25519_group [hyp];
          group_pow wei25519_group
          (SOME
          (&784994156384216107199399111990385161439916830893843497063691184659069321411,
           &10506421237558716435988711236408671798265365380393424752549290025458740468278))
          8 =
          NONE /\
          (forall m.
               0 < m /\ m < 8
               ==> ~(group_pow wei25519_group
                     (SOME
                     (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                      &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                     m =
                     NONE)) [sufficient4]
          proof
            thus group_pow wei25519_group
            (SOME
            (&784994156384216107199399111990385161439916830893843497063691184659069321411,
             &10506421237558716435988711236408671798265365380393424752549290025458740468278))
            8 =
            NONE by (CONV_TAC (LAND_CONV ECGROUP_POW_CONV) THEN REFL_TAC), fold, hyp;
            thus forall m.
                0 < m /\ m < 8
                ==> ~(group_pow wei25519_group
                      (SOME
                      (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                       &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                      m =
                      NONE)
            proof
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                1 =
                NONE) [branch] by (CONV_TAC (RAND_CONV (LAND_CONV ECGROUP_POW_CONV)) THEN REWRITE_TAC [option_DISTINCT]), fold, hyp;
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                2 =
                NONE) [branch2] by (CONV_TAC (RAND_CONV (LAND_CONV ECGROUP_POW_CONV)) THEN REWRITE_TAC [option_DISTINCT]), fold, hyp;
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                3 =
                NONE) [branch3] by (CONV_TAC (RAND_CONV (LAND_CONV ECGROUP_POW_CONV)) THEN REWRITE_TAC [option_DISTINCT]), fold, hyp;
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                4 =
                NONE) [branch4] by (CONV_TAC (RAND_CONV (LAND_CONV ECGROUP_POW_CONV)) THEN REWRITE_TAC [option_DISTINCT]), fold, hyp;
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                5 =
                NONE) [branch5] by (CONV_TAC (RAND_CONV (LAND_CONV ECGROUP_POW_CONV)) THEN REWRITE_TAC [option_DISTINCT]), fold, hyp;
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                6 =
                NONE) [branch6] by (CONV_TAC (RAND_CONV (LAND_CONV ECGROUP_POW_CONV)) THEN REWRITE_TAC [option_DISTINCT]), fold, hyp;
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                7 =
                NONE) [branch7] by (CONV_TAC (RAND_CONV (LAND_CONV ECGROUP_POW_CONV)) THEN REWRITE_TAC [option_DISTINCT]), fold, hyp;
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                1 =
                NONE) /\
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                2 =
                NONE) /\
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                3 =
                NONE) /\
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                4 =
                NONE) /\
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                5 =
                NONE) /\
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                6 =
                NONE) /\
              ~(group_pow wei25519_group
                (SOME
                (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                 &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                7 =
                NONE) [sufficient7] by REPEAT CONJ_TAC, fold, hyp, branch, branch2, branch3, branch4, branch5, branch6, branch7;
              (0 < 0
               ==> ~(group_pow wei25519_group
                     (SOME
                     (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                      &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                     0 =
                     NONE)) /\
              (0 < 1
               ==> ~(group_pow wei25519_group
                     (SOME
                     (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                      &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                     1 =
                     NONE)) /\
              (0 < 2
               ==> ~(group_pow wei25519_group
                     (SOME
                     (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                      &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                     2 =
                     NONE)) /\
              (0 < 3
               ==> ~(group_pow wei25519_group
                     (SOME
                     (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                      &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                     3 =
                     NONE)) /\
              (0 < 4
               ==> ~(group_pow wei25519_group
                     (SOME
                     (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                      &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                     4 =
                     NONE)) /\
              (0 < 5
               ==> ~(group_pow wei25519_group
                     (SOME
                     (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                      &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                     5 =
                     NONE)) /\
              (0 < 6
               ==> ~(group_pow wei25519_group
                     (SOME
                     (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                      &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                     6 =
                     NONE)) /\
              (0 < 7
               ==> ~(group_pow wei25519_group
                     (SOME
                     (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                      &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                     7 =
                     NONE)) [sufficient6] by CONV_TAC NUM_REDUCE_CONV, fold, hyp, sufficient7;
              forall m.
                  m < 8
                  ==> 0 < m
                  ==> ~(group_pow wei25519_group
                        (SOME
                        (&784994156384216107199399111990385161439916830893843497063691184659069321411,
                         &10506421237558716435988711236408671798265365380393424752549290025458740468278))
                        m =
                        NONE) [sufficient5] by CONV_TAC EXPAND_CASES_CONV, fold, hyp, sufficient6;
            qed by REWRITE_TAC [IMP_CONJ_ALT], sufficient5;
          end;
        qed by REWRITE_TAC [WEI25519_GROUP], sufficient4;
      qed by SIMP_TAC [GROUP_ELEMENT_ORDER_UNIQUE_ALT; ARITH], fold, sufficient3;
    end;
    SOME
    (&784994156384216107199399111990385161439916830893843497063691184659069321411,
     &10506421237558716435988711236408671798265365380393424752549290025458740468278) IN
    group_carrier wei25519_group /\
    group_element_order wei25519_group
    (SOME
    (&784994156384216107199399111990385161439916830893843497063691184659069321411,
     &10506421237558716435988711236408671798265365380393424752549290025458740468278)) =
    8 [sufficient] by MATCH_MP_TAC (TAUT `p /\ (p ==> q) ==> p /\ q`), sufficient2;
  qed by EXPAND_TAC "h", fold, sufficient;
  now [second]
    assume h IN group_carrier wei25519_group [hyp2];
    assume group_element_order wei25519_group h = 8 [hyp3];
    thus group_element_order wei25519_group GG_25519 = 8 * n_25519
    proof
      GG_25519 = group_mul wei25519_group h G_25519 [first2]
      proof
        SOME
        (&26209954324546670665403455918906049867068731898706945806410342575476729061509,
         &35197529511187359173101698576797651179158701633820552795916138355302448607023) =
        group_mul wei25519_group
        (SOME
        (&784994156384216107199399111990385161439916830893843497063691184659069321411,
         &10506421237558716435988711236408671798265365380393424752549290025458740468278))
        (SOME
        (&19298681539552699237261830834781317975544997444273427339909597334652188435546,
         &14781619447589544791020593568409986887264606134616475288964881837755586237401)) [sufficient9] by (CONV_TAC (RAND_CONV ECGROUP_MUL_CONV) THEN REFL_TAC), fold, hyp2, hyp3;
        GG_25519 =
        group_mul wei25519_group
        (SOME
        (&784994156384216107199399111990385161439916830893843497063691184659069321411,
         &10506421237558716435988711236408671798265365380393424752549290025458740468278))
        G_25519 [sufficient8] by REWRITE_TAC [G_25519; GG_25519], sufficient9;
      qed by EXPAND_TAC "h", fold, hyp2, hyp3, sufficient8;
      group_element_order wei25519_group (group_mul wei25519_group h G_25519) =
      8 * n_25519 [second2]
      proof
        group_mul wei25519_group h G_25519 = group_mul wei25519_group G_25519 h /\
        coprime (8,n_25519) [sufficient13]
        proof
          thus group_mul wei25519_group h G_25519 = group_mul wei25519_group G_25519 h
          proof
            group_mul wei25519_group
            (SOME
            (&784994156384216107199399111990385161439916830893843497063691184659069321411,
             &10506421237558716435988711236408671798265365380393424752549290025458740468278))
            (SOME
            (&19298681539552699237261830834781317975544997444273427339909597334652188435546,
             &14781619447589544791020593568409986887264606134616475288964881837755586237401)) =
            group_mul wei25519_group
            (SOME
            (&19298681539552699237261830834781317975544997444273427339909597334652188435546,
             &14781619447589544791020593568409986887264606134616475288964881837755586237401))
            (SOME
            (&784994156384216107199399111990385161439916830893843497063691184659069321411,
             &10506421237558716435988711236408671798265365380393424752549290025458740468278)) [sufficient15] by (CONV_TAC (BINOP_CONV ECGROUP_MUL_CONV) THEN REFL_TAC), fold, hyp2, hyp3;
            group_mul wei25519_group
            (SOME
            (&784994156384216107199399111990385161439916830893843497063691184659069321411,
             &10506421237558716435988711236408671798265365380393424752549290025458740468278))
            G_25519 =
            group_mul wei25519_group G_25519
            (SOME
            (&784994156384216107199399111990385161439916830893843497063691184659069321411,
             &10506421237558716435988711236408671798265365380393424752549290025458740468278)) [sufficient14] by REWRITE_TAC [G_25519], sufficient15;
          qed by EXPAND_TAC "h", fold, hyp2, hyp3, sufficient14;
          thus coprime (8,n_25519) by (REWRITE_TAC [n_25519] THEN CONV_TAC COPRIME_CONV), fold, hyp2, hyp3;
        end;
        G_25519 IN group_carrier wei25519_group /\
        group_mul wei25519_group h G_25519 = group_mul wei25519_group G_25519 h /\
        coprime (8,n_25519) [sufficient12] by REWRITE_TAC [GENERATOR_IN_GROUP_CARRIER_WEI25519], sufficient13;
        (G_25519 IN group_carrier wei25519_group /\
         group_mul wei25519_group h G_25519 =
         group_mul wei25519_group G_25519 h /\
         coprime (8,n_25519)
         ==> group_element_order wei25519_group
             (group_mul wei25519_group h G_25519) =
             8 * n_25519)
        ==> group_element_order wei25519_group
            (group_mul wei25519_group h G_25519) =
            8 * n_25519 [sufficient11] by DISCH_THEN MATCH_MP_TAC, fold, hyp2, hyp3, sufficient12;
        (h IN group_carrier wei25519_group /\
         G_25519 IN group_carrier wei25519_group /\
         group_mul wei25519_group h G_25519 =
         group_mul wei25519_group G_25519 h /\
         coprime
         (group_element_order wei25519_group h,
          group_element_order wei25519_group G_25519)
         ==> group_element_order wei25519_group
             (group_mul wei25519_group h G_25519) =
             group_element_order wei25519_group h *
             group_element_order wei25519_group G_25519)
        ==> group_element_order wei25519_group
            (group_mul wei25519_group h G_25519) =
            8 * n_25519 [sufficient10] by ASM_REWRITE_TAC [GROUP_ELEMENT_ORDER_WEI25519_G25519], fold, hyp2, hyp3, sufficient11;
      qed by W
        ((o)
           ((o)
              ((o) MP_TAC (PART_MATCH ((o) lhand rand) GROUP_ELEMENT_ORDER_MUL_EQ))
              lhand) snd), fold, hyp2, hyp3, sufficient10;
    qed by SUBGOAL_THEN `GG_25519 = group_mul wei25519_group h G_25519`
      SUBST1_TAC, fold, hyp2, hyp3, first2, second2;
  end;
qed by SUBGOAL_THEN
  `h IN group_carrier wei25519_group /\
    group_element_order wei25519_group h = 8`
  STRIP_ASSUME_TAC, fold, first, second;
|miz}));;

let SIZE_WEI25519_GROUP = Miz3_inline.prove
 (`group_carrier wei25519_group HAS_SIZE (8 * n_25519)`,
  ("@binding:EC/wei25519.ml:152:4:SIZE_WEI25519_GROUP:0", {miz|group_carrier wei25519_group HAS_SIZE 8 * n_25519
proof
  now [sufficient5]
    let d be num;
    thus CARD (group_carrier wei25519_group) = (8 * n_25519) * d
    ==> CARD (group_carrier wei25519_group) = 8 * n_25519
    proof
      now [branch]
        assume d = 0 [hyp];
        thus CARD (group_carrier wei25519_group) = (8 * n_25519) * d
        ==> CARD (group_carrier wei25519_group) = 8 * n_25519 by ASM_SIMP_TAC
          [CARD_EQ_0;
          FINITE_GROUP_CARRIER_WEI25519;
          MULT_CLAUSES;
          GROUP_CARRIER_NONEMPTY], hyp;
      end;
      now [branch2]
        assume d = 1 [hyp2];
        thus CARD (group_carrier wei25519_group) = (8 * n_25519) * d
        ==> CARD (group_carrier wei25519_group) = 8 * n_25519 by ASM_SIMP_TAC
          [CARD_EQ_0;
          FINITE_GROUP_CARRIER_WEI25519;
          MULT_CLAUSES;
          GROUP_CARRIER_NONEMPTY], hyp2;
      end;
      now [branch3]
        assume 2 <= d [hyp3];
        thus CARD (group_carrier wei25519_group) = (8 * n_25519) * d
        ==> CARD (group_carrier wei25519_group) = 8 * n_25519
        proof
          (FINITE (ring_carrier (integer_mod_ring p_25519))
           ==> CARD
               (weierstrass_curve (integer_mod_ring p_25519,&a_25519,&b_25519)) <=
               2 * CARD (ring_carrier (integer_mod_ring p_25519)) + 1)
          ==> CARD
              (weierstrass_curve (integer_mod_ring p_25519,&a_25519,&b_25519)) <
              16 * n_25519 [sufficient11] by (SIMP_TAC
            [FINITE_INTEGER_MOD_RING;
            CARD_INTEGER_MOD_RING;
            n_25519;
            p_25519;
            ARITH_EQ] THEN ARITH_TAC), hyp3;
          (field (integer_mod_ring p_25519) /\
           FINITE (ring_carrier (integer_mod_ring p_25519))
           ==> CARD
               (weierstrass_curve (integer_mod_ring p_25519,&a_25519,&b_25519)) <=
               2 * CARD (ring_carrier (integer_mod_ring p_25519)) + 1)
          ==> CARD
              (weierstrass_curve (integer_mod_ring p_25519,&a_25519,&b_25519)) <
              16 * n_25519 [sufficient10] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; PRIME_P25519], sufficient11;
          CARD (weierstrass_curve (integer_mod_ring p_25519,&a_25519,&b_25519)) <
          16 * n_25519 [sufficient9] by W
            ((o)
               ((o)
                  ((o) MP_TAC
                     (PART_MATCH ((o) lhand rand) CARD_BOUND_WEIERSTRASS_CURVE)) lhand)
               snd), hyp3, sufficient10;
          CARD (group_carrier wei25519_group) <
          16 *
          7237005577332262213973186563042994240857116359379907606001950938285454250989 /\
          2 <= d [sufficient8] by ASM_REWRITE_TAC [GSYM n_25519; WEI25519_GROUP], hyp3, sufficient9;
          CARD (group_carrier wei25519_group) < 16 * n_25519 /\
          2 * n_25519 <= d * n_25519 [sufficient7] by REWRITE_TAC [LE_MULT_RCANCEL; n_25519; ARITH_EQ], sufficient8;
          CARD (group_carrier wei25519_group) = (8 * n_25519) * d
          ==> (8 * n_25519) * d = 8 * n_25519 [sufficient6] by MATCH_MP_TAC
            (ARITH_RULE
               `s < 16 * n /\ 2 * n <= d * n ==> s = (8 * n) * d ==> x = 8 * n`), sufficient7;
        qed by ASM_SIMP_TAC
          [CARD_EQ_0;
          FINITE_GROUP_CARRIER_WEI25519;
          MULT_CLAUSES;
          GROUP_CARRIER_NONEMPTY], hyp3, sufficient6;
      end;
    qed by REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
      (ARITH_RULE `d = 0 \/ d = 1 \/ 2 <= d`), branch, branch2, branch3;
  end;
  forall x.
      CARD (group_carrier wei25519_group) = (8 * n_25519) * x
      ==> CARD (group_carrier wei25519_group) = 8 * n_25519 [sufficient4] by X_GEN_TAC `d:num`, sufficient5;
  group_element_order wei25519_group GG_25519 divides
  CARD (group_carrier wei25519_group)
  ==> CARD (group_carrier wei25519_group) = 8 * n_25519 [sufficient3] by REWRITE_TAC
    [divides; LEFT_IMP_EXISTS_THM; GROUP_ELEMENT_ORDER_WEI25519_GG25519], sufficient4;
  (GG_25519 IN group_carrier wei25519_group /\
   FINITE (group_carrier wei25519_group)
   ==> group_element_order wei25519_group GG_25519 divides
       CARD (group_carrier wei25519_group))
  ==> CARD (group_carrier wei25519_group) = 8 * n_25519 [sufficient2] by REWRITE_TAC
    [FINITE_GROUP_CARRIER_WEI25519; FULLGENERATOR_IN_GROUP_CARRIER_WEI25519], sufficient3;
  CARD (group_carrier wei25519_group) = 8 * n_25519 [sufficient] by MP_TAC
    (ISPECL [`wei25519_group`; `GG_25519`]
       GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER), sufficient2;
qed by REWRITE_TAC [HAS_SIZE; FINITE_GROUP_CARRIER_WEI25519], sufficient;
|miz}));;

let GENERATED_WEI25519_GROUP = Miz3_inline.prove
 (`subgroup_generated wei25519_group {GG_25519} = wei25519_group`,
  ("@binding:EC/wei25519.ml:176:4:GENERATED_WEI25519_GROUP:0", {miz|subgroup_generated wei25519_group {GG_25519} = wei25519_group
proof
  group_element_order wei25519_group GG_25519 =
  CARD (group_carrier wei25519_group) [sufficient] by REWRITE_TAC
    [GROUP_ELEMENT_ORDER_WEI25519_GG25519;
    REWRITE_RULE [HAS_SIZE] SIZE_WEI25519_GROUP];
qed by SIMP_TAC
  [SUBGROUP_GENERATED_ELEMENT_ORDER;
  FULLGENERATOR_IN_GROUP_CARRIER_WEI25519;
  FINITE_GROUP_CARRIER_WEI25519], sufficient;
|miz}));;

let CYCLIC_WEI25519_GROUP = Miz3_inline.prove
 (`cyclic_group wei25519_group`,
  ("@binding:EC/wei25519.ml:184:4:CYCLIC_WEI25519_GROUP:0", {miz|cyclic_group wei25519_group by MESON_TAC [CYCLIC_GROUP_ALT; GENERATED_WEI25519_GROUP];
|miz}));;

let ABELIAN_WEI25519_GROUP = Miz3_inline.prove
 (`abelian_group wei25519_group`,
  ("@binding:EC/wei25519.ml:188:4:ABELIAN_WEI25519_GROUP:0", {miz|abelian_group wei25519_group by MESON_TAC [CYCLIC_WEI25519_GROUP; CYCLIC_IMP_ABELIAN_GROUP];
|miz}));;

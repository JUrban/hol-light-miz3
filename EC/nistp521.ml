(* ========================================================================= *)
(* The NIST-recommended elliptic curve P-521, aka secp521r1.                 *)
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

let p_521 = new_definition `p_521 = 6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151`;;
let n_521 = new_definition `n_521 = 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449`;;
let SEED_521 = new_definition `SEED_521 = 0xd09e8800291cb85396cc6717393284aaa0da64ba`;;
let c_521 = new_definition `c_521 = 0x0b48bfa5f420a34949539d2bdfc264eeeeb077688e44fbf0ad8f6d0edb37bd6b533281000518e19f1b9ffbe0fe9ed8a3c2200b8f875e523868c70c1e5bf55bad637`;;
let b_521 = new_definition `b_521 = 0x051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00`;;
let G_521 = new_definition `G_521 = SOME(&0xc6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66:int,&0x11839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650:int)`;;

let nistp521 = define
 `nistp521 =
   (integer_mod_ring p_521,
     ring_neg (integer_mod_ring p_521) (&3),
     &b_521:int)`;;

(* ------------------------------------------------------------------------- *)
(* Primality of the field characteristic and group order.                    *)
(* ------------------------------------------------------------------------- *)

let P_521 = Miz3_inline.prove
 (`p_521 = 2 EXP 521 - 1`,
  ("@binding:EC/nistp521.ml:35:4:P_521:0", {miz|p_521 = 2 EXP 521 - 1 by (REWRITE_TAC [p_521] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let PRIME_P521 = time Miz3_inline.prove
 (`prime p_521`,
  ("@binding:EC/nistp521.ml:39:4:PRIME_P521:0", {miz|prime p_521
proof
  prime
  6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 [sufficient] by (o) CONV_TAC PRIME_RULE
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
    "53";
    "59";
    "61";
    "79";
    "89";
    "103";
    "109";
    "113";
    "131";
    "151";
    "157";
    "173";
    "179";
    "223";
    "227";
    "257";
    "277";
    "317";
    "347";
    "397";
    "521";
    "683";
    "1051";
    "1237";
    "1381";
    "1433";
    "1613";
    "1663";
    "2437";
    "2731";
    "3191";
    "8191";
    "23609";
    "28793";
    "42641";
    "49481";
    "51481";
    "61681";
    "409891";
    "858001";
    "2995763";
    "5746001";
    "7623851";
    "8620289";
    "9211861";
    "34110701";
    "308761441";
    "2400573761";
    "2534364967";
    "24098228377";
    "65427463921";
    "674750394557";
    "108140989558681";
    "145295143558111";
    "361725589517273017";
    "173308343918874810521923841"];
qed by REWRITE_TAC [p_521], sufficient;
|miz}));;

let PRIME_N521 = time Miz3_inline.prove
 (`prime n_521`,
  ("@binding:EC/nistp521.ml:53:4:PRIME_N521:0", {miz|prime n_521
proof
  prime
  6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449 [sufficient] by (o) CONV_TAC PRIME_RULE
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
    "47";
    "53";
    "59";
    "61";
    "71";
    "73";
    "79";
    "97";
    "109";
    "113";
    "127";
    "131";
    "157";
    "181";
    "191";
    "193";
    "227";
    "229";
    "233";
    "241";
    "257";
    "263";
    "277";
    "281";
    "311";
    "421";
    "547";
    "593";
    "641";
    "659";
    "811";
    "877";
    "1187";
    "1283";
    "1543";
    "5449";
    "6043";
    "9227";
    "10861";
    "14461";
    "15601";
    "17293";
    "17467";
    "20341";
    "65677";
    "92581";
    "133279";
    "161969";
    "370471";
    "495527";
    "777241";
    "6937379";
    "8196883";
    "10577321";
    "10924559";
    "19353437";
    "186406729";
    "1458105463";
    "101785224689";
    "43800962361397";
    "60018716061994831";
    "88599952463812275001";
    "3473195323567808068309";
    "4239602065187190872179";
    "1647781915921980690468599";
    "144471089338257942164514676806340723";
    "7427946019382605513260578233234962521";
    "15994076126984618329123851002118749004583184815459808099";
    "3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511";
    "3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943"];
qed by REWRITE_TAC [n_521], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic sanity check on the (otherwise unused) c parameter.                 *)
(* ------------------------------------------------------------------------- *)

let SANITY_CHECK_521 = Miz3_inline.prove
 (`(&b_521 pow 2 * &c_521:int == -- &27) (mod &p_521)`,
  ("@binding:EC/nistp521.ml:77:4:SANITY_CHECK_521:0", {miz|(&b_521 pow 2 * &c_521 == -- (&27 :int)) (mod &p_521)
proof
  ((&1093849038073734274511112390766805569936207598951683748994586394495953116150735016013708737573759623248592132296706313309438452531591012912142327488478985984 :int) pow
   2 *
   &2420736670956961470587751833778383872272949280174637971106318223956010636355557333899035866342650378575221277268886182704643828850020061383251826928984446519 ==
   -- &27)
  (mod &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151) [sufficient] by (REWRITE_TAC [GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV);
qed by REWRITE_TAC [G_521; p_521; b_521; c_521], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group and proof of its key properties.            *)
(* ------------------------------------------------------------------------- *)

let p521_group = define
 `p521_group =
   weierstrass_group
    (integer_mod_ring p_521,
     ring_neg (integer_mod_ring p_521) (&3),
     &b_521)`;;

let P521_GROUP = Miz3_inline.prove
 (`group_carrier p521_group =
     weierstrass_curve
      (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521) /\
   group_id p521_group =
     NONE /\
   group_inv p521_group =
     weierstrass_neg
      (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521) /\
   group_mul p521_group =
     weierstrass_add
      (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521)`,
  ("@binding:EC/nistp521.ml:93:4:P521_GROUP:0", {miz|group_carrier p521_group =
weierstrass_curve
(integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521) /\
group_id p521_group = NONE /\
group_inv p521_group =
weierstrass_neg
(integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521) /\
group_mul p521_group =
weierstrass_add
(integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521)
proof
  ~(6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
    2) /\
  ~(6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
    3) /\
  ring_neg
  (integer_mod_ring
  6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
  (&3) IN
  ring_carrier
  (integer_mod_ring
  6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151) /\
  &1093849038073734274511112390766805569936207598951683748994586394495953116150735016013708737573759623248592132296706313309438452531591012912142327488478985984 IN
  ring_carrier
  (integer_mod_ring
  6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151) /\
  ~(ring_add
    (integer_mod_ring
    6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
    (ring_mul
     (integer_mod_ring
     6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
     (ring_of_num
      (integer_mod_ring
      6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
     4)
    (ring_pow
     (integer_mod_ring
     6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
     (ring_neg
      (integer_mod_ring
      6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
     (&3))
    3))
    (ring_mul
     (integer_mod_ring
     6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
     (ring_of_num
      (integer_mod_ring
      6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
     27)
    (ring_pow
     (integer_mod_ring
     6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
     (&1093849038073734274511112390766805569936207598951683748994586394495953116150735016013708737573759623248592132296706313309438452531591012912142327488478985984)
    2)) =
    ring_0
    (integer_mod_ring
    6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)) [sufficient4] by (SIMP_TAC [INTEGER_MOD_RING_CLAUSES; ARITH; IN_ELIM_THM] THEN CONV_TAC INT_REDUCE_CONV);
  ~(p_521 = 2) /\
  ~(p_521 = 3) /\
  ring_neg (integer_mod_ring p_521) (&3) IN
  ring_carrier (integer_mod_ring p_521) /\
  &b_521 IN ring_carrier (integer_mod_ring p_521) /\
  weierstrass_nonsingular
  (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521) [sufficient3] by REWRITE_TAC [p_521; b_521; weierstrass_nonsingular], sufficient4;
  field (integer_mod_ring p_521) /\
  ~(ring_char (integer_mod_ring p_521) = 2) /\
  ~(ring_char (integer_mod_ring p_521) = 3) /\
  ring_neg (integer_mod_ring p_521) (&3) IN
  ring_carrier (integer_mod_ring p_521) /\
  &b_521 IN ring_carrier (integer_mod_ring p_521) /\
  weierstrass_nonsingular
  (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521) [sufficient2] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_P521], sufficient3;
  group_carrier
  (weierstrass_group
  (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521)) =
  weierstrass_curve
  (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521) /\
  group_id
  (weierstrass_group
  (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521)) =
  NONE /\
  group_inv
  (weierstrass_group
  (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521)) =
  weierstrass_neg
  (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521) /\
  group_mul
  (weierstrass_group
  (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521)) =
  weierstrass_add
  (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521) [sufficient] by MATCH_MP_TAC WEIERSTRASS_GROUP, sufficient2;
qed by REWRITE_TAC [p521_group], sufficient;
|miz}));;

add_ecgroup [p_521; b_521] P521_GROUP;;

let NO_ROOTS_P521 = Miz3_inline.prove
 (`!x:int. ~((x pow 3 - &3 * x + &b_521 == &0) (mod &p_521))`,
  ("@binding:EC/nistp521.ml:114:4:NO_ROOTS_P521:0", {miz|!x:int. ~((x pow 3 - &3 * x + &b_521 == &0) (mod &p_521)) by exec_tactic "EXCLUDE_MODULAR_CUBIC_ROOTS_TAC PRIME_P521 [p_521;b_521]";
|miz}));;

let GENERATOR_IN_GROUP_CARRIER_521 = Miz3_inline.prove
 (`G_521 IN group_carrier p521_group`,
  ("@binding:EC/nistp521.ml:118:4:GENERATOR_IN_GROUP_CARRIER_521:0", {miz|G_521 IN group_carrier p521_group by (REWRITE_TAC [G_521] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_G521 = Miz3_inline.prove
 (`group_element_order p521_group G_521 = n_521`,
  ("@binding:EC/nistp521.ml:122:4:GROUP_ELEMENT_ORDER_G521:0", {miz|group_element_order p521_group G_521 = n_521 by exec_tactic "SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME; GENERATOR_IN_GROUP_CARRIER_521;\n           PRIME_N521] THEN\n  REWRITE_TAC[G_521; el 1 (CONJUNCTS P521_GROUP); option_DISTINCT] THEN\n  REWRITE_TAC[n_521] THEN CONV_TAC(LAND_CONV ECGROUP_POW_CONV) THEN\n  REFL_TAC";
|miz}));;

let FINITE_GROUP_CARRIER_P521 = Miz3_inline.prove
 (`FINITE(group_carrier p521_group)`,
  ("@binding:EC/nistp521.ml:130:4:FINITE_GROUP_CARRIER_P521:0", {miz|FINITE (group_carrier p521_group)
proof
  ~(p_521 = 0) [sufficient3] by (REWRITE_TAC [p_521] THEN CONV_TAC NUM_REDUCE_CONV);
  field (integer_mod_ring p_521) /\
  FINITE (ring_carrier (integer_mod_ring p_521)) [sufficient2] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING; PRIME_P521], sufficient3;
  FINITE
  (weierstrass_curve
  (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521)) [sufficient] by MATCH_MP_TAC FINITE_WEIERSTRASS_CURVE, sufficient2;
qed by REWRITE_TAC [P521_GROUP], sufficient;
|miz}));;

let SIZE_P521_GROUP = Miz3_inline.prove
 (`group_carrier p521_group HAS_SIZE n_521`,
  ("@binding:EC/nistp521.ml:136:4:SIZE_P521_GROUP:0", {miz|group_carrier p521_group HAS_SIZE n_521
proof
  exists a.
      FINITE (group_carrier p521_group) /\
      CARD (group_carrier p521_group) < 3 * n_521 /\
      (forall x.
           x IN group_carrier p521_group /\ group_inv p521_group x = x
           ==> x = group_id p521_group) /\
      a IN group_carrier p521_group /\
      group_element_order p521_group a = n_521 [sufficient]
  proof
    take G_521;
    CARD
    (weierstrass_curve
    (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521)) <
    3 * n_521 /\
    (forall x.
         x IN
         weierstrass_curve
         (integer_mod_ring p_521,
          ring_neg (integer_mod_ring p_521) (&3),
          &b_521) /\
         weierstrass_neg
         (integer_mod_ring p_521,
          ring_neg (integer_mod_ring p_521) (&3),
          &b_521)
         x =
         x
         ==> x = NONE) [sufficient3]
    proof
      thus CARD
      (weierstrass_curve
      (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521)) <
      3 * n_521
      proof
        ~(p_521 = 0) [first2] by (REWRITE_TAC [p_521] THEN CONV_TAC NUM_REDUCE_CONV);
        CARD
        (weierstrass_curve
        (integer_mod_ring p_521,ring_neg (integer_mod_ring p_521) (&3),&b_521)) <=
        2 * CARD (ring_carrier (integer_mod_ring p_521)) + 1
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_521,
             ring_neg (integer_mod_ring p_521) (&3),
             &b_521)) <
            3 * n_521 [second2]
        proof
          13729595320261219429963801598162786434538870600286610818788926918371086366795312104245119281322909109954592622782961716074243975999433287625148056582230114303 <
          3 * n_521 [sufficient25] by (REWRITE_TAC [n_521] THEN CONV_TAC NUM_REDUCE_CONV);
          2 * CARD (ring_carrier (integer_mod_ring p_521)) + 1 < 3 * n_521 [sufficient24] by SIMP_TAC [CARD_INTEGER_MOD_RING; p_521; ARITH], sufficient25;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] LET_TRANS), sufficient24;
        (~(p_521 = 0)
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_521,
              ring_neg (integer_mod_ring p_521) (&3),
              &b_521)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_521)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_521,
             ring_neg (integer_mod_ring p_521) (&3),
             &b_521)) <
            3 * n_521 [sufficient23] by ANTS_TAC, first2, second2;
        (prime p_521 /\ ~(p_521 = 0)
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_521,
              ring_neg (integer_mod_ring p_521) (&3),
              &b_521)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_521)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_521,
             ring_neg (integer_mod_ring p_521) (&3),
             &b_521)) <
            3 * n_521 [sufficient22] by REWRITE_TAC [PRIME_P521], sufficient23;
        (field (integer_mod_ring p_521) /\
         FINITE (ring_carrier (integer_mod_ring p_521))
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_521,
              ring_neg (integer_mod_ring p_521) (&3),
              &b_521)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_521)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_521,
             ring_neg (integer_mod_ring p_521) (&3),
             &b_521)) <
            3 * n_521 [sufficient21] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING], sufficient22;
      qed by W
        ((o)
           ((o)
              ((o) MP_TAC
                 (PART_MATCH ((o) lhand rand) CARD_BOUND_WEIERSTRASS_CURVE)) lhand)
           snd), sufficient21;
      thus forall x.
          x IN
          weierstrass_curve
          (integer_mod_ring p_521,
           ring_neg (integer_mod_ring p_521) (&3),
           &b_521) /\
          weierstrass_neg
          (integer_mod_ring p_521,
           ring_neg (integer_mod_ring p_521) (&3),
           &b_521)
          x =
          x
          ==> x = NONE
      proof
        now [sufficient6]
          let x y be int;
          thus ~((x IN ring_carrier (integer_mod_ring p_521) /\
             y IN ring_carrier (integer_mod_ring p_521) /\
             ring_pow (integer_mod_ring p_521) y 2 =
             ring_add (integer_mod_ring p_521)
             (ring_pow (integer_mod_ring p_521) x 3)
             (ring_add (integer_mod_ring p_521)
              (ring_mul (integer_mod_ring p_521)
               (ring_neg (integer_mod_ring p_521) (&3))
              x)
             (&b_521))) /\
            SOME (x,ring_neg (integer_mod_ring p_521) y) = SOME (x,y))
          proof
            ~(((&0 <= x /\
                x <
                &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151) /\
               (&0 <= y /\
                y <
                &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151) /\
               y pow 2 rem
               &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
               (x pow 3 + -- &3 * x + &b_521) rem
               &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151) /\
              --y rem
              &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
              y) [sufficient11]
            proof
              cases;
              suppose y = &0 [case_hyp];
                now [sufficient14]
                  assume &0 <= x [hyp];
                  assume x <
                  &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 [hyp2];
                  thus (x pow 3 + -- &3 * x + &b_521) rem
                  &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
                  &0
                  ==> false
                  proof
                    ~(x pow 3 - &3 * x + &b_521 == &0) (mod &p_521)
                    ==> (x pow 3 + -- &3 * x + &b_521) rem
                        &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
                        &0
                    ==> false [sufficient15] by REWRITE_TAC [INT_ARITH `y - &3 * x + b:int = y + (-- &3) * x + b`; GSYM INT_REM_EQ; p_521; INT_REM_ZERO];
                  qed by MP_TAC (SPEC `x:int` NO_ROOTS_P521), case_hyp, hyp, hyp2, sufficient15;
                end;
                ~((&0 <= x /\
                   x <
                   &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151) /\
                  &0 =
                  (x pow 3 + -- &3 * x + &b_521) rem
                  &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151) [sufficient13] by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ((o) MP_TAC SYM)), case_hyp, sufficient14;
                ~((((&0 :int) <= x /\
                    x <
                    &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151) /\
                   ((&0 :int) <= (&0 :int) /\
                    (&0 :int) <
                    &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151) /\
                   (&0 :int) pow 2 rem
                   &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
                   (x pow 3 + -- &3 * x + &b_521) rem
                   &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151) /\
                  -- (&0 :int) rem
                  &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
                  (&0 :int)) [sufficient12] by CONV_TAC INT_REDUCE_CONV, case_hyp, sufficient13;
              qed by ASM_REWRITE_TAC [], case_hyp, sufficient12;
              suppose ~(y = &0) [case_hyp2];
                now [sufficient16]
                  assume &0 <= x [hyp3];
                  assume x <
                  &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 [hyp4];
                  assume &0 <= y [hyp5];
                  assume y <
                  &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 [hyp6];
                  assume y pow 2 rem
                  &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
                  (x pow 3 + -- &3 * x + &b_521) rem
                  &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 [hyp7];
                  assume --y rem
                  &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
                  y [hyp8];
                  thus false
                  proof
                    y rem
                    &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
                    y
                    ==> --y rem
                        &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
                        y rem
                        &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 [fact] by MATCH_MP
                      (INT_ARITH
                         `--y rem p = y ==> y rem p = y ==> (--y rem p = y rem p)`), hyp8;
                    y rem
                    &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
                    y [first] by ASM_SIMP_TAC [INT_REM_LT], case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                    --y rem
                    &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
                    y rem
                    &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151
                    ==> false [second]
                    proof
                      ~(&6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 divides
                        y) [sufficient20] by (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE)) THEN ASM_INT_ARITH_TAC), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                      (coprime
                       (&2,
                        &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
                       ==> &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 divides
                           y)
                      ==> false [sufficient19] by REWRITE_TAC [GSYM num_coprime; ARITH; COPRIME_2], sufficient20;
                      ~(&6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 divides
                        &2 * y) [sufficient18] by DISCH_THEN
                        ((o) MP_TAC
                           (MATCH_MP
                              (INTEGER_RULE
                                 `p divides (a * b:int) ==> coprime(a,p) ==> p divides b`))), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient19;
                    qed by REWRITE_TAC
                      [INT_REM_EQ;
                      INTEGER_RULE `(--y:int == y) (mod p) <=> p divides (&2 * y)`], sufficient18;
                    (y rem
                     &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
                     y
                     ==> --y rem
                         &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 =
                         y rem
                         &6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
                    ==> false [sufficient17] by ANTS_TAC, case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first, second;
                  qed by MATCH_MP_TAC, sufficient17, fact;
                end;
              qed by STRIP_TAC, case_hyp2, sufficient16;
            end;
            ~((((&6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 :int) =
                &0 \/
                &0 <= x /\
                x <
                (&6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 :int)) /\
               ((&6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 :int) =
                &0 \/
                &0 <= y /\
                y <
                (&6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 :int)) /\
               y pow 2 rem
               (&6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 :int) =
               (x pow 3 + -- &3 * x + &b_521) rem
               (&6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 :int)) /\
              --y rem
              (&6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 :int) =
              y) [sufficient10] by CONV_TAC INT_REDUCE_CONV, sufficient11;
            ~(((&p_521 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_521) /\
               (&p_521 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_521) /\
               y pow 2 rem &p_521 = (x pow 3 + -- &3 * x + &b_521) rem &p_521) /\
              x,--y rem &p_521 = x,y) [sufficient9] by REWRITE_TAC [p_521; PAIR_EQ], sufficient10;
            ~(((&p_521 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_521) /\
               (&p_521 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_521) /\
               y pow 2 rem &p_521 =
               (x pow 3 rem &p_521 +
                ((-- &3 rem &p_521 * x) rem &p_521 + &b_521) rem &p_521) rem
               &p_521) /\
              x,--y rem &p_521 = x,y) [sufficient8] by CONV_TAC INT_REM_DOWN_CONV, sufficient9;
            ~((x IN ring_carrier (integer_mod_ring p_521) /\
               y IN ring_carrier (integer_mod_ring p_521) /\
               ring_pow (integer_mod_ring p_521) y 2 =
               ring_add (integer_mod_ring p_521)
               (ring_pow (integer_mod_ring p_521) x 3)
               (ring_add (integer_mod_ring p_521)
                (ring_mul (integer_mod_ring p_521)
                 (ring_neg (integer_mod_ring p_521) (&3))
                x)
               (&b_521))) /\
              x,ring_neg (integer_mod_ring p_521) y = x,y) [sufficient7] by REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES], sufficient8;
          qed by REWRITE_TAC [option_INJ], sufficient7;
        end;
        forall p1 p2.
            ~((p1 IN ring_carrier (integer_mod_ring p_521) /\
               p2 IN ring_carrier (integer_mod_ring p_521) /\
               ring_pow (integer_mod_ring p_521) p2 2 =
               ring_add (integer_mod_ring p_521)
               (ring_pow (integer_mod_ring p_521) p1 3)
               (ring_add (integer_mod_ring p_521)
                (ring_mul (integer_mod_ring p_521)
                 (ring_neg (integer_mod_ring p_521) (&3))
                p1)
               (&b_521))) /\
              SOME (p1,ring_neg (integer_mod_ring p_521) p2) = SOME (p1,p2)) [sufficient5] by MAP_EVERY X_GEN_TAC [`x:int`; `y:int`], sufficient6;
        forall p1 p2.
            weierstrass_curve
            (integer_mod_ring p_521,
             ring_neg (integer_mod_ring p_521) (&3),
             &b_521)
            (SOME (p1,p2)) /\
            weierstrass_neg
            (integer_mod_ring p_521,
             ring_neg (integer_mod_ring p_521) (&3),
             &b_521)
            (SOME (p1,p2)) =
            SOME (p1,p2)
            ==> SOME (p1,p2) = NONE [sufficient4] by REWRITE_TAC [weierstrass_curve; weierstrass_neg; option_DISTINCT], sufficient5;
      qed by REWRITE_TAC [FORALL_OPTION_THM; IN; FORALL_PAIR_THM], sufficient4;
    end;
    CARD (group_carrier p521_group) < 3 * n_521 /\
    (forall x.
         x IN group_carrier p521_group /\ group_inv p521_group x = x
         ==> x = group_id p521_group) [sufficient2] by REWRITE_TAC [P521_GROUP], sufficient3;
  qed by REWRITE_TAC
    [GENERATOR_IN_GROUP_CARRIER_521;
    GROUP_ELEMENT_ORDER_G521;
    FINITE_GROUP_CARRIER_P521], sufficient2;
qed by MATCH_MP_TAC GROUP_ADHOC_ORDER_UNIQUE_LEMMA, sufficient;
|miz}));;

let P521_GROUP_ORDER = Miz3_inline.prove
 (`CARD(group_carrier p521_group) = n_521`,
  ("@binding:EC/nistp521.ml:173:4:P521_GROUP_ORDER:0", {miz|CARD (group_carrier p521_group) = n_521 by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] SIZE_P521_GROUP];
|miz}));;

let P521_GROUP_ELEMENT_ORDER = Miz3_inline.prove
 (`!P. P IN group_carrier p521_group
       ==> group_element_order p521_group P =
           if P = group_id p521_group then 1 else n_521`,
  ("@binding:EC/nistp521.ml:177:4:P521_GROUP_ELEMENT_ORDER:0", {miz|forall P.
    P IN group_carrier p521_group
    ==> group_element_order p521_group P =
        (if P = group_id p521_group then 1 else n_521) by MESON_TAC [SIZE_P521_GROUP; HAS_SIZE; GROUP_ELEMENT_ORDER_PRIME; PRIME_N521];
|miz}));;

let GENERATED_P521_GROUP = Miz3_inline.prove
 (`subgroup_generated p521_group {G_521} = p521_group`,
  ("@binding:EC/nistp521.ml:183:4:GENERATED_P521_GROUP:0", {miz|subgroup_generated p521_group {G_521} = p521_group
proof
  group_element_order p521_group G_521 = CARD (group_carrier p521_group) [sufficient] by REWRITE_TAC
    [GROUP_ELEMENT_ORDER_G521; REWRITE_RULE [HAS_SIZE] SIZE_P521_GROUP];
qed by SIMP_TAC
  [SUBGROUP_GENERATED_ELEMENT_ORDER;
  GENERATOR_IN_GROUP_CARRIER_521;
  FINITE_GROUP_CARRIER_P521], sufficient;
|miz}));;

let CYCLIC_P521_GROUP = Miz3_inline.prove
 (`cyclic_group p521_group`,
  ("@binding:EC/nistp521.ml:191:4:CYCLIC_P521_GROUP:0", {miz|cyclic_group p521_group by MESON_TAC [CYCLIC_GROUP_ALT; GENERATED_P521_GROUP];
|miz}));;

let ABELIAN_P521_GROUP = Miz3_inline.prove
 (`abelian_group p521_group`,
  ("@binding:EC/nistp521.ml:195:4:ABELIAN_P521_GROUP:0", {miz|abelian_group p521_group by MESON_TAC [CYCLIC_P521_GROUP; CYCLIC_IMP_ABELIAN_GROUP];
|miz}));;

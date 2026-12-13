(* ========================================================================= *)
(* The NIST-recommended elliptic curve P-384, aka secp384r1.                 *)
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

let p_384 = new_definition `p_384 = 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319`;;
let n_384 = new_definition `n_384 = 39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643`;;
let SEED_384 = new_definition `SEED_384 = 0xa335926aa319a27a1d00896a6773a4827acdac73`;;
let c_384 = new_definition `c_384 = 0x79d1e655f868f02fff48dcdee14151ddb80643c1406d0ca10dfe6fc52009540a495e8042ea5f744f6e184667cc722483`;;
let b_384 = new_definition `b_384 = 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef`;;
let G_384 = new_definition `G_384 = SOME(&0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7:int,&0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f:int)`;;

let nistp384 = define
 `nistp384 =
    (integer_mod_ring p_384,
     ring_neg (integer_mod_ring p_384) (&3),
     &b_384:int)`;;

(* ------------------------------------------------------------------------- *)
(* Primality of the field characteristic and group order.                    *)
(* ------------------------------------------------------------------------- *)


let P_384 = Miz3_inline.prove
 (`p_384 = 2 EXP 384 - 2 EXP 128 - 2 EXP 96 + 2 EXP 32 - 1`,
  ("@binding:EC/nistp384.ml:36:4:P_384:0", {miz|p_384 = 2 EXP 384 - 2 EXP 128 - 2 EXP 96 + 2 EXP 32 - 1 by (REWRITE_TAC [p_384] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let PRIME_P384 = time Miz3_inline.prove
 (`prime p_384`,
  ("@binding:EC/nistp384.ml:40:4:PRIME_P384:0", {miz|prime p_384
proof
  prime
  39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 [sufficient] by (o) CONV_TAC PRIME_RULE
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
    "41";
    "43";
    "47";
    "59";
    "61";
    "67";
    "73";
    "79";
    "97";
    "131";
    "139";
    "157";
    "181";
    "211";
    "233";
    "263";
    "271";
    "293";
    "599";
    "661";
    "881";
    "937";
    "1033";
    "1373";
    "1579";
    "2213";
    "3253";
    "3517";
    "6317";
    "8389";
    "21407";
    "38557";
    "312289";
    "336757";
    "363557";
    "568151";
    "6051631";
    "105957871";
    "246608641";
    "513928823";
    "532247449";
    "2862218959";
    "53448597593";
    "807145746439";
    "44925942675193";
    "1357291859799823621";
    "529709925838459440593";
    "35581458644053887931343";
    "23964610537191310276190549303";
    "862725979338887169942859774909";
    "20705423504133292078628634597817";
    "413244619895455989650825325680172591660047";
    "12397338596863679689524759770405177749801411";
    "19173790298027098165721053155794528970226934547887232785722672956982046098136719667167519737147526097"];
qed by REWRITE_TAC [p_384], sufficient;
|miz}));;

let PRIME_N384 = time Miz3_inline.prove
 (`prime n_384`,
  ("@binding:EC/nistp384.ml:58:4:PRIME_N384:0", {miz|prime n_384
proof
  prime
  39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643 [sufficient] by (o) CONV_TAC PRIME_RULE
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
    "73";
    "79";
    "89";
    "97";
    "107";
    "113";
    "149";
    "151";
    "163";
    "173";
    "179";
    "181";
    "233";
    "251";
    "311";
    "347";
    "421";
    "491";
    "653";
    "659";
    "881";
    "1087";
    "1117";
    "1553";
    "3739";
    "4349";
    "8699";
    "16979";
    "34429";
    "37447";
    "64901";
    "248431";
    "330563";
    "455737";
    "1276987";
    "8463023";
    "9863677";
    "154950581";
    "272109983";
    "290064143";
    "228572385721";
    "1436833069313";
    "23314383343543";
    "37344768852931";
    "55942463741690639";
    "426632512014427833817";
    "120699720968197491947347";
    "1124679999981664229965379347";
    "1495199339761412565498084319";
    "17942392077136950785977011829";
    "1059392654943455286185473617842338478315215895509773412096307";
    "3055465788140352002733946906144561090641249606160407884365391979704929268480326390471"];
qed by REWRITE_TAC [n_384], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic sanity check on the (otherwise unused) c parameter.                 *)
(* ------------------------------------------------------------------------- *)

let SANITY_CHECK_384 = Miz3_inline.prove
 (`(&b_384 pow 2 * &c_384:int == -- &27) (mod &p_384)`,
  ("@binding:EC/nistp384.ml:79:4:SANITY_CHECK_384:0", {miz|(&b_384 pow 2 * &c_384 == -- (&27 :int)) (mod &p_384)
proof
  ((&27580193559959705877849011840389048093056905856361568521428707301988689241309860865136260764883745107765439761230575 :int) pow
   2 *
   &18749801867098873471821070971353888788690339003065439021780101954060871745882341382251168574711376101826101037376643 ==
   -- &27)
  (mod &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319) [sufficient] by (REWRITE_TAC [GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV);
qed by REWRITE_TAC [G_384; p_384; b_384; c_384], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group and proof of its key properties.            *)
(* ------------------------------------------------------------------------- *)

let p384_group = define
 `p384_group =
   weierstrass_group
    (integer_mod_ring p_384,
     ring_neg (integer_mod_ring p_384) (&3),
     &b_384)`;;

let P384_GROUP = Miz3_inline.prove
 (`group_carrier p384_group =
     weierstrass_curve
      (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384) /\
   group_id p384_group =
     NONE /\
   group_inv p384_group =
     weierstrass_neg
      (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384) /\
   group_mul p384_group =
     weierstrass_add
      (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384)`,
  ("@binding:EC/nistp384.ml:95:4:P384_GROUP:0", {miz|group_carrier p384_group =
weierstrass_curve
(integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384) /\
group_id p384_group = NONE /\
group_inv p384_group =
weierstrass_neg
(integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384) /\
group_mul p384_group =
weierstrass_add
(integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384)
proof
  ~(39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
    2) /\
  ~(39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
    3) /\
  ring_neg
  (integer_mod_ring
  39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319)
  (&3) IN
  ring_carrier
  (integer_mod_ring
  39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319) /\
  &27580193559959705877849011840389048093056905856361568521428707301988689241309860865136260764883745107765439761230575 IN
  ring_carrier
  (integer_mod_ring
  39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319) /\
  ~(ring_add
    (integer_mod_ring
    39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319)
    (ring_mul
     (integer_mod_ring
     39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319)
     (ring_of_num
      (integer_mod_ring
      39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319)
     4)
    (ring_pow
     (integer_mod_ring
     39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319)
     (ring_neg
      (integer_mod_ring
      39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319)
     (&3))
    3))
    (ring_mul
     (integer_mod_ring
     39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319)
     (ring_of_num
      (integer_mod_ring
      39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319)
     27)
    (ring_pow
     (integer_mod_ring
     39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319)
     (&27580193559959705877849011840389048093056905856361568521428707301988689241309860865136260764883745107765439761230575)
    2)) =
    ring_0
    (integer_mod_ring
    39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319)) [sufficient4] by (SIMP_TAC [INTEGER_MOD_RING_CLAUSES; ARITH; IN_ELIM_THM] THEN CONV_TAC INT_REDUCE_CONV);
  ~(p_384 = 2) /\
  ~(p_384 = 3) /\
  ring_neg (integer_mod_ring p_384) (&3) IN
  ring_carrier (integer_mod_ring p_384) /\
  &b_384 IN ring_carrier (integer_mod_ring p_384) /\
  weierstrass_nonsingular
  (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384) [sufficient3] by REWRITE_TAC [p_384; b_384; weierstrass_nonsingular], sufficient4;
  field (integer_mod_ring p_384) /\
  ~(ring_char (integer_mod_ring p_384) = 2) /\
  ~(ring_char (integer_mod_ring p_384) = 3) /\
  ring_neg (integer_mod_ring p_384) (&3) IN
  ring_carrier (integer_mod_ring p_384) /\
  &b_384 IN ring_carrier (integer_mod_ring p_384) /\
  weierstrass_nonsingular
  (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384) [sufficient2] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_P384], sufficient3;
  group_carrier
  (weierstrass_group
  (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384)) =
  weierstrass_curve
  (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384) /\
  group_id
  (weierstrass_group
  (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384)) =
  NONE /\
  group_inv
  (weierstrass_group
  (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384)) =
  weierstrass_neg
  (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384) /\
  group_mul
  (weierstrass_group
  (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384)) =
  weierstrass_add
  (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384) [sufficient] by MATCH_MP_TAC WEIERSTRASS_GROUP, sufficient2;
qed by REWRITE_TAC [p384_group], sufficient;
|miz}));;

add_ecgroup [p_384; b_384] P384_GROUP;;

let NO_ROOTS_P384 = Miz3_inline.prove
 (`!x:int. ~((x pow 3 - &3 * x + &b_384 == &0) (mod &p_384))`,
  ("@binding:EC/nistp384.ml:116:4:NO_ROOTS_P384:0", {miz|!x:int. ~((x pow 3 - &3 * x + &b_384 == &0) (mod &p_384)) by exec_tactic "EXCLUDE_MODULAR_CUBIC_ROOTS_TAC PRIME_P384 [p_384;b_384]";
|miz}));;

let GENERATOR_IN_GROUP_CARRIER_384 = Miz3_inline.prove
 (`G_384 IN group_carrier p384_group`,
  ("@binding:EC/nistp384.ml:120:4:GENERATOR_IN_GROUP_CARRIER_384:0", {miz|G_384 IN group_carrier p384_group by (REWRITE_TAC [G_384] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_G384 = Miz3_inline.prove
 (`group_element_order p384_group G_384 = n_384`,
  ("@binding:EC/nistp384.ml:124:4:GROUP_ELEMENT_ORDER_G384:0", {miz|group_element_order p384_group G_384 = n_384 by exec_tactic "SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME; GENERATOR_IN_GROUP_CARRIER_384;\n           PRIME_N384] THEN\n  REWRITE_TAC[G_384; el 1 (CONJUNCTS P384_GROUP); option_DISTINCT] THEN\n  REWRITE_TAC[n_384] THEN CONV_TAC(LAND_CONV ECGROUP_POW_CONV) THEN\n  REFL_TAC";
|miz}));;

let FINITE_GROUP_CARRIER_P384 = Miz3_inline.prove
 (`FINITE(group_carrier p384_group)`,
  ("@binding:EC/nistp384.ml:132:4:FINITE_GROUP_CARRIER_P384:0", {miz|FINITE (group_carrier p384_group)
proof
  ~(p_384 = 0) [sufficient3] by (REWRITE_TAC [p_384] THEN CONV_TAC NUM_REDUCE_CONV);
  field (integer_mod_ring p_384) /\
  FINITE (ring_carrier (integer_mod_ring p_384)) [sufficient2] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING; PRIME_P384], sufficient3;
  FINITE
  (weierstrass_curve
  (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384)) [sufficient] by MATCH_MP_TAC FINITE_WEIERSTRASS_CURVE, sufficient2;
qed by REWRITE_TAC [P384_GROUP], sufficient;
|miz}));;

let SIZE_P384_GROUP = Miz3_inline.prove
 (`group_carrier p384_group HAS_SIZE n_384`,
  ("@binding:EC/nistp384.ml:138:4:SIZE_P384_GROUP:0", {miz|group_carrier p384_group HAS_SIZE n_384
proof
  exists a.
      FINITE (group_carrier p384_group) /\
      CARD (group_carrier p384_group) < 3 * n_384 /\
      (forall x.
           x IN group_carrier p384_group /\ group_inv p384_group x = x
           ==> x = group_id p384_group) /\
      a IN group_carrier p384_group /\
      group_element_order p384_group a = n_384 [sufficient]
  proof
    take G_384;
    CARD
    (weierstrass_curve
    (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384)) <
    3 * n_384 /\
    (forall x.
         x IN
         weierstrass_curve
         (integer_mod_ring p_384,
          ring_neg (integer_mod_ring p_384) (&3),
          &b_384) /\
         weierstrass_neg
         (integer_mod_ring p_384,
          ring_neg (integer_mod_ring p_384) (&3),
          &b_384)
         x =
         x
         ==> x = NONE) [sufficient3]
    proof
      thus CARD
      (weierstrass_curve
      (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384)) <
      3 * n_384
      proof
        ~(p_384 = 0) [first2] by (REWRITE_TAC [p_384] THEN CONV_TAC NUM_REDUCE_CONV);
        CARD
        (weierstrass_curve
        (integer_mod_ring p_384,ring_neg (integer_mod_ring p_384) (&3),&b_384)) <=
        2 * CARD (ring_carrier (integer_mod_ring p_384)) + 1
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_384,
             ring_neg (integer_mod_ring p_384) (&3),
             &b_384)) <
            3 * n_384 [second2]
        proof
          78804012392788958424558080200287227610159478540930893335896586808491443542993740658094532176517876003723213946224639 <
          3 * n_384 [sufficient25] by (REWRITE_TAC [n_384] THEN CONV_TAC NUM_REDUCE_CONV);
          2 * CARD (ring_carrier (integer_mod_ring p_384)) + 1 < 3 * n_384 [sufficient24] by SIMP_TAC [CARD_INTEGER_MOD_RING; p_384; ARITH], sufficient25;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] LET_TRANS), sufficient24;
        (~(p_384 = 0)
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_384,
              ring_neg (integer_mod_ring p_384) (&3),
              &b_384)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_384)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_384,
             ring_neg (integer_mod_ring p_384) (&3),
             &b_384)) <
            3 * n_384 [sufficient23] by ANTS_TAC, first2, second2;
        (prime p_384 /\ ~(p_384 = 0)
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_384,
              ring_neg (integer_mod_ring p_384) (&3),
              &b_384)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_384)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_384,
             ring_neg (integer_mod_ring p_384) (&3),
             &b_384)) <
            3 * n_384 [sufficient22] by REWRITE_TAC [PRIME_P384], sufficient23;
        (field (integer_mod_ring p_384) /\
         FINITE (ring_carrier (integer_mod_ring p_384))
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_384,
              ring_neg (integer_mod_ring p_384) (&3),
              &b_384)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_384)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_384,
             ring_neg (integer_mod_ring p_384) (&3),
             &b_384)) <
            3 * n_384 [sufficient21] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING], sufficient22;
      qed by W
        ((o)
           ((o)
              ((o) MP_TAC
                 (PART_MATCH ((o) lhand rand) CARD_BOUND_WEIERSTRASS_CURVE)) lhand)
           snd), sufficient21;
      thus forall x.
          x IN
          weierstrass_curve
          (integer_mod_ring p_384,
           ring_neg (integer_mod_ring p_384) (&3),
           &b_384) /\
          weierstrass_neg
          (integer_mod_ring p_384,
           ring_neg (integer_mod_ring p_384) (&3),
           &b_384)
          x =
          x
          ==> x = NONE
      proof
        now [sufficient6]
          let x y be int;
          thus ~((x IN ring_carrier (integer_mod_ring p_384) /\
             y IN ring_carrier (integer_mod_ring p_384) /\
             ring_pow (integer_mod_ring p_384) y 2 =
             ring_add (integer_mod_ring p_384)
             (ring_pow (integer_mod_ring p_384) x 3)
             (ring_add (integer_mod_ring p_384)
              (ring_mul (integer_mod_ring p_384)
               (ring_neg (integer_mod_ring p_384) (&3))
              x)
             (&b_384))) /\
            SOME (x,ring_neg (integer_mod_ring p_384) y) = SOME (x,y))
          proof
            ~(((&0 <= x /\
                x <
                &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319) /\
               (&0 <= y /\
                y <
                &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319) /\
               y pow 2 rem
               &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
               (x pow 3 + -- &3 * x + &b_384) rem
               &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319) /\
              --y rem
              &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
              y) [sufficient11]
            proof
              cases;
              suppose y = &0 [case_hyp];
                now [sufficient14]
                  assume &0 <= x [hyp];
                  assume x <
                  &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 [hyp2];
                  thus (x pow 3 + -- &3 * x + &b_384) rem
                  &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
                  &0
                  ==> false
                  proof
                    ~(x pow 3 - &3 * x + &b_384 == &0) (mod &p_384)
                    ==> (x pow 3 + -- &3 * x + &b_384) rem
                        &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
                        &0
                    ==> false [sufficient15] by REWRITE_TAC [INT_ARITH `y - &3 * x + b:int = y + (-- &3) * x + b`; GSYM INT_REM_EQ; p_384; INT_REM_ZERO];
                  qed by MP_TAC (SPEC `x:int` NO_ROOTS_P384), case_hyp, hyp, hyp2, sufficient15;
                end;
                ~((&0 <= x /\
                   x <
                   &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319) /\
                  &0 =
                  (x pow 3 + -- &3 * x + &b_384) rem
                  &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319) [sufficient13] by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ((o) MP_TAC SYM)), case_hyp, sufficient14;
                ~((((&0 :int) <= x /\
                    x <
                    &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319) /\
                   ((&0 :int) <= (&0 :int) /\
                    (&0 :int) <
                    &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319) /\
                   (&0 :int) pow 2 rem
                   &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
                   (x pow 3 + -- &3 * x + &b_384) rem
                   &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319) /\
                  -- (&0 :int) rem
                  &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
                  (&0 :int)) [sufficient12] by CONV_TAC INT_REDUCE_CONV, case_hyp, sufficient13;
              qed by ASM_REWRITE_TAC [], case_hyp, sufficient12;
              suppose ~(y = &0) [case_hyp2];
                now [sufficient16]
                  assume &0 <= x [hyp3];
                  assume x <
                  &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 [hyp4];
                  assume &0 <= y [hyp5];
                  assume y <
                  &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 [hyp6];
                  assume y pow 2 rem
                  &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
                  (x pow 3 + -- &3 * x + &b_384) rem
                  &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 [hyp7];
                  assume --y rem
                  &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
                  y [hyp8];
                  thus false
                  proof
                    y rem
                    &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
                    y
                    ==> --y rem
                        &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
                        y rem
                        &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 [fact] by MATCH_MP
                      (INT_ARITH
                         `--y rem p = y ==> y rem p = y ==> (--y rem p = y rem p)`), hyp8;
                    y rem
                    &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
                    y [first] by ASM_SIMP_TAC [INT_REM_LT], case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                    --y rem
                    &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
                    y rem
                    &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319
                    ==> false [second]
                    proof
                      ~(&39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 divides
                        y) [sufficient20] by (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE)) THEN ASM_INT_ARITH_TAC), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                      (coprime
                       (&2,
                        &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319)
                       ==> &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 divides
                           y)
                      ==> false [sufficient19] by REWRITE_TAC [GSYM num_coprime; ARITH; COPRIME_2], sufficient20;
                      ~(&39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 divides
                        &2 * y) [sufficient18] by DISCH_THEN
                        ((o) MP_TAC
                           (MATCH_MP
                              (INTEGER_RULE
                                 `p divides (a * b:int) ==> coprime(a,p) ==> p divides b`))), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient19;
                    qed by REWRITE_TAC
                      [INT_REM_EQ;
                      INTEGER_RULE `(--y:int == y) (mod p) <=> p divides (&2 * y)`], sufficient18;
                    (y rem
                     &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
                     y
                     ==> --y rem
                         &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 =
                         y rem
                         &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319)
                    ==> false [sufficient17] by ANTS_TAC, case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first, second;
                  qed by MATCH_MP_TAC, sufficient17, fact;
                end;
              qed by STRIP_TAC, case_hyp2, sufficient16;
            end;
            ~((((&39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 :int) =
                &0 \/
                &0 <= x /\
                x <
                (&39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 :int)) /\
               ((&39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 :int) =
                &0 \/
                &0 <= y /\
                y <
                (&39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 :int)) /\
               y pow 2 rem
               (&39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 :int) =
               (x pow 3 + -- &3 * x + &b_384) rem
               (&39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 :int)) /\
              --y rem
              (&39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 :int) =
              y) [sufficient10] by CONV_TAC INT_REDUCE_CONV, sufficient11;
            ~(((&p_384 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_384) /\
               (&p_384 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_384) /\
               y pow 2 rem &p_384 = (x pow 3 + -- &3 * x + &b_384) rem &p_384) /\
              x,--y rem &p_384 = x,y) [sufficient9] by REWRITE_TAC [p_384; PAIR_EQ], sufficient10;
            ~(((&p_384 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_384) /\
               (&p_384 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_384) /\
               y pow 2 rem &p_384 =
               (x pow 3 rem &p_384 +
                ((-- &3 rem &p_384 * x) rem &p_384 + &b_384) rem &p_384) rem
               &p_384) /\
              x,--y rem &p_384 = x,y) [sufficient8] by CONV_TAC INT_REM_DOWN_CONV, sufficient9;
            ~((x IN ring_carrier (integer_mod_ring p_384) /\
               y IN ring_carrier (integer_mod_ring p_384) /\
               ring_pow (integer_mod_ring p_384) y 2 =
               ring_add (integer_mod_ring p_384)
               (ring_pow (integer_mod_ring p_384) x 3)
               (ring_add (integer_mod_ring p_384)
                (ring_mul (integer_mod_ring p_384)
                 (ring_neg (integer_mod_ring p_384) (&3))
                x)
               (&b_384))) /\
              x,ring_neg (integer_mod_ring p_384) y = x,y) [sufficient7] by REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES], sufficient8;
          qed by REWRITE_TAC [option_INJ], sufficient7;
        end;
        forall p1 p2.
            ~((p1 IN ring_carrier (integer_mod_ring p_384) /\
               p2 IN ring_carrier (integer_mod_ring p_384) /\
               ring_pow (integer_mod_ring p_384) p2 2 =
               ring_add (integer_mod_ring p_384)
               (ring_pow (integer_mod_ring p_384) p1 3)
               (ring_add (integer_mod_ring p_384)
                (ring_mul (integer_mod_ring p_384)
                 (ring_neg (integer_mod_ring p_384) (&3))
                p1)
               (&b_384))) /\
              SOME (p1,ring_neg (integer_mod_ring p_384) p2) = SOME (p1,p2)) [sufficient5] by MAP_EVERY X_GEN_TAC [`x:int`; `y:int`], sufficient6;
        forall p1 p2.
            weierstrass_curve
            (integer_mod_ring p_384,
             ring_neg (integer_mod_ring p_384) (&3),
             &b_384)
            (SOME (p1,p2)) /\
            weierstrass_neg
            (integer_mod_ring p_384,
             ring_neg (integer_mod_ring p_384) (&3),
             &b_384)
            (SOME (p1,p2)) =
            SOME (p1,p2)
            ==> SOME (p1,p2) = NONE [sufficient4] by REWRITE_TAC [weierstrass_curve; weierstrass_neg; option_DISTINCT], sufficient5;
      qed by REWRITE_TAC [FORALL_OPTION_THM; IN; FORALL_PAIR_THM], sufficient4;
    end;
    CARD (group_carrier p384_group) < 3 * n_384 /\
    (forall x.
         x IN group_carrier p384_group /\ group_inv p384_group x = x
         ==> x = group_id p384_group) [sufficient2] by REWRITE_TAC [P384_GROUP], sufficient3;
  qed by REWRITE_TAC
    [GENERATOR_IN_GROUP_CARRIER_384;
    GROUP_ELEMENT_ORDER_G384;
    FINITE_GROUP_CARRIER_P384], sufficient2;
qed by MATCH_MP_TAC GROUP_ADHOC_ORDER_UNIQUE_LEMMA, sufficient;
|miz}));;

let P384_GROUP_ORDER = Miz3_inline.prove
 (`CARD(group_carrier p384_group) = n_384`,
  ("@binding:EC/nistp384.ml:175:4:P384_GROUP_ORDER:0", {miz|CARD (group_carrier p384_group) = n_384 by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] SIZE_P384_GROUP];
|miz}));;

let P384_GROUP_ELEMENT_ORDER = Miz3_inline.prove
 (`!P. P IN group_carrier p384_group
       ==> group_element_order p384_group P =
           if P = group_id p384_group then 1 else n_384`,
  ("@binding:EC/nistp384.ml:179:4:P384_GROUP_ELEMENT_ORDER:0", {miz|forall P.
    P IN group_carrier p384_group
    ==> group_element_order p384_group P =
        (if P = group_id p384_group then 1 else n_384) by MESON_TAC [SIZE_P384_GROUP; HAS_SIZE; GROUP_ELEMENT_ORDER_PRIME; PRIME_N384];
|miz}));;

let GENERATED_P384_GROUP = Miz3_inline.prove
 (`subgroup_generated p384_group {G_384} = p384_group`,
  ("@binding:EC/nistp384.ml:185:4:GENERATED_P384_GROUP:0", {miz|subgroup_generated p384_group {G_384} = p384_group
proof
  group_element_order p384_group G_384 = CARD (group_carrier p384_group) [sufficient] by REWRITE_TAC
    [GROUP_ELEMENT_ORDER_G384; REWRITE_RULE [HAS_SIZE] SIZE_P384_GROUP];
qed by SIMP_TAC
  [SUBGROUP_GENERATED_ELEMENT_ORDER;
  GENERATOR_IN_GROUP_CARRIER_384;
  FINITE_GROUP_CARRIER_P384], sufficient;
|miz}));;

let CYCLIC_P384_GROUP = Miz3_inline.prove
 (`cyclic_group p384_group`,
  ("@binding:EC/nistp384.ml:193:4:CYCLIC_P384_GROUP:0", {miz|cyclic_group p384_group by MESON_TAC [CYCLIC_GROUP_ALT; GENERATED_P384_GROUP];
|miz}));;

let ABELIAN_P384_GROUP = Miz3_inline.prove
 (`abelian_group p384_group`,
  ("@binding:EC/nistp384.ml:197:4:ABELIAN_P384_GROUP:0", {miz|abelian_group p384_group by MESON_TAC [CYCLIC_P384_GROUP; CYCLIC_IMP_ABELIAN_GROUP];
|miz}));;

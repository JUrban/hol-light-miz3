(* ========================================================================= *)
(* The NIST-recommended elliptic curve P-224, aka secp224r1.                 *)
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

let p_224 = new_definition `p_224 = 26959946667150639794667015087019630673557916260026308143510066298881`;;
let n_224 = new_definition `n_224 = 26959946667150639794667015087019625940457807714424391721682722368061`;;
let SEED_224 = new_definition `SEED_224 = 0xbd71344799d5c7fcdc45b59fa3b9ab8f6a948bc5`;;
let c_224 = new_definition `c_224 = 0x5b056c7e11dd68f40469ee7f3c7a7d74f7d121116506d031218291fb`;;
let b_224 = new_definition `b_224 = 0xb4050a850c04b3abf54132565044b0b7d7bfd8ba270b39432355ffb4`;;
let G_224 = new_definition `G_224 = SOME(&0xb70e0cbd6bb4bf7f321390b94a03c1d356c21122343280d6115c1d21:int,&0xbd376388b5f723fb4c22dfe6cd4375a05a07476444d5819985007e34:int)`;;

(* ------------------------------------------------------------------------- *)
(* Primality of the field characteristic and group order.                    *)
(* ------------------------------------------------------------------------- *)

let P_224 = Miz3_inline.prove
 (`p_224 = 2 EXP 224 - 2 EXP 96 + 1`,
  ("@binding:EC/nistp224.ml:29:4:P_224:0", {miz|p_224 = 2 EXP 224 - 2 EXP 96 + 1 by (REWRITE_TAC [p_224] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let PRIME_P224 = time Miz3_inline.prove
 (`prime p_224`,
  ("@binding:EC/nistp224.ml:33:4:PRIME_P224:0", {miz|prime p_224
proof
  prime
  26959946667150639794667015087019630673557916260026308143510066298881 [sufficient] by (o) CONV_TAC PRIME_RULE
    ["2";
    "3";
    "5";
    "7";
    "11";
    "17";
    "23";
    "31";
    "43";
    "47";
    "173";
    "257";
    "347";
    "373";
    "641";
    "727";
    "16657";
    "17449";
    "65537";
    "166571";
    "274177";
    "2998279";
    "6700417";
    "67280421310721"];
qed by REWRITE_TAC [p_224], sufficient;
|miz}));;

let PRIME_N224 = time Miz3_inline.prove
 (`prime n_224`,
  ("@binding:EC/nistp224.ml:41:4:PRIME_N224:0", {miz|prime n_224
proof
  prime
  26959946667150639794667015087019625940457807714424391721682722368061 [sufficient] by (o) CONV_TAC PRIME_RULE
    ["2";
    "3";
    "5";
    "7";
    "11";
    "13";
    "17";
    "23";
    "29";
    "31";
    "37";
    "41";
    "43";
    "47";
    "61";
    "67";
    "89";
    "101";
    "127";
    "139";
    "173";
    "239";
    "269";
    "347";
    "349";
    "509";
    "631";
    "659";
    "1303";
    "1319";
    "2089";
    "2153";
    "2707";
    "3433";
    "10909";
    "20599";
    "30859";
    "85999";
    "87739";
    "145091";
    "166823";
    "11105363";
    "13928737";
    "821796863";
    "432621809776543";
    "136401162692544977256234449";
    "34646440928557194402992574983797";
    "375503554633724504423937478103159147573209";
    "50520606258875818707470860153287666700917696099933389351507"];
qed by REWRITE_TAC [n_224], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic sanity check on the (otherwise unused) c parameter.                 *)
(* ------------------------------------------------------------------------- *)

let SANITY_CHECK_224 = Miz3_inline.prove
 (`(&b_224 pow 2 * &c_224:int == -- &27) (mod &p_224)`,
  ("@binding:EC/nistp224.ml:58:4:SANITY_CHECK_224:0", {miz|(&b_224 pow 2 * &c_224 == -- (&27 :int)) (mod &p_224)
proof
  ((&18958286285566608000408668544493926415504680968679321075787234672564 :int) pow
   2 *
   &9585649763196999776159690989286240671136085803543320687376622326267 ==
   -- &27)
  (mod &26959946667150639794667015087019630673557916260026308143510066298881) [sufficient] by (REWRITE_TAC [GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV);
qed by REWRITE_TAC [G_224; p_224; b_224; c_224], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group and proof of its key properties.            *)
(* ------------------------------------------------------------------------- *)

let p224_group = define
 `p224_group =
   weierstrass_group
    (integer_mod_ring p_224,
     ring_neg (integer_mod_ring p_224) (&3),
     &b_224)`;;

let P224_GROUP = Miz3_inline.prove
 (`group_carrier p224_group =
     weierstrass_curve
      (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224) /\
   group_id p224_group =
     NONE /\
   group_inv p224_group =
     weierstrass_neg
      (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224) /\
   group_mul p224_group =
     weierstrass_add
      (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224)`,
  ("@binding:EC/nistp224.ml:74:4:P224_GROUP:0", {miz|group_carrier p224_group =
weierstrass_curve
(integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224) /\
group_id p224_group = NONE /\
group_inv p224_group =
weierstrass_neg
(integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224) /\
group_mul p224_group =
weierstrass_add
(integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224)
proof
  ~(26959946667150639794667015087019630673557916260026308143510066298881 =
    2) /\
  ~(26959946667150639794667015087019630673557916260026308143510066298881 =
    3) /\
  ring_neg
  (integer_mod_ring
  26959946667150639794667015087019630673557916260026308143510066298881)
  (&3) IN
  ring_carrier
  (integer_mod_ring
  26959946667150639794667015087019630673557916260026308143510066298881) /\
  &18958286285566608000408668544493926415504680968679321075787234672564 IN
  ring_carrier
  (integer_mod_ring
  26959946667150639794667015087019630673557916260026308143510066298881) /\
  ~(ring_add
    (integer_mod_ring
    26959946667150639794667015087019630673557916260026308143510066298881)
    (ring_mul
     (integer_mod_ring
     26959946667150639794667015087019630673557916260026308143510066298881)
     (ring_of_num
      (integer_mod_ring
      26959946667150639794667015087019630673557916260026308143510066298881)
     4)
    (ring_pow
     (integer_mod_ring
     26959946667150639794667015087019630673557916260026308143510066298881)
     (ring_neg
      (integer_mod_ring
      26959946667150639794667015087019630673557916260026308143510066298881)
     (&3))
    3))
    (ring_mul
     (integer_mod_ring
     26959946667150639794667015087019630673557916260026308143510066298881)
     (ring_of_num
      (integer_mod_ring
      26959946667150639794667015087019630673557916260026308143510066298881)
     27)
    (ring_pow
     (integer_mod_ring
     26959946667150639794667015087019630673557916260026308143510066298881)
     (&18958286285566608000408668544493926415504680968679321075787234672564)
    2)) =
    ring_0
    (integer_mod_ring
    26959946667150639794667015087019630673557916260026308143510066298881)) [sufficient4] by (SIMP_TAC [INTEGER_MOD_RING_CLAUSES; ARITH; IN_ELIM_THM] THEN CONV_TAC INT_REDUCE_CONV);
  ~(p_224 = 2) /\
  ~(p_224 = 3) /\
  ring_neg (integer_mod_ring p_224) (&3) IN
  ring_carrier (integer_mod_ring p_224) /\
  &b_224 IN ring_carrier (integer_mod_ring p_224) /\
  weierstrass_nonsingular
  (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224) [sufficient3] by REWRITE_TAC [p_224; b_224; weierstrass_nonsingular], sufficient4;
  field (integer_mod_ring p_224) /\
  ~(ring_char (integer_mod_ring p_224) = 2) /\
  ~(ring_char (integer_mod_ring p_224) = 3) /\
  ring_neg (integer_mod_ring p_224) (&3) IN
  ring_carrier (integer_mod_ring p_224) /\
  &b_224 IN ring_carrier (integer_mod_ring p_224) /\
  weierstrass_nonsingular
  (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224) [sufficient2] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_P224], sufficient3;
  group_carrier
  (weierstrass_group
  (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224)) =
  weierstrass_curve
  (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224) /\
  group_id
  (weierstrass_group
  (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224)) =
  NONE /\
  group_inv
  (weierstrass_group
  (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224)) =
  weierstrass_neg
  (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224) /\
  group_mul
  (weierstrass_group
  (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224)) =
  weierstrass_add
  (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224) [sufficient] by MATCH_MP_TAC WEIERSTRASS_GROUP, sufficient2;
qed by REWRITE_TAC [p224_group], sufficient;
|miz}));;

add_ecgroup [p_224; b_224] P224_GROUP;;

let NO_ROOTS_P224 = Miz3_inline.prove
 (`!x:int. ~((x pow 3 - &3 * x + &b_224 == &0) (mod &p_224))`,
  ("@binding:EC/nistp224.ml:95:4:NO_ROOTS_P224:0", {miz|!(x:int).
    ~((int_add:int->int->int)
      ((int_sub:int->int->int) ((int_pow:int->num->int) (x:int) 3)
      ((int_mul:int->int->int) ((int_of_num:num->int)3) (x:int)))
      ((int_of_num:num->int)(b_224:num)) ==
      (int_of_num:num->int)0)
     ((int_mod:int->int->int->bool) ((int_of_num:num->int)(p_224:num))) [1] by EXCLUDE_MODULAR_CUBIC_ROOTS_TAC PRIME_P224 [p_224; b_224];
|miz}));;

let GENERATOR_IN_GROUP_CARRIER_224 = Miz3_inline.prove
 (`G_224 IN group_carrier p224_group`,
  ("@binding:EC/nistp224.ml:99:4:GENERATOR_IN_GROUP_CARRIER_224:0", {miz|G_224 IN group_carrier p224_group by (REWRITE_TAC [G_224] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_G224 = Miz3_inline.prove
 (`group_element_order p224_group G_224 = n_224`,
  ("@binding:EC/nistp224.ml:103:4:GROUP_ELEMENT_ORDER_G224:0", {miz|(group_element_order:((int#int)option)group->(int#int)option->num)
(p224_group:((int#int)option)group)
(G_224:(int#int)option) =
(n_224:num) [1]
proof
  (NONE:(int#int)option) = (NONE:(int#int)option) [2] by REFL_TAC;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p224_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)19277929113566293071110308034699488026831934219452440156649784352033,
   (int_of_num:num->int)19926808758034470970197974370888749184205991990603949537637343198772))
  26959946667150639794667015087019625940457807714424391721682722368061 =
  (NONE:(int#int)option) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV ECGROUP_POW_CONV)),2;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p224_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)19277929113566293071110308034699488026831934219452440156649784352033,
   (int_of_num:num->int)19926808758034470970197974370888749184205991990603949537637343198772))
  (n_224:num) =
  (NONE:(int#int)option) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [n_224]),3;
  ~((G_224:(int#int)option) =
    (group_id:((int#int)option)group->(int#int)option)
    (p224_group:((int#int)option)group)) /\
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p224_group:((int#int)option)group)
  (G_224:(int#int)option)
  (n_224:num) =
  (group_id:((int#int)option)group->(int#int)option)
  (p224_group:((int#int)option)group) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [G_224; el 1 (CONJUNCTS P224_GROUP); option_DISTINCT]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [GROUP_ELEMENT_ORDER_UNIQUE_PRIME;
  GENERATOR_IN_GROUP_CARRIER_224;
  PRIME_N224]),5;
|miz}));;

let FINITE_GROUP_CARRIER_P224 = Miz3_inline.prove
 (`FINITE(group_carrier p224_group)`,
  ("@binding:EC/nistp224.ml:111:4:FINITE_GROUP_CARRIER_P224:0", {miz|FINITE (group_carrier p224_group)
proof
  ~(p_224 = 0) [sufficient3] by (REWRITE_TAC [p_224] THEN CONV_TAC NUM_REDUCE_CONV);
  field (integer_mod_ring p_224) /\
  FINITE (ring_carrier (integer_mod_ring p_224)) [sufficient2] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING; PRIME_P224], sufficient3;
  FINITE
  (weierstrass_curve
  (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224)) [sufficient] by MATCH_MP_TAC FINITE_WEIERSTRASS_CURVE, sufficient2;
qed by REWRITE_TAC [P224_GROUP], sufficient;
|miz}));;

let SIZE_P224_GROUP = Miz3_inline.prove
 (`group_carrier p224_group HAS_SIZE n_224`,
  ("@binding:EC/nistp224.ml:117:4:SIZE_P224_GROUP:0", {miz|group_carrier p224_group HAS_SIZE n_224
proof
  exists a.
      FINITE (group_carrier p224_group) /\
      CARD (group_carrier p224_group) < 3 * n_224 /\
      (forall x.
           x IN group_carrier p224_group /\ group_inv p224_group x = x
           ==> x = group_id p224_group) /\
      a IN group_carrier p224_group /\
      group_element_order p224_group a = n_224 [sufficient]
  proof
    take G_224;
    CARD
    (weierstrass_curve
    (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224)) <
    3 * n_224 /\
    (forall x.
         x IN
         weierstrass_curve
         (integer_mod_ring p_224,
          ring_neg (integer_mod_ring p_224) (&3),
          &b_224) /\
         weierstrass_neg
         (integer_mod_ring p_224,
          ring_neg (integer_mod_ring p_224) (&3),
          &b_224)
         x =
         x
         ==> x = NONE) [sufficient3]
    proof
      thus CARD
      (weierstrass_curve
      (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224)) <
      3 * n_224
      proof
        ~(p_224 = 0) [first2] by (REWRITE_TAC [p_224] THEN CONV_TAC NUM_REDUCE_CONV);
        CARD
        (weierstrass_curve
        (integer_mod_ring p_224,ring_neg (integer_mod_ring p_224) (&3),&b_224)) <=
        2 * CARD (ring_carrier (integer_mod_ring p_224)) + 1
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_224,
             ring_neg (integer_mod_ring p_224) (&3),
             &b_224)) <
            3 * n_224 [second2]
        proof
          53919893334301279589334030174039261347115832520052616287020132597763 <
          3 * n_224 [sufficient25] by (REWRITE_TAC [n_224] THEN CONV_TAC NUM_REDUCE_CONV);
          2 * CARD (ring_carrier (integer_mod_ring p_224)) + 1 < 3 * n_224 [sufficient24] by SIMP_TAC [CARD_INTEGER_MOD_RING; p_224; ARITH], sufficient25;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] LET_TRANS), sufficient24;
        (~(p_224 = 0)
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_224,
              ring_neg (integer_mod_ring p_224) (&3),
              &b_224)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_224)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_224,
             ring_neg (integer_mod_ring p_224) (&3),
             &b_224)) <
            3 * n_224 [sufficient23] by ANTS_TAC, first2, second2;
        (prime p_224 /\ ~(p_224 = 0)
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_224,
              ring_neg (integer_mod_ring p_224) (&3),
              &b_224)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_224)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_224,
             ring_neg (integer_mod_ring p_224) (&3),
             &b_224)) <
            3 * n_224 [sufficient22] by REWRITE_TAC [PRIME_P224], sufficient23;
        (field (integer_mod_ring p_224) /\
         FINITE (ring_carrier (integer_mod_ring p_224))
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_224,
              ring_neg (integer_mod_ring p_224) (&3),
              &b_224)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_224)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_224,
             ring_neg (integer_mod_ring p_224) (&3),
             &b_224)) <
            3 * n_224 [sufficient21] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING], sufficient22;
      qed by W
        ((o)
           ((o)
              ((o) MP_TAC
                 (PART_MATCH ((o) lhand rand) CARD_BOUND_WEIERSTRASS_CURVE)) lhand)
           snd), sufficient21;
      thus forall x.
          x IN
          weierstrass_curve
          (integer_mod_ring p_224,
           ring_neg (integer_mod_ring p_224) (&3),
           &b_224) /\
          weierstrass_neg
          (integer_mod_ring p_224,
           ring_neg (integer_mod_ring p_224) (&3),
           &b_224)
          x =
          x
          ==> x = NONE
      proof
        now [sufficient6]
          let x y be int;
          thus ~((x IN ring_carrier (integer_mod_ring p_224) /\
             y IN ring_carrier (integer_mod_ring p_224) /\
             ring_pow (integer_mod_ring p_224) y 2 =
             ring_add (integer_mod_ring p_224)
             (ring_pow (integer_mod_ring p_224) x 3)
             (ring_add (integer_mod_ring p_224)
              (ring_mul (integer_mod_ring p_224)
               (ring_neg (integer_mod_ring p_224) (&3))
              x)
             (&b_224))) /\
            SOME (x,ring_neg (integer_mod_ring p_224) y) = SOME (x,y))
          proof
            ~(((&0 <= x /\
                x <
                &26959946667150639794667015087019630673557916260026308143510066298881) /\
               (&0 <= y /\
                y <
                &26959946667150639794667015087019630673557916260026308143510066298881) /\
               y pow 2 rem
               &26959946667150639794667015087019630673557916260026308143510066298881 =
               (x pow 3 + -- &3 * x + &b_224) rem
               &26959946667150639794667015087019630673557916260026308143510066298881) /\
              --y rem
              &26959946667150639794667015087019630673557916260026308143510066298881 =
              y) [sufficient11]
            proof
              cases;
              suppose y = &0 [case_hyp];
                now [sufficient14]
                  assume &0 <= x [hyp];
                  assume x <
                  &26959946667150639794667015087019630673557916260026308143510066298881 [hyp2];
                  thus (x pow 3 + -- &3 * x + &b_224) rem
                  &26959946667150639794667015087019630673557916260026308143510066298881 =
                  &0
                  ==> false
                  proof
                    ~(x pow 3 - &3 * x + &b_224 == &0) (mod &p_224)
                    ==> (x pow 3 + -- &3 * x + &b_224) rem
                        &26959946667150639794667015087019630673557916260026308143510066298881 =
                        &0
                    ==> false [sufficient15] by REWRITE_TAC [INT_ARITH `y - &3 * x + b:int = y + (-- &3) * x + b`; GSYM INT_REM_EQ; p_224; INT_REM_ZERO];
                  qed by MP_TAC (SPEC `x:int` NO_ROOTS_P224), case_hyp, hyp, hyp2, sufficient15;
                end;
                ~((&0 <= x /\
                   x <
                   &26959946667150639794667015087019630673557916260026308143510066298881) /\
                  &0 =
                  (x pow 3 + -- &3 * x + &b_224) rem
                  &26959946667150639794667015087019630673557916260026308143510066298881) [sufficient13] by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ((o) MP_TAC SYM)), case_hyp, sufficient14;
                ~((((&0 :int) <= x /\
                    x <
                    &26959946667150639794667015087019630673557916260026308143510066298881) /\
                   ((&0 :int) <= (&0 :int) /\
                    (&0 :int) <
                    &26959946667150639794667015087019630673557916260026308143510066298881) /\
                   (&0 :int) pow 2 rem
                   &26959946667150639794667015087019630673557916260026308143510066298881 =
                   (x pow 3 + -- &3 * x + &b_224) rem
                   &26959946667150639794667015087019630673557916260026308143510066298881) /\
                  -- (&0 :int) rem
                  &26959946667150639794667015087019630673557916260026308143510066298881 =
                  (&0 :int)) [sufficient12] by CONV_TAC INT_REDUCE_CONV, case_hyp, sufficient13;
              qed by ASM_REWRITE_TAC [], case_hyp, sufficient12;
              suppose ~(y = &0) [case_hyp2];
                now [sufficient16]
                  assume &0 <= x [hyp3];
                  assume x <
                  &26959946667150639794667015087019630673557916260026308143510066298881 [hyp4];
                  assume &0 <= y [hyp5];
                  assume y <
                  &26959946667150639794667015087019630673557916260026308143510066298881 [hyp6];
                  assume y pow 2 rem
                  &26959946667150639794667015087019630673557916260026308143510066298881 =
                  (x pow 3 + -- &3 * x + &b_224) rem
                  &26959946667150639794667015087019630673557916260026308143510066298881 [hyp7];
                  assume --y rem
                  &26959946667150639794667015087019630673557916260026308143510066298881 =
                  y [hyp8];
                  thus false
                  proof
                    y rem
                    &26959946667150639794667015087019630673557916260026308143510066298881 =
                    y
                    ==> --y rem
                        &26959946667150639794667015087019630673557916260026308143510066298881 =
                        y rem
                        &26959946667150639794667015087019630673557916260026308143510066298881 [fact] by MATCH_MP
                      (INT_ARITH
                         `--y rem p = y ==> y rem p = y ==> (--y rem p = y rem p)`), hyp8;
                    y rem
                    &26959946667150639794667015087019630673557916260026308143510066298881 =
                    y [first] by ASM_SIMP_TAC [INT_REM_LT], case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                    --y rem
                    &26959946667150639794667015087019630673557916260026308143510066298881 =
                    y rem
                    &26959946667150639794667015087019630673557916260026308143510066298881
                    ==> false [second]
                    proof
                      ~(&26959946667150639794667015087019630673557916260026308143510066298881 divides
                        y) [sufficient20] by (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE)) THEN ASM_INT_ARITH_TAC), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                      (coprime
                       (&2,
                        &26959946667150639794667015087019630673557916260026308143510066298881)
                       ==> &26959946667150639794667015087019630673557916260026308143510066298881 divides
                           y)
                      ==> false [sufficient19] by REWRITE_TAC [GSYM num_coprime; ARITH; COPRIME_2], sufficient20;
                      ~(&26959946667150639794667015087019630673557916260026308143510066298881 divides
                        &2 * y) [sufficient18] by DISCH_THEN
                        ((o) MP_TAC
                           (MATCH_MP
                              (INTEGER_RULE
                                 `p divides (a * b:int) ==> coprime(a,p) ==> p divides b`))), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient19;
                    qed by REWRITE_TAC
                      [INT_REM_EQ;
                      INTEGER_RULE `(--y:int == y) (mod p) <=> p divides (&2 * y)`], sufficient18;
                    (y rem
                     &26959946667150639794667015087019630673557916260026308143510066298881 =
                     y
                     ==> --y rem
                         &26959946667150639794667015087019630673557916260026308143510066298881 =
                         y rem
                         &26959946667150639794667015087019630673557916260026308143510066298881)
                    ==> false [sufficient17] by ANTS_TAC, case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first, second;
                  qed by MATCH_MP_TAC, sufficient17, fact;
                end;
              qed by STRIP_TAC, case_hyp2, sufficient16;
            end;
            ~((((&26959946667150639794667015087019630673557916260026308143510066298881 :int) =
                &0 \/
                &0 <= x /\
                x <
                (&26959946667150639794667015087019630673557916260026308143510066298881 :int)) /\
               ((&26959946667150639794667015087019630673557916260026308143510066298881 :int) =
                &0 \/
                &0 <= y /\
                y <
                (&26959946667150639794667015087019630673557916260026308143510066298881 :int)) /\
               y pow 2 rem
               (&26959946667150639794667015087019630673557916260026308143510066298881 :int) =
               (x pow 3 + -- &3 * x + &b_224) rem
               (&26959946667150639794667015087019630673557916260026308143510066298881 :int)) /\
              --y rem
              (&26959946667150639794667015087019630673557916260026308143510066298881 :int) =
              y) [sufficient10] by CONV_TAC INT_REDUCE_CONV, sufficient11;
            ~(((&p_224 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_224) /\
               (&p_224 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_224) /\
               y pow 2 rem &p_224 = (x pow 3 + -- &3 * x + &b_224) rem &p_224) /\
              x,--y rem &p_224 = x,y) [sufficient9] by REWRITE_TAC [p_224; PAIR_EQ], sufficient10;
            ~(((&p_224 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_224) /\
               (&p_224 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_224) /\
               y pow 2 rem &p_224 =
               (x pow 3 rem &p_224 +
                ((-- &3 rem &p_224 * x) rem &p_224 + &b_224) rem &p_224) rem
               &p_224) /\
              x,--y rem &p_224 = x,y) [sufficient8] by CONV_TAC INT_REM_DOWN_CONV, sufficient9;
            ~((x IN ring_carrier (integer_mod_ring p_224) /\
               y IN ring_carrier (integer_mod_ring p_224) /\
               ring_pow (integer_mod_ring p_224) y 2 =
               ring_add (integer_mod_ring p_224)
               (ring_pow (integer_mod_ring p_224) x 3)
               (ring_add (integer_mod_ring p_224)
                (ring_mul (integer_mod_ring p_224)
                 (ring_neg (integer_mod_ring p_224) (&3))
                x)
               (&b_224))) /\
              x,ring_neg (integer_mod_ring p_224) y = x,y) [sufficient7] by REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES], sufficient8;
          qed by REWRITE_TAC [option_INJ], sufficient7;
        end;
        forall p1 p2.
            ~((p1 IN ring_carrier (integer_mod_ring p_224) /\
               p2 IN ring_carrier (integer_mod_ring p_224) /\
               ring_pow (integer_mod_ring p_224) p2 2 =
               ring_add (integer_mod_ring p_224)
               (ring_pow (integer_mod_ring p_224) p1 3)
               (ring_add (integer_mod_ring p_224)
                (ring_mul (integer_mod_ring p_224)
                 (ring_neg (integer_mod_ring p_224) (&3))
                p1)
               (&b_224))) /\
              SOME (p1,ring_neg (integer_mod_ring p_224) p2) = SOME (p1,p2)) [sufficient5] by MAP_EVERY X_GEN_TAC [`x:int`; `y:int`], sufficient6;
        forall p1 p2.
            weierstrass_curve
            (integer_mod_ring p_224,
             ring_neg (integer_mod_ring p_224) (&3),
             &b_224)
            (SOME (p1,p2)) /\
            weierstrass_neg
            (integer_mod_ring p_224,
             ring_neg (integer_mod_ring p_224) (&3),
             &b_224)
            (SOME (p1,p2)) =
            SOME (p1,p2)
            ==> SOME (p1,p2) = NONE [sufficient4] by REWRITE_TAC [weierstrass_curve; weierstrass_neg; option_DISTINCT], sufficient5;
      qed by REWRITE_TAC [FORALL_OPTION_THM; IN; FORALL_PAIR_THM], sufficient4;
    end;
    CARD (group_carrier p224_group) < 3 * n_224 /\
    (forall x.
         x IN group_carrier p224_group /\ group_inv p224_group x = x
         ==> x = group_id p224_group) [sufficient2] by REWRITE_TAC [P224_GROUP], sufficient3;
  qed by REWRITE_TAC
    [GENERATOR_IN_GROUP_CARRIER_224;
    GROUP_ELEMENT_ORDER_G224;
    FINITE_GROUP_CARRIER_P224], sufficient2;
qed by MATCH_MP_TAC GROUP_ADHOC_ORDER_UNIQUE_LEMMA, sufficient;
|miz}));;

let P256_GROUP_ORDER = Miz3_inline.prove
 (`CARD(group_carrier p224_group) = n_224`,
  ("@binding:EC/nistp224.ml:154:4:P256_GROUP_ORDER:0", {miz|CARD (group_carrier p224_group) = n_224 by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] SIZE_P224_GROUP];
|miz}));;

let P224_GROUP_ELEMENT_ORDER = Miz3_inline.prove
 (`!P. P IN group_carrier p224_group
       ==> group_element_order p224_group P =
           if P = group_id p224_group then 1 else n_224`,
  ("@binding:EC/nistp224.ml:158:4:P224_GROUP_ELEMENT_ORDER:0", {miz|forall P.
    P IN group_carrier p224_group
    ==> group_element_order p224_group P =
        (if P = group_id p224_group then 1 else n_224) by MESON_TAC [SIZE_P224_GROUP; HAS_SIZE; GROUP_ELEMENT_ORDER_PRIME; PRIME_N224];
|miz}));;

let GENERATED_P224_GROUP = Miz3_inline.prove
 (`subgroup_generated p224_group {G_224} = p224_group`,
  ("@binding:EC/nistp224.ml:164:4:GENERATED_P224_GROUP:0", {miz|subgroup_generated p224_group {G_224} = p224_group
proof
  group_element_order p224_group G_224 = CARD (group_carrier p224_group) [sufficient] by REWRITE_TAC
    [GROUP_ELEMENT_ORDER_G224; REWRITE_RULE [HAS_SIZE] SIZE_P224_GROUP];
qed by SIMP_TAC
  [SUBGROUP_GENERATED_ELEMENT_ORDER;
  GENERATOR_IN_GROUP_CARRIER_224;
  FINITE_GROUP_CARRIER_P224], sufficient;
|miz}));;

let CYCLIC_P224_GROUP = Miz3_inline.prove
 (`cyclic_group p224_group`,
  ("@binding:EC/nistp224.ml:172:4:CYCLIC_P224_GROUP:0", {miz|cyclic_group p224_group by MESON_TAC [CYCLIC_GROUP_ALT; GENERATED_P224_GROUP];
|miz}));;

let ABELIAN_P224_GROUP = Miz3_inline.prove
 (`abelian_group p224_group`,
  ("@binding:EC/nistp224.ml:176:4:ABELIAN_P224_GROUP:0", {miz|abelian_group p224_group by MESON_TAC [CYCLIC_P224_GROUP; CYCLIC_IMP_ABELIAN_GROUP];
|miz}));;

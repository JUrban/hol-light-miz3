(* ========================================================================= *)
(* The NIST-recommended elliptic curve P-192, aka secp192r1.                 *)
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

let p_192 = new_definition `p_192 = 6277101735386680763835789423207666416083908700390324961279`;;
let n_192 = new_definition `n_192 = 6277101735386680763835789423176059013767194773182842284081`;;
let SEED_192 = new_definition `SEED_192 = 0x3045ae6fc8422f64ed579528d38120eae12196d5`;;
let c_192 = new_definition `c_192 = 0x3099d2bbbfcb2538542dcd5fb078b6ef5f3d6fe2c745de65`;;
let b_192 = new_definition `b_192 = 0x64210519e59c80e70fa7e9ab72243049feb8deecc146b9b1`;;
let G_192 = new_definition `G_192 = SOME(&0x188da80eb03090f67cbf20eb43a18800f4ff0afd82ff1012:int,&0x07192b95ffc8da78631011ed6b24cdd573f977a11e794811:int)`;;

(* ------------------------------------------------------------------------- *)
(* Primality of the field characteristic and group order.                    *)
(* ------------------------------------------------------------------------- *)

let P_192 = Miz3_inline.prove
 (`p_192 = 2 EXP 192 - 2 EXP 64 - 1`,
  ("@binding:EC/nistp192.ml:29:4:P_192:0", {miz|p_192 = 2 EXP 192 - 2 EXP 64 - 1 by (REWRITE_TAC [p_192] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let PRIME_P192 = time Miz3_inline.prove
 (`prime p_192`,
  ("@binding:EC/nistp192.ml:33:4:PRIME_P192:0", {miz|prime p_192
proof
  prime 6277101735386680763835789423207666416083908700390324961279 [sufficient] by (o) CONV_TAC PRIME_RULE
    ["2";
    "3";
    "5";
    "7";
    "11";
    "17";
    "19";
    "23";
    "29";
    "31";
    "37";
    "41";
    "43";
    "47";
    "59";
    "61";
    "101";
    "103";
    "151";
    "163";
    "191";
    "229";
    "283";
    "607";
    "619";
    "631";
    "907";
    "2477";
    "54251";
    "149309";
    "275729";
    "379787";
    "723127";
    "8413201";
    "11393611";
    "252396031";
    "455827231987";
    "108341181769254293";
    "5933177618131140283";
    "288626509448065367648032903"];
qed by REWRITE_TAC [p_192], sufficient;
|miz}));;

let PRIME_N192 = time Miz3_inline.prove
 (`prime n_192`,
  ("@binding:EC/nistp192.ml:44:4:PRIME_N192:0", {miz|prime n_192
proof
  prime 6277101735386680763835789423176059013767194773182842284081 [sufficient] by (o) CONV_TAC PRIME_RULE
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
    "43";
    "47";
    "59";
    "61";
    "71";
    "73";
    "103";
    "199";
    "239";
    "331";
    "439";
    "547";
    "569";
    "881";
    "1031";
    "1693";
    "1889";
    "2063";
    "2389";
    "4127";
    "6829";
    "51419";
    "53197";
    "54623";
    "60449";
    "15716741";
    "46245989";
    "51920273";
    "103840547";
    "7244839476697597";
    "7532705587894727";
    "9564682313913860059195669";
    "3433859179316188682119986911"];
qed by REWRITE_TAC [n_192], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic sanity check on the (otherwise unused) c parameter.                 *)
(* ------------------------------------------------------------------------- *)

let SANITY_CHECK_192 = Miz3_inline.prove
 (`(&b_192 pow 2 * &c_192:int == -- &27) (mod &p_192)`,
  ("@binding:EC/nistp192.ml:59:4:SANITY_CHECK_192:0", {miz|(&b_192 pow 2 * &c_192 == -- (&27 :int)) (mod &p_192)
proof
  ((&2455155546008943817740293915197451784769108058161191238065 :int) pow
   2 *
   &1191689908718309326471930603292001425137626342642504031845 ==
   -- &27)
  (mod &6277101735386680763835789423207666416083908700390324961279) [sufficient] by (REWRITE_TAC [GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV);
qed by REWRITE_TAC [G_192; p_192; b_192; c_192], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group and proof of its key properties.            *)
(* ------------------------------------------------------------------------- *)

let p192_group = define
 `p192_group =
   weierstrass_group
    (integer_mod_ring p_192,
     ring_neg (integer_mod_ring p_192) (&3),
     &b_192)`;;

let P192_GROUP = Miz3_inline.prove
 (`group_carrier p192_group =
     weierstrass_curve
      (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192) /\
   group_id p192_group =
     NONE /\
   group_inv p192_group =
     weierstrass_neg
      (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192) /\
   group_mul p192_group =
     weierstrass_add
      (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192)`,
  ("@binding:EC/nistp192.ml:75:4:P192_GROUP:0", {miz|group_carrier p192_group =
weierstrass_curve
(integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192) /\
group_id p192_group = NONE /\
group_inv p192_group =
weierstrass_neg
(integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192) /\
group_mul p192_group =
weierstrass_add
(integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192)
proof
  ~(6277101735386680763835789423207666416083908700390324961279 = 2) /\
  ~(6277101735386680763835789423207666416083908700390324961279 = 3) /\
  ring_neg
  (integer_mod_ring
  6277101735386680763835789423207666416083908700390324961279)
  (&3) IN
  ring_carrier
  (integer_mod_ring
  6277101735386680763835789423207666416083908700390324961279) /\
  &2455155546008943817740293915197451784769108058161191238065 IN
  ring_carrier
  (integer_mod_ring
  6277101735386680763835789423207666416083908700390324961279) /\
  ~(ring_add
    (integer_mod_ring
    6277101735386680763835789423207666416083908700390324961279)
    (ring_mul
     (integer_mod_ring
     6277101735386680763835789423207666416083908700390324961279)
     (ring_of_num
      (integer_mod_ring
      6277101735386680763835789423207666416083908700390324961279)
     4)
    (ring_pow
     (integer_mod_ring
     6277101735386680763835789423207666416083908700390324961279)
     (ring_neg
      (integer_mod_ring
      6277101735386680763835789423207666416083908700390324961279)
     (&3))
    3))
    (ring_mul
     (integer_mod_ring
     6277101735386680763835789423207666416083908700390324961279)
     (ring_of_num
      (integer_mod_ring
      6277101735386680763835789423207666416083908700390324961279)
     27)
    (ring_pow
     (integer_mod_ring
     6277101735386680763835789423207666416083908700390324961279)
     (&2455155546008943817740293915197451784769108058161191238065)
    2)) =
    ring_0
    (integer_mod_ring
    6277101735386680763835789423207666416083908700390324961279)) [sufficient4] by (SIMP_TAC [INTEGER_MOD_RING_CLAUSES; ARITH; IN_ELIM_THM] THEN CONV_TAC INT_REDUCE_CONV);
  ~(p_192 = 2) /\
  ~(p_192 = 3) /\
  ring_neg (integer_mod_ring p_192) (&3) IN
  ring_carrier (integer_mod_ring p_192) /\
  &b_192 IN ring_carrier (integer_mod_ring p_192) /\
  weierstrass_nonsingular
  (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192) [sufficient3] by REWRITE_TAC [p_192; b_192; weierstrass_nonsingular], sufficient4;
  field (integer_mod_ring p_192) /\
  ~(ring_char (integer_mod_ring p_192) = 2) /\
  ~(ring_char (integer_mod_ring p_192) = 3) /\
  ring_neg (integer_mod_ring p_192) (&3) IN
  ring_carrier (integer_mod_ring p_192) /\
  &b_192 IN ring_carrier (integer_mod_ring p_192) /\
  weierstrass_nonsingular
  (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192) [sufficient2] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_P192], sufficient3;
  group_carrier
  (weierstrass_group
  (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192)) =
  weierstrass_curve
  (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192) /\
  group_id
  (weierstrass_group
  (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192)) =
  NONE /\
  group_inv
  (weierstrass_group
  (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192)) =
  weierstrass_neg
  (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192) /\
  group_mul
  (weierstrass_group
  (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192)) =
  weierstrass_add
  (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192) [sufficient] by MATCH_MP_TAC WEIERSTRASS_GROUP, sufficient2;
qed by REWRITE_TAC [p192_group], sufficient;
|miz}));;

add_ecgroup [p_192; b_192] P192_GROUP;;

let NO_ROOTS_P192 = Miz3_inline.prove
 (`!x:int. ~((x pow 3 - &3 * x + &b_192 == &0) (mod &p_192))`,
  ("@binding:EC/nistp192.ml:96:4:NO_ROOTS_P192:0", {miz|!(x:int).
    ~((int_add:int->int->int)
      ((int_sub:int->int->int) ((int_pow:int->num->int) (x:int) 3)
      ((int_mul:int->int->int) ((int_of_num:num->int)3) (x:int)))
      ((int_of_num:num->int)(b_192:num)) ==
      (int_of_num:num->int)0)
     ((int_mod:int->int->int->bool) ((int_of_num:num->int)(p_192:num))) [1] by EXCLUDE_MODULAR_CUBIC_ROOTS_TAC PRIME_P192 [p_192; b_192];
|miz}));;

let GENERATOR_IN_GROUP_CARRIER_192 = Miz3_inline.prove
 (`G_192 IN group_carrier p192_group`,
  ("@binding:EC/nistp192.ml:100:4:GENERATOR_IN_GROUP_CARRIER_192:0", {miz|G_192 IN group_carrier p192_group by (REWRITE_TAC [G_192] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_G192 = Miz3_inline.prove
 (`group_element_order p192_group G_192 = n_192`,
  ("@binding:EC/nistp192.ml:104:4:GROUP_ELEMENT_ORDER_G192:0", {miz|(group_element_order:((int#int)option)group->(int#int)option->num)
(p192_group:((int#int)option)group)
(G_192:(int#int)option) =
(n_192:num) [1]
proof
  (NONE:(int#int)option) = (NONE:(int#int)option) [2] by REFL_TAC;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p192_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)602046282375688656758213480587526111916698976636884684818,
   (int_of_num:num->int)174050332293622031404857552280219410364023488927386650641))
  6277101735386680763835789423176059013767194773182842284081 =
  (NONE:(int#int)option) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV ECGROUP_POW_CONV)),2;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p192_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)602046282375688656758213480587526111916698976636884684818,
   (int_of_num:num->int)174050332293622031404857552280219410364023488927386650641))
  (n_192:num) =
  (NONE:(int#int)option) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [n_192]),3;
  ~((G_192:(int#int)option) =
    (group_id:((int#int)option)group->(int#int)option)
    (p192_group:((int#int)option)group)) /\
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p192_group:((int#int)option)group)
  (G_192:(int#int)option)
  (n_192:num) =
  (group_id:((int#int)option)group->(int#int)option)
  (p192_group:((int#int)option)group) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [G_192; el 1 (CONJUNCTS P192_GROUP); option_DISTINCT]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [GROUP_ELEMENT_ORDER_UNIQUE_PRIME;
  GENERATOR_IN_GROUP_CARRIER_192;
  PRIME_N192]),5;
|miz}));;

let FINITE_GROUP_CARRIER_P192 = Miz3_inline.prove
 (`FINITE(group_carrier p192_group)`,
  ("@binding:EC/nistp192.ml:112:4:FINITE_GROUP_CARRIER_P192:0", {miz|FINITE (group_carrier p192_group)
proof
  ~(p_192 = 0) [sufficient3] by (REWRITE_TAC [p_192] THEN CONV_TAC NUM_REDUCE_CONV);
  field (integer_mod_ring p_192) /\
  FINITE (ring_carrier (integer_mod_ring p_192)) [sufficient2] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING; PRIME_P192], sufficient3;
  FINITE
  (weierstrass_curve
  (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192)) [sufficient] by MATCH_MP_TAC FINITE_WEIERSTRASS_CURVE, sufficient2;
qed by REWRITE_TAC [P192_GROUP], sufficient;
|miz}));;

let SIZE_P192_GROUP = Miz3_inline.prove
 (`group_carrier p192_group HAS_SIZE n_192`,
  ("@binding:EC/nistp192.ml:118:4:SIZE_P192_GROUP:0", {miz|group_carrier p192_group HAS_SIZE n_192
proof
  exists a.
      FINITE (group_carrier p192_group) /\
      CARD (group_carrier p192_group) < 3 * n_192 /\
      (forall x.
           x IN group_carrier p192_group /\ group_inv p192_group x = x
           ==> x = group_id p192_group) /\
      a IN group_carrier p192_group /\
      group_element_order p192_group a = n_192 [sufficient]
  proof
    take G_192;
    CARD
    (weierstrass_curve
    (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192)) <
    3 * n_192 /\
    (forall x.
         x IN
         weierstrass_curve
         (integer_mod_ring p_192,
          ring_neg (integer_mod_ring p_192) (&3),
          &b_192) /\
         weierstrass_neg
         (integer_mod_ring p_192,
          ring_neg (integer_mod_ring p_192) (&3),
          &b_192)
         x =
         x
         ==> x = NONE) [sufficient3]
    proof
      thus CARD
      (weierstrass_curve
      (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192)) <
      3 * n_192
      proof
        ~(p_192 = 0) [first2] by (REWRITE_TAC [p_192] THEN CONV_TAC NUM_REDUCE_CONV);
        CARD
        (weierstrass_curve
        (integer_mod_ring p_192,ring_neg (integer_mod_ring p_192) (&3),&b_192)) <=
        2 * CARD (ring_carrier (integer_mod_ring p_192)) + 1
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_192,
             ring_neg (integer_mod_ring p_192) (&3),
             &b_192)) <
            3 * n_192 [second2]
        proof
          12554203470773361527671578846415332832167817400780649922559 < 3 * n_192 [sufficient25] by (REWRITE_TAC [n_192] THEN CONV_TAC NUM_REDUCE_CONV);
          2 * CARD (ring_carrier (integer_mod_ring p_192)) + 1 < 3 * n_192 [sufficient24] by SIMP_TAC [CARD_INTEGER_MOD_RING; p_192; ARITH], sufficient25;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] LET_TRANS), sufficient24;
        (~(p_192 = 0)
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_192,
              ring_neg (integer_mod_ring p_192) (&3),
              &b_192)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_192)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_192,
             ring_neg (integer_mod_ring p_192) (&3),
             &b_192)) <
            3 * n_192 [sufficient23] by ANTS_TAC, first2, second2;
        (prime p_192 /\ ~(p_192 = 0)
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_192,
              ring_neg (integer_mod_ring p_192) (&3),
              &b_192)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_192)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_192,
             ring_neg (integer_mod_ring p_192) (&3),
             &b_192)) <
            3 * n_192 [sufficient22] by REWRITE_TAC [PRIME_P192], sufficient23;
        (field (integer_mod_ring p_192) /\
         FINITE (ring_carrier (integer_mod_ring p_192))
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_192,
              ring_neg (integer_mod_ring p_192) (&3),
              &b_192)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_192)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_192,
             ring_neg (integer_mod_ring p_192) (&3),
             &b_192)) <
            3 * n_192 [sufficient21] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING], sufficient22;
      qed by W
        ((o)
           ((o)
              ((o) MP_TAC
                 (PART_MATCH ((o) lhand rand) CARD_BOUND_WEIERSTRASS_CURVE)) lhand)
           snd), sufficient21;
      thus forall x.
          x IN
          weierstrass_curve
          (integer_mod_ring p_192,
           ring_neg (integer_mod_ring p_192) (&3),
           &b_192) /\
          weierstrass_neg
          (integer_mod_ring p_192,
           ring_neg (integer_mod_ring p_192) (&3),
           &b_192)
          x =
          x
          ==> x = NONE
      proof
        now [sufficient6]
          let x y be int;
          thus ~((x IN ring_carrier (integer_mod_ring p_192) /\
             y IN ring_carrier (integer_mod_ring p_192) /\
             ring_pow (integer_mod_ring p_192) y 2 =
             ring_add (integer_mod_ring p_192)
             (ring_pow (integer_mod_ring p_192) x 3)
             (ring_add (integer_mod_ring p_192)
              (ring_mul (integer_mod_ring p_192)
               (ring_neg (integer_mod_ring p_192) (&3))
              x)
             (&b_192))) /\
            SOME (x,ring_neg (integer_mod_ring p_192) y) = SOME (x,y))
          proof
            ~(((&0 <= x /\
                x < &6277101735386680763835789423207666416083908700390324961279) /\
               (&0 <= y /\
                y < &6277101735386680763835789423207666416083908700390324961279) /\
               y pow 2 rem
               &6277101735386680763835789423207666416083908700390324961279 =
               (x pow 3 + -- &3 * x + &b_192) rem
               &6277101735386680763835789423207666416083908700390324961279) /\
              --y rem &6277101735386680763835789423207666416083908700390324961279 =
              y) [sufficient11]
            proof
              cases;
              suppose y = &0 [case_hyp];
                now [sufficient14]
                  assume &0 <= x [hyp];
                  assume x < &6277101735386680763835789423207666416083908700390324961279 [hyp2];
                  thus (x pow 3 + -- &3 * x + &b_192) rem
                  &6277101735386680763835789423207666416083908700390324961279 =
                  &0
                  ==> false
                  proof
                    ~(x pow 3 - &3 * x + &b_192 == &0) (mod &p_192)
                    ==> (x pow 3 + -- &3 * x + &b_192) rem
                        &6277101735386680763835789423207666416083908700390324961279 =
                        &0
                    ==> false [sufficient15] by REWRITE_TAC [INT_ARITH `y - &3 * x + b:int = y + (-- &3) * x + b`; GSYM INT_REM_EQ; p_192; INT_REM_ZERO];
                  qed by MP_TAC (SPEC `x:int` NO_ROOTS_P192), case_hyp, hyp, hyp2, sufficient15;
                end;
                ~((&0 <= x /\
                   x < &6277101735386680763835789423207666416083908700390324961279) /\
                  &0 =
                  (x pow 3 + -- &3 * x + &b_192) rem
                  &6277101735386680763835789423207666416083908700390324961279) [sufficient13] by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ((o) MP_TAC SYM)), case_hyp, sufficient14;
                ~((((&0 :int) <= x /\
                    x < &6277101735386680763835789423207666416083908700390324961279) /\
                   ((&0 :int) <= (&0 :int) /\
                    (&0 :int) <
                    &6277101735386680763835789423207666416083908700390324961279) /\
                   (&0 :int) pow 2 rem
                   &6277101735386680763835789423207666416083908700390324961279 =
                   (x pow 3 + -- &3 * x + &b_192) rem
                   &6277101735386680763835789423207666416083908700390324961279) /\
                  -- (&0 :int) rem
                  &6277101735386680763835789423207666416083908700390324961279 =
                  (&0 :int)) [sufficient12] by CONV_TAC INT_REDUCE_CONV, case_hyp, sufficient13;
              qed by ASM_REWRITE_TAC [], case_hyp, sufficient12;
              suppose ~(y = &0) [case_hyp2];
                now [sufficient16]
                  assume &0 <= x [hyp3];
                  assume x < &6277101735386680763835789423207666416083908700390324961279 [hyp4];
                  assume &0 <= y [hyp5];
                  assume y < &6277101735386680763835789423207666416083908700390324961279 [hyp6];
                  assume y pow 2 rem &6277101735386680763835789423207666416083908700390324961279 =
                  (x pow 3 + -- &3 * x + &b_192) rem
                  &6277101735386680763835789423207666416083908700390324961279 [hyp7];
                  assume --y rem &6277101735386680763835789423207666416083908700390324961279 = y [hyp8];
                  thus false
                  proof
                    y rem &6277101735386680763835789423207666416083908700390324961279 = y
                    ==> --y rem &6277101735386680763835789423207666416083908700390324961279 =
                        y rem &6277101735386680763835789423207666416083908700390324961279 [fact] by MATCH_MP
                      (INT_ARITH
                         `--y rem p = y ==> y rem p = y ==> (--y rem p = y rem p)`), hyp8;
                    y rem &6277101735386680763835789423207666416083908700390324961279 = y [first] by ASM_SIMP_TAC [INT_REM_LT], case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                    --y rem &6277101735386680763835789423207666416083908700390324961279 =
                    y rem &6277101735386680763835789423207666416083908700390324961279
                    ==> false [second]
                    proof
                      ~(&6277101735386680763835789423207666416083908700390324961279 divides
                        y) [sufficient20] by (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE)) THEN ASM_INT_ARITH_TAC), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                      (coprime
                       (&2,&6277101735386680763835789423207666416083908700390324961279)
                       ==> &6277101735386680763835789423207666416083908700390324961279 divides
                           y)
                      ==> false [sufficient19] by REWRITE_TAC [GSYM num_coprime; ARITH; COPRIME_2], sufficient20;
                      ~(&6277101735386680763835789423207666416083908700390324961279 divides
                        &2 * y) [sufficient18] by DISCH_THEN
                        ((o) MP_TAC
                           (MATCH_MP
                              (INTEGER_RULE
                                 `p divides (a * b:int) ==> coprime(a,p) ==> p divides b`))), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient19;
                    qed by REWRITE_TAC
                      [INT_REM_EQ;
                      INTEGER_RULE `(--y:int == y) (mod p) <=> p divides (&2 * y)`], sufficient18;
                    (y rem &6277101735386680763835789423207666416083908700390324961279 = y
                     ==> --y rem
                         &6277101735386680763835789423207666416083908700390324961279 =
                         y rem &6277101735386680763835789423207666416083908700390324961279)
                    ==> false [sufficient17] by ANTS_TAC, case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first, second;
                  qed by MATCH_MP_TAC, sufficient17, fact;
                end;
              qed by STRIP_TAC, case_hyp2, sufficient16;
            end;
            ~((((&6277101735386680763835789423207666416083908700390324961279 :int) =
                &0 \/
                &0 <= x /\
                x <
                (&6277101735386680763835789423207666416083908700390324961279 :int)) /\
               ((&6277101735386680763835789423207666416083908700390324961279 :int) =
                &0 \/
                &0 <= y /\
                y <
                (&6277101735386680763835789423207666416083908700390324961279 :int)) /\
               y pow 2 rem
               (&6277101735386680763835789423207666416083908700390324961279 :int) =
               (x pow 3 + -- &3 * x + &b_192) rem
               (&6277101735386680763835789423207666416083908700390324961279 :int)) /\
              --y rem
              (&6277101735386680763835789423207666416083908700390324961279 :int) =
              y) [sufficient10] by CONV_TAC INT_REDUCE_CONV, sufficient11;
            ~(((&p_192 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_192) /\
               (&p_192 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_192) /\
               y pow 2 rem &p_192 = (x pow 3 + -- &3 * x + &b_192) rem &p_192) /\
              x,--y rem &p_192 = x,y) [sufficient9] by REWRITE_TAC [p_192; PAIR_EQ], sufficient10;
            ~(((&p_192 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_192) /\
               (&p_192 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_192) /\
               y pow 2 rem &p_192 =
               (x pow 3 rem &p_192 +
                ((-- &3 rem &p_192 * x) rem &p_192 + &b_192) rem &p_192) rem
               &p_192) /\
              x,--y rem &p_192 = x,y) [sufficient8] by CONV_TAC INT_REM_DOWN_CONV, sufficient9;
            ~((x IN ring_carrier (integer_mod_ring p_192) /\
               y IN ring_carrier (integer_mod_ring p_192) /\
               ring_pow (integer_mod_ring p_192) y 2 =
               ring_add (integer_mod_ring p_192)
               (ring_pow (integer_mod_ring p_192) x 3)
               (ring_add (integer_mod_ring p_192)
                (ring_mul (integer_mod_ring p_192)
                 (ring_neg (integer_mod_ring p_192) (&3))
                x)
               (&b_192))) /\
              x,ring_neg (integer_mod_ring p_192) y = x,y) [sufficient7] by REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES], sufficient8;
          qed by REWRITE_TAC [option_INJ], sufficient7;
        end;
        forall p1 p2.
            ~((p1 IN ring_carrier (integer_mod_ring p_192) /\
               p2 IN ring_carrier (integer_mod_ring p_192) /\
               ring_pow (integer_mod_ring p_192) p2 2 =
               ring_add (integer_mod_ring p_192)
               (ring_pow (integer_mod_ring p_192) p1 3)
               (ring_add (integer_mod_ring p_192)
                (ring_mul (integer_mod_ring p_192)
                 (ring_neg (integer_mod_ring p_192) (&3))
                p1)
               (&b_192))) /\
              SOME (p1,ring_neg (integer_mod_ring p_192) p2) = SOME (p1,p2)) [sufficient5] by MAP_EVERY X_GEN_TAC [`x:int`; `y:int`], sufficient6;
        forall p1 p2.
            weierstrass_curve
            (integer_mod_ring p_192,
             ring_neg (integer_mod_ring p_192) (&3),
             &b_192)
            (SOME (p1,p2)) /\
            weierstrass_neg
            (integer_mod_ring p_192,
             ring_neg (integer_mod_ring p_192) (&3),
             &b_192)
            (SOME (p1,p2)) =
            SOME (p1,p2)
            ==> SOME (p1,p2) = NONE [sufficient4] by REWRITE_TAC [weierstrass_curve; weierstrass_neg; option_DISTINCT], sufficient5;
      qed by REWRITE_TAC [FORALL_OPTION_THM; IN; FORALL_PAIR_THM], sufficient4;
    end;
    CARD (group_carrier p192_group) < 3 * n_192 /\
    (forall x.
         x IN group_carrier p192_group /\ group_inv p192_group x = x
         ==> x = group_id p192_group) [sufficient2] by REWRITE_TAC [P192_GROUP], sufficient3;
  qed by REWRITE_TAC
    [GENERATOR_IN_GROUP_CARRIER_192;
    GROUP_ELEMENT_ORDER_G192;
    FINITE_GROUP_CARRIER_P192], sufficient2;
qed by MATCH_MP_TAC GROUP_ADHOC_ORDER_UNIQUE_LEMMA, sufficient;
|miz}));;

let P192_GROUP_ORDER = Miz3_inline.prove
 (`CARD(group_carrier p192_group) = n_192`,
  ("@binding:EC/nistp192.ml:155:4:P192_GROUP_ORDER:0", {miz|CARD (group_carrier p192_group) = n_192 by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] SIZE_P192_GROUP];
|miz}));;

let P192_GROUP_ELEMENT_ORDER = Miz3_inline.prove
 (`!P. P IN group_carrier p192_group
       ==> group_element_order p192_group P =
           if P = group_id p192_group then 1 else n_192`,
  ("@binding:EC/nistp192.ml:159:4:P192_GROUP_ELEMENT_ORDER:0", {miz|forall P.
    P IN group_carrier p192_group
    ==> group_element_order p192_group P =
        (if P = group_id p192_group then 1 else n_192) by MESON_TAC [SIZE_P192_GROUP; HAS_SIZE; GROUP_ELEMENT_ORDER_PRIME; PRIME_N192];
|miz}));;

let GENERATED_P192_GROUP = Miz3_inline.prove
 (`subgroup_generated p192_group {G_192} = p192_group`,
  ("@binding:EC/nistp192.ml:165:4:GENERATED_P192_GROUP:0", {miz|subgroup_generated p192_group {G_192} = p192_group
proof
  group_element_order p192_group G_192 = CARD (group_carrier p192_group) [sufficient] by REWRITE_TAC
    [GROUP_ELEMENT_ORDER_G192; REWRITE_RULE [HAS_SIZE] SIZE_P192_GROUP];
qed by SIMP_TAC
  [SUBGROUP_GENERATED_ELEMENT_ORDER;
  GENERATOR_IN_GROUP_CARRIER_192;
  FINITE_GROUP_CARRIER_P192], sufficient;
|miz}));;

let CYCLIC_P192_GROUP = Miz3_inline.prove
 (`cyclic_group p192_group`,
  ("@binding:EC/nistp192.ml:173:4:CYCLIC_P192_GROUP:0", {miz|cyclic_group p192_group by MESON_TAC [CYCLIC_GROUP_ALT; GENERATED_P192_GROUP];
|miz}));;

let ABELIAN_P192_GROUP = Miz3_inline.prove
 (`abelian_group p192_group`,
  ("@binding:EC/nistp192.ml:177:4:ABELIAN_P192_GROUP:0", {miz|abelian_group p192_group by MESON_TAC [CYCLIC_P192_GROUP; CYCLIC_IMP_ABELIAN_GROUP];
|miz}));;

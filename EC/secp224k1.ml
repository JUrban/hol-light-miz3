(* ========================================================================= *)
(* The SECG-recommended elliptic curve secp224k1.                            *)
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

let p_224k1 = define `p_224k1 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFE56D`;;
let n_224k1 = define `n_224k1 = 0x010000000000000000000000000001DCE8D2EC6184CAF0A971769FB1F7`;;
let G_224K1 = define `G_224K1 = SOME(&0xA1455B334DF099DF30FC28A169A467E9E47075A90F7E650EB6B7A45C:int,&0x7E089FED7FBA344282CAFBD6F7E319F7C0B0BD59E2CA4BDB556D61A5:int)`;;

(* ------------------------------------------------------------------------- *)
(* Primality of the field characteristic and group order.                    *)
(* ------------------------------------------------------------------------- *)

let P_224K1 = Miz3_inline.prove
 (`p_224k1 = 2 EXP 224 - 2 EXP 32 - 6803`,
  ("@binding:EC/secp224k1.ml:26:4:P_224K1:0", {miz|p_224k1 = 2 EXP 224 - 2 EXP 32 - 6803 by (REWRITE_TAC [p_224k1] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let P_224K1_ALT = Miz3_inline.prove
 (`p_224k1 =
   2 EXP 224 - 2 EXP 32 - 2 EXP 12 -
   2 EXP 11 - 2 EXP 9 - 2 EXP 7 - 2 EXP 4 - 2 - 1`,
  ("@binding:EC/secp224k1.ml:30:4:P_224K1_ALT:0", {miz|p_224k1 =
2 EXP 224 -
2 EXP 32 -
2 EXP 12 -
2 EXP 11 -
2 EXP 9 -
2 EXP 7 -
2 EXP 4 -
2 -
1 by (REWRITE_TAC [p_224k1] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let PRIME_P224K1 = time Miz3_inline.prove
 (`prime p_224k1`,
  ("@binding:EC/secp224k1.ml:36:4:PRIME_P224K1:0", {miz|prime p_224k1
proof
  prime
  26959946667150639794667015087019630673637144422540572481099315275117 [sufficient] by (o) CONV_TAC PRIME_RULE
    ["2";
    "3";
    "5";
    "7";
    "11";
    "13";
    "19";
    "23";
    "29";
    "37";
    "41";
    "47";
    "59";
    "79";
    "83";
    "89";
    "101";
    "113";
    "131";
    "163";
    "167";
    "227";
    "419";
    "821";
    "1163";
    "1471";
    "1601";
    "1777";
    "3001";
    "3137";
    "10663";
    "10903";
    "14983";
    "17293";
    "21347";
    "43613";
    "48847";
    "82837";
    "7599533";
    "42252061";
    "17042913689";
    "34085827379";
    "156976040219402488243";
    "31670999344427766303479";
    "30974237358850355444802463";
    "9743875111334057846550285755748171501325144788037"];
qed by REWRITE_TAC [p_224k1], sufficient;
|miz}));;

let PRIME_N224K1 = time Miz3_inline.prove
 (`prime n_224k1`,
  ("@binding:EC/secp224k1.ml:48:4:PRIME_N224K1:0", {miz|prime n_224k1
proof
  prime
  26959946667150639794667015087019640346510327083120074548994958668279 [sufficient] by (o) CONV_TAC PRIME_RULE
    ["2";
    "3";
    "5";
    "7";
    "11";
    "13";
    "17";
    "19";
    "23";
    "31";
    "41";
    "61";
    "73";
    "151";
    "163";
    "191";
    "193";
    "239";
    "311";
    "353";
    "367";
    "479";
    "1013";
    "1511";
    "2027";
    "3023";
    "3067";
    "9199";
    "9923";
    "17573";
    "34231";
    "59539";
    "120047";
    "252913";
    "478453";
    "2218883";
    "2396171";
    "4167731";
    "4437767";
    "10083949";
    "12019933";
    "21244693";
    "33341849";
    "6058046233";
    "24281921209346341";
    "58597812472881879287";
    "2514514399252200308862687893991356095647329471";
    "4493324444525106632444502514503273391085054513853345758165826444713"];
qed by REWRITE_TAC [n_224k1], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group and proof of its key properties.            *)
(* ------------------------------------------------------------------------- *)

let p224k1_group = define
 `p224k1_group = weierstrass_group(integer_mod_ring p_224k1,&0,&5)`;;

let P224K1_GROUP = Miz3_inline.prove
 (`group_carrier p224k1_group =
     weierstrass_curve(integer_mod_ring p_224k1,&0,&5) /\
   group_id p224k1_group =
     NONE /\
   group_inv p224k1_group =
     weierstrass_neg(integer_mod_ring p_224k1,&0,&5) /\
   group_mul p224k1_group =
     weierstrass_add(integer_mod_ring p_224k1,&0,&5)`,
  ("@binding:EC/secp224k1.ml:68:4:P224K1_GROUP:0", {miz|group_carrier p224k1_group =
weierstrass_curve (integer_mod_ring p_224k1,&0,&5) /\
group_id p224k1_group = NONE /\
group_inv p224k1_group =
weierstrass_neg (integer_mod_ring p_224k1,&0,&5) /\
group_mul p224k1_group =
weierstrass_add (integer_mod_ring p_224k1,&0,&5)
proof
  ~(26959946667150639794667015087019630673637144422540572481099315275117 =
    2) /\
  ~(26959946667150639794667015087019630673637144422540572481099315275117 =
    3) /\
  &0 IN
  ring_carrier
  (integer_mod_ring
  26959946667150639794667015087019630673637144422540572481099315275117) /\
  &5 IN
  ring_carrier
  (integer_mod_ring
  26959946667150639794667015087019630673637144422540572481099315275117) /\
  ~(ring_add
    (integer_mod_ring
    26959946667150639794667015087019630673637144422540572481099315275117)
    (ring_mul
     (integer_mod_ring
     26959946667150639794667015087019630673637144422540572481099315275117)
     (ring_of_num
      (integer_mod_ring
      26959946667150639794667015087019630673637144422540572481099315275117)
     4)
    (ring_pow
     (integer_mod_ring
     26959946667150639794667015087019630673637144422540572481099315275117)
     (&0)
    3))
    (ring_mul
     (integer_mod_ring
     26959946667150639794667015087019630673637144422540572481099315275117)
     (ring_of_num
      (integer_mod_ring
      26959946667150639794667015087019630673637144422540572481099315275117)
     27)
    (ring_pow
     (integer_mod_ring
     26959946667150639794667015087019630673637144422540572481099315275117)
     (&5)
    2)) =
    ring_0
    (integer_mod_ring
    26959946667150639794667015087019630673637144422540572481099315275117)) [sufficient4] by (SIMP_TAC [INTEGER_MOD_RING_CLAUSES; ARITH; IN_ELIM_THM] THEN CONV_TAC INT_REDUCE_CONV);
  ~(p_224k1 = 2) /\
  ~(p_224k1 = 3) /\
  &0 IN ring_carrier (integer_mod_ring p_224k1) /\
  &5 IN ring_carrier (integer_mod_ring p_224k1) /\
  weierstrass_nonsingular (integer_mod_ring p_224k1,&0,&5) [sufficient3] by REWRITE_TAC [p_224k1; weierstrass_nonsingular], sufficient4;
  field (integer_mod_ring p_224k1) /\
  ~(ring_char (integer_mod_ring p_224k1) = 2) /\
  ~(ring_char (integer_mod_ring p_224k1) = 3) /\
  &0 IN ring_carrier (integer_mod_ring p_224k1) /\
  &5 IN ring_carrier (integer_mod_ring p_224k1) /\
  weierstrass_nonsingular (integer_mod_ring p_224k1,&0,&5) [sufficient2] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_P224K1], sufficient3;
  group_carrier (weierstrass_group (integer_mod_ring p_224k1,&0,&5)) =
  weierstrass_curve (integer_mod_ring p_224k1,&0,&5) /\
  group_id (weierstrass_group (integer_mod_ring p_224k1,&0,&5)) = NONE /\
  group_inv (weierstrass_group (integer_mod_ring p_224k1,&0,&5)) =
  weierstrass_neg (integer_mod_ring p_224k1,&0,&5) /\
  group_mul (weierstrass_group (integer_mod_ring p_224k1,&0,&5)) =
  weierstrass_add (integer_mod_ring p_224k1,&0,&5) [sufficient] by MATCH_MP_TAC WEIERSTRASS_GROUP, sufficient2;
qed by REWRITE_TAC [p224k1_group], sufficient;
|miz}));;

add_ecgroup [p_224k1] P224K1_GROUP;;

let NO_ROOTS_224K1 = Miz3_inline.prove
 (`!x:int. ~((x pow 3 + &5 == &0) (mod &p_224k1))`,
  ("@binding:EC/secp224k1.ml:86:4:NO_ROOTS_224K1:0", {miz|!(x:int).
    ~((int_add:int->int->int) ((int_pow:int->num->int) (x:int) 3)
      ((int_of_num:num->int)5) ==
      (int_of_num:num->int)0)
     ((int_mod:int->int->int->bool)
     ((int_of_num:num->int)(p_224k1:num))) [1] by EXCLUDE_MODULAR_CUBIC_ROOTS_TAC PRIME_P224K1 [p_224k1];
|miz}));;

let GENERATOR_IN_GROUP_CARRIER_224K1 = Miz3_inline.prove
 (`G_224K1 IN group_carrier p224k1_group`,
  ("@binding:EC/secp224k1.ml:90:4:GENERATOR_IN_GROUP_CARRIER_224K1:0", {miz|G_224K1 IN group_carrier p224k1_group by (REWRITE_TAC [G_224K1] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_G224K1 = Miz3_inline.prove
 (`group_element_order p224k1_group G_224K1 = n_224k1`,
  ("@binding:EC/secp224k1.ml:94:4:GROUP_ELEMENT_ORDER_G224K1:0", {miz|(group_element_order:((int#int)option)group->(int#int)option->num)
(p224k1_group:((int#int)option)group)
(G_224K1:(int#int)option) =
(n_224k1:num) [1]
proof
  (NONE:(int#int)option) = (NONE:(int#int)option) [2] by REFL_TAC;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p224k1_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)16983810465656793445178183341822322175883642221536626637512293983324,
   (int_of_num:num->int)13272896753306862154536785447615077600479862871316829862783613755813))
  26959946667150639794667015087019640346510327083120074548994958668279 =
  (NONE:(int#int)option) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV ECGROUP_POW_CONV)),2;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p224k1_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)16983810465656793445178183341822322175883642221536626637512293983324,
   (int_of_num:num->int)13272896753306862154536785447615077600479862871316829862783613755813))
  (n_224k1:num) =
  (NONE:(int#int)option) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [n_224k1]),3;
  ~((G_224K1:(int#int)option) =
    (group_id:((int#int)option)group->(int#int)option)
    (p224k1_group:((int#int)option)group)) /\
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p224k1_group:((int#int)option)group)
  (G_224K1:(int#int)option)
  (n_224k1:num) =
  (group_id:((int#int)option)group->(int#int)option)
  (p224k1_group:((int#int)option)group) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [G_224K1; el 1 (CONJUNCTS P224K1_GROUP); option_DISTINCT]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [GROUP_ELEMENT_ORDER_UNIQUE_PRIME;
  GENERATOR_IN_GROUP_CARRIER_224K1;
  PRIME_N224K1]),5;
|miz}));;

let FINITE_GROUP_CARRIER_P224K1 = Miz3_inline.prove
 (`FINITE(group_carrier p224k1_group)`,
  ("@binding:EC/secp224k1.ml:103:4:FINITE_GROUP_CARRIER_P224K1:0", {miz|FINITE (group_carrier p224k1_group)
proof
  ~(p_224k1 = 0) [sufficient3] by (REWRITE_TAC [p_224k1] THEN CONV_TAC NUM_REDUCE_CONV);
  field (integer_mod_ring p_224k1) /\
  FINITE (ring_carrier (integer_mod_ring p_224k1)) [sufficient2] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING; PRIME_P224K1], sufficient3;
  FINITE (weierstrass_curve (integer_mod_ring p_224k1,&0,&5)) [sufficient] by MATCH_MP_TAC FINITE_WEIERSTRASS_CURVE, sufficient2;
qed by REWRITE_TAC [P224K1_GROUP], sufficient;
|miz}));;

let SIZE_P224K1_GROUP = Miz3_inline.prove
 (`group_carrier p224k1_group HAS_SIZE n_224k1`,
  ("@binding:EC/secp224k1.ml:110:4:SIZE_P224K1_GROUP:0", {miz|group_carrier p224k1_group HAS_SIZE n_224k1
proof
  exists a.
      FINITE (group_carrier p224k1_group) /\
      CARD (group_carrier p224k1_group) < 3 * n_224k1 /\
      (forall x.
           x IN group_carrier p224k1_group /\
           group_inv p224k1_group x = x
           ==> x = group_id p224k1_group) /\
      a IN group_carrier p224k1_group /\
      group_element_order p224k1_group a = n_224k1 [sufficient]
  proof
    take G_224K1;
    CARD (weierstrass_curve (integer_mod_ring p_224k1,&0,&5)) < 3 * n_224k1 /\
    (forall x.
         x IN weierstrass_curve (integer_mod_ring p_224k1,&0,&5) /\
         weierstrass_neg (integer_mod_ring p_224k1,&0,&5) x = x
         ==> x = NONE) [sufficient3]
    proof
      thus CARD (weierstrass_curve (integer_mod_ring p_224k1,&0,&5)) < 3 * n_224k1
      proof
        ~(p_224k1 = 0) [first2] by (REWRITE_TAC [p_224k1] THEN CONV_TAC NUM_REDUCE_CONV);
        CARD (weierstrass_curve (integer_mod_ring p_224k1,&0,&5)) <=
        2 * CARD (ring_carrier (integer_mod_ring p_224k1)) + 1
        ==> CARD (weierstrass_curve (integer_mod_ring p_224k1,&0,&5)) <
            3 * n_224k1 [second2]
        proof
          53919893334301279589334030174039261347274288845081144962198630550235 <
          3 * n_224k1 [sufficient25] by (REWRITE_TAC [n_224k1] THEN CONV_TAC NUM_REDUCE_CONV);
          2 * CARD (ring_carrier (integer_mod_ring p_224k1)) + 1 < 3 * n_224k1 [sufficient24] by SIMP_TAC [CARD_INTEGER_MOD_RING; p_224k1; ARITH], sufficient25;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] LET_TRANS), sufficient24;
        (~(p_224k1 = 0)
         ==> CARD (weierstrass_curve (integer_mod_ring p_224k1,&0,&5)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_224k1)) + 1)
        ==> CARD (weierstrass_curve (integer_mod_ring p_224k1,&0,&5)) <
            3 * n_224k1 [sufficient23] by ANTS_TAC, first2, second2;
        (prime p_224k1 /\ ~(p_224k1 = 0)
         ==> CARD (weierstrass_curve (integer_mod_ring p_224k1,&0,&5)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_224k1)) + 1)
        ==> CARD (weierstrass_curve (integer_mod_ring p_224k1,&0,&5)) <
            3 * n_224k1 [sufficient22] by REWRITE_TAC [PRIME_P224K1], sufficient23;
        (field (integer_mod_ring p_224k1) /\
         FINITE (ring_carrier (integer_mod_ring p_224k1))
         ==> CARD (weierstrass_curve (integer_mod_ring p_224k1,&0,&5)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_224k1)) + 1)
        ==> CARD (weierstrass_curve (integer_mod_ring p_224k1,&0,&5)) <
            3 * n_224k1 [sufficient21] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING], sufficient22;
      qed by W
        ((o)
           ((o)
              ((o) MP_TAC
                 (PART_MATCH ((o) lhand rand) CARD_BOUND_WEIERSTRASS_CURVE)) lhand)
           snd), sufficient21;
      thus forall x.
          x IN weierstrass_curve (integer_mod_ring p_224k1,&0,&5) /\
          weierstrass_neg (integer_mod_ring p_224k1,&0,&5) x = x
          ==> x = NONE
      proof
        now [sufficient6]
          let x y be int;
          thus ~((x IN ring_carrier (integer_mod_ring p_224k1) /\
             y IN ring_carrier (integer_mod_ring p_224k1) /\
             ring_pow (integer_mod_ring p_224k1) y 2 =
             ring_add (integer_mod_ring p_224k1)
             (ring_pow (integer_mod_ring p_224k1) x 3)
             (ring_add (integer_mod_ring p_224k1)
              (ring_mul (integer_mod_ring p_224k1) (&0) x)
             (&5))) /\
            SOME (x,ring_neg (integer_mod_ring p_224k1) y) = SOME (x,y))
          proof
            ~(((&0 <= x /\
                x <
                &26959946667150639794667015087019630673637144422540572481099315275117) /\
               (&0 <= y /\
                y <
                &26959946667150639794667015087019630673637144422540572481099315275117) /\
               y pow 2 rem
               &26959946667150639794667015087019630673637144422540572481099315275117 =
               (x pow 3 + &0 * x + &5) rem
               &26959946667150639794667015087019630673637144422540572481099315275117) /\
              --y rem
              &26959946667150639794667015087019630673637144422540572481099315275117 =
              y) [sufficient11]
            proof
              cases;
              suppose y = &0 [case_hyp];
                now [sufficient14]
                  assume &0 <= x [hyp];
                  assume x <
                  &26959946667150639794667015087019630673637144422540572481099315275117 [hyp2];
                  thus (x pow 3 + &0 * x + &5) rem
                  &26959946667150639794667015087019630673637144422540572481099315275117 =
                  &0
                  ==> false
                  proof
                    ~(x pow 3 + &5 == &0) (mod &p_224k1)
                    ==> (x pow 3 + &0 * x + &5) rem
                        &26959946667150639794667015087019630673637144422540572481099315275117 =
                        &0
                    ==> false [sufficient15] by REWRITE_TAC [INT_MUL_LZERO; INT_ADD_LID; GSYM INT_REM_EQ; p_224k1; INT_REM_ZERO];
                  qed by MP_TAC (SPEC `x:int` NO_ROOTS_224K1), case_hyp, hyp, hyp2, sufficient15;
                end;
                ~((&0 <= x /\
                   x <
                   &26959946667150639794667015087019630673637144422540572481099315275117) /\
                  &0 =
                  (x pow 3 + &0 * x + &5) rem
                  &26959946667150639794667015087019630673637144422540572481099315275117) [sufficient13] by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ((o) MP_TAC SYM)), case_hyp, sufficient14;
                ~((((&0 :int) <= x /\
                    x <
                    &26959946667150639794667015087019630673637144422540572481099315275117) /\
                   ((&0 :int) <= (&0 :int) /\
                    (&0 :int) <
                    &26959946667150639794667015087019630673637144422540572481099315275117) /\
                   (&0 :int) pow 2 rem
                   &26959946667150639794667015087019630673637144422540572481099315275117 =
                   (x pow 3 + (&0 :int) * x + &5) rem
                   &26959946667150639794667015087019630673637144422540572481099315275117) /\
                  -- (&0 :int) rem
                  &26959946667150639794667015087019630673637144422540572481099315275117 =
                  (&0 :int)) [sufficient12] by CONV_TAC INT_REDUCE_CONV, case_hyp, sufficient13;
              qed by ASM_REWRITE_TAC [], case_hyp, sufficient12;
              suppose ~(y = &0) [case_hyp2];
                now [sufficient16]
                  assume &0 <= x [hyp3];
                  assume x <
                  &26959946667150639794667015087019630673637144422540572481099315275117 [hyp4];
                  assume &0 <= y [hyp5];
                  assume y <
                  &26959946667150639794667015087019630673637144422540572481099315275117 [hyp6];
                  assume y pow 2 rem
                  &26959946667150639794667015087019630673637144422540572481099315275117 =
                  (x pow 3 + &0 * x + &5) rem
                  &26959946667150639794667015087019630673637144422540572481099315275117 [hyp7];
                  assume --y rem
                  &26959946667150639794667015087019630673637144422540572481099315275117 =
                  y [hyp8];
                  thus false
                  proof
                    y rem
                    &26959946667150639794667015087019630673637144422540572481099315275117 =
                    y
                    ==> --y rem
                        &26959946667150639794667015087019630673637144422540572481099315275117 =
                        y rem
                        &26959946667150639794667015087019630673637144422540572481099315275117 [fact] by MATCH_MP
                      (INT_ARITH
                         `--y rem p = y ==> y rem p = y ==> (--y rem p = y rem p)`), hyp8;
                    y rem
                    &26959946667150639794667015087019630673637144422540572481099315275117 =
                    y [first] by ASM_SIMP_TAC [INT_REM_LT], case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                    --y rem
                    &26959946667150639794667015087019630673637144422540572481099315275117 =
                    y rem
                    &26959946667150639794667015087019630673637144422540572481099315275117
                    ==> false [second]
                    proof
                      ~(&26959946667150639794667015087019630673637144422540572481099315275117 divides
                        y) [sufficient20] by (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE)) THEN ASM_INT_ARITH_TAC), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                      (coprime
                       (&2,
                        &26959946667150639794667015087019630673637144422540572481099315275117)
                       ==> &26959946667150639794667015087019630673637144422540572481099315275117 divides
                           y)
                      ==> false [sufficient19] by REWRITE_TAC [GSYM num_coprime; ARITH; COPRIME_2], sufficient20;
                      ~(&26959946667150639794667015087019630673637144422540572481099315275117 divides
                        &2 * y) [sufficient18] by DISCH_THEN
                        ((o) MP_TAC
                           (MATCH_MP
                              (INTEGER_RULE
                                 `p divides (a * b:int) ==> coprime(a,p) ==> p divides b`))), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient19;
                    qed by REWRITE_TAC
                      [INT_REM_EQ;
                      INTEGER_RULE `(--y:int == y) (mod p) <=> p divides (&2 * y)`], sufficient18;
                    (y rem
                     &26959946667150639794667015087019630673637144422540572481099315275117 =
                     y
                     ==> --y rem
                         &26959946667150639794667015087019630673637144422540572481099315275117 =
                         y rem
                         &26959946667150639794667015087019630673637144422540572481099315275117)
                    ==> false [sufficient17] by ANTS_TAC, case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first, second;
                  qed by MATCH_MP_TAC, sufficient17, fact;
                end;
              qed by STRIP_TAC, case_hyp2, sufficient16;
            end;
            ~((((&26959946667150639794667015087019630673637144422540572481099315275117 :int) =
                &0 \/
                &0 <= x /\
                x <
                (&26959946667150639794667015087019630673637144422540572481099315275117 :int)) /\
               ((&26959946667150639794667015087019630673637144422540572481099315275117 :int) =
                &0 \/
                &0 <= y /\
                y <
                (&26959946667150639794667015087019630673637144422540572481099315275117 :int)) /\
               y pow 2 rem
               (&26959946667150639794667015087019630673637144422540572481099315275117 :int) =
               (x pow 3 + &0 * x + &5) rem
               (&26959946667150639794667015087019630673637144422540572481099315275117 :int)) /\
              --y rem
              (&26959946667150639794667015087019630673637144422540572481099315275117 :int) =
              y) [sufficient10] by CONV_TAC INT_REDUCE_CONV, sufficient11;
            ~(((&p_224k1 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_224k1) /\
               (&p_224k1 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_224k1) /\
               y pow 2 rem &p_224k1 = (x pow 3 + (&0 :int) * x + &5) rem &p_224k1) /\
              x,--y rem &p_224k1 = x,y) [sufficient9] by REWRITE_TAC [p_224k1; PAIR_EQ], sufficient10;
            ~(((&p_224k1 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_224k1) /\
               (&p_224k1 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_224k1) /\
               y pow 2 rem &p_224k1 =
               (x pow 3 rem &p_224k1 +
                (((&0 :int) * x) rem &p_224k1 + &5) rem &p_224k1) rem
               &p_224k1) /\
              x,--y rem &p_224k1 = x,y) [sufficient8] by CONV_TAC INT_REM_DOWN_CONV, sufficient9;
            ~((x IN ring_carrier (integer_mod_ring p_224k1) /\
               y IN ring_carrier (integer_mod_ring p_224k1) /\
               ring_pow (integer_mod_ring p_224k1) y 2 =
               ring_add (integer_mod_ring p_224k1)
               (ring_pow (integer_mod_ring p_224k1) x 3)
               (ring_add (integer_mod_ring p_224k1)
                (ring_mul (integer_mod_ring p_224k1) (&0) x)
               (&5))) /\
              x,ring_neg (integer_mod_ring p_224k1) y = x,y) [sufficient7] by REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES], sufficient8;
          qed by REWRITE_TAC [option_INJ], sufficient7;
        end;
        forall p1 p2.
            ~((p1 IN ring_carrier (integer_mod_ring p_224k1) /\
               p2 IN ring_carrier (integer_mod_ring p_224k1) /\
               ring_pow (integer_mod_ring p_224k1) p2 2 =
               ring_add (integer_mod_ring p_224k1)
               (ring_pow (integer_mod_ring p_224k1) p1 3)
               (ring_add (integer_mod_ring p_224k1)
                (ring_mul (integer_mod_ring p_224k1) (&0) p1)
               (&5))) /\
              SOME (p1,ring_neg (integer_mod_ring p_224k1) p2) = SOME (p1,p2)) [sufficient5] by MAP_EVERY X_GEN_TAC [`x:int`; `y:int`], sufficient6;
        forall p1 p2.
            weierstrass_curve (integer_mod_ring p_224k1,&0,&5) (SOME (p1,p2)) /\
            weierstrass_neg (integer_mod_ring p_224k1,&0,&5) (SOME (p1,p2)) =
            SOME (p1,p2)
            ==> SOME (p1,p2) = NONE [sufficient4] by REWRITE_TAC [weierstrass_curve; weierstrass_neg; option_DISTINCT], sufficient5;
      qed by REWRITE_TAC [FORALL_OPTION_THM; IN; FORALL_PAIR_THM], sufficient4;
    end;
    CARD (group_carrier p224k1_group) < 3 * n_224k1 /\
    (forall x.
         x IN group_carrier p224k1_group /\ group_inv p224k1_group x = x
         ==> x = group_id p224k1_group) [sufficient2] by REWRITE_TAC [P224K1_GROUP], sufficient3;
  qed by REWRITE_TAC
    [GENERATOR_IN_GROUP_CARRIER_224K1;
    GROUP_ELEMENT_ORDER_G224K1;
    FINITE_GROUP_CARRIER_P224K1], sufficient2;
qed by MATCH_MP_TAC GROUP_ADHOC_ORDER_UNIQUE_LEMMA, sufficient;
|miz}));;

let P224K1_GROUP_ORDER = Miz3_inline.prove
 (`CARD(group_carrier p224k1_group) = n_224k1`,
  ("@binding:EC/secp224k1.ml:148:4:P224K1_GROUP_ORDER:0", {miz|CARD (group_carrier p224k1_group) = n_224k1 by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] SIZE_P224K1_GROUP];
|miz}));;

let P224K1_GROUP_ELEMENT_ORDER = Miz3_inline.prove
 (`!P. P IN group_carrier p224k1_group
       ==> group_element_order p224k1_group P =
           if P = group_id p224k1_group then 1 else n_224k1`,
  ("@binding:EC/secp224k1.ml:152:4:P224K1_GROUP_ELEMENT_ORDER:0", {miz|forall P.
    P IN group_carrier p224k1_group
    ==> group_element_order p224k1_group P =
        (if P = group_id p224k1_group then 1 else n_224k1) by MESON_TAC
  [SIZE_P224K1_GROUP; HAS_SIZE; GROUP_ELEMENT_ORDER_PRIME; PRIME_N224K1];
|miz}));;

let GENERATED_P224K1_GROUP = Miz3_inline.prove
 (`subgroup_generated p224k1_group {G_224K1} = p224k1_group`,
  ("@binding:EC/secp224k1.ml:159:4:GENERATED_P224K1_GROUP:0", {miz|subgroup_generated p224k1_group {G_224K1} = p224k1_group
proof
  group_element_order p224k1_group G_224K1 =
  CARD (group_carrier p224k1_group) [sufficient] by REWRITE_TAC
    [GROUP_ELEMENT_ORDER_G224K1; REWRITE_RULE [HAS_SIZE] SIZE_P224K1_GROUP];
qed by SIMP_TAC
  [SUBGROUP_GENERATED_ELEMENT_ORDER;
  GENERATOR_IN_GROUP_CARRIER_224K1;
  FINITE_GROUP_CARRIER_P224K1], sufficient;
|miz}));;

let CYCLIC_P224K1_GROUP = Miz3_inline.prove
 (`cyclic_group p224k1_group`,
  ("@binding:EC/secp224k1.ml:167:4:CYCLIC_P224K1_GROUP:0", {miz|cyclic_group p224k1_group by MESON_TAC [CYCLIC_GROUP_ALT; GENERATED_P224K1_GROUP];
|miz}));;

let ABELIAN_P224K1_GROUP = Miz3_inline.prove
 (`abelian_group p224k1_group`,
  ("@binding:EC/secp224k1.ml:171:4:ABELIAN_P224K1_GROUP:0", {miz|abelian_group p224k1_group by MESON_TAC [CYCLIC_P224K1_GROUP; CYCLIC_IMP_ABELIAN_GROUP];
|miz}));;

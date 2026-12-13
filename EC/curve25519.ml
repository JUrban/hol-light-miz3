(* ========================================================================= *)
(* curve25519, in its plain Montgomery form.                                 *)
(* ========================================================================= *)

needs "EC/montgomery.ml";;
needs "EC/excluderoots.ml";;
needs "EC/computegroup.ml";;

add_curve montgomery_curve;;
add_curveneg montgomery_neg;;
add_curveadd montgomery_add;;

(* ------------------------------------------------------------------------- *)
(* Parameters for curve25519. Here  n_25519 is the large prime factor of the *)
(* group order, the full group order being 8 * n_25519. Likewise C_25519 is  *)
(* the generator of the prime order subgroup and CC_25519 is a generator for *)
(* the full group.                                                           *)
(* ------------------------------------------------------------------------- *)

let p_25519 = define `p_25519 = 57896044618658097711785492504343953926634992332820282019728792003956564819949`;;
let n_25519 = define `n_25519 = 7237005577332262213973186563042994240857116359379907606001950938285454250989`;;
let A_25519 = define `A_25519 = 486662`;;
let B_25519 = define `B_25519 = 1`;;
let C_25519 = define `C_25519 = SOME(&0x09:int,&0x20ae19a1b8a086b4e01edd2c7748d14c923d4d7e6d7c61b229e9c5a27eced3d9:int)`;;
let CC_25519 = define `CC_25519 = SOME(&6911272784993971428141625084124731891523734454433518466500745240824540625972:int,&35197529511187359173101698576797651179158701633820552795916138355302448607023:int)`;;

let curve25519 = define
 `curve25519 = (integer_mod_ring p_25519,&A_25519:int,&1:int)`;;

(* ------------------------------------------------------------------------- *)
(* Primality of the field characteristic and (sub)group order.               *)
(* ------------------------------------------------------------------------- *)

let P_25519 = Miz3_inline.prove
 (`p_25519 = 2 EXP 255 - 19`,
  ("@binding:EC/curve25519.ml:34:4:P_25519:0", {miz|p_25519 = 2 EXP 255 - 19 by then_ (REWRITE_TAC [p_25519]) ARITH_TAC;
|miz}));;

let N_25519 = Miz3_inline.prove
 (`n_25519 = 2 EXP 252 + 27742317777372353535851937790883648493`,
  ("@binding:EC/curve25519.ml:38:4:N_25519:0", {miz|n_25519 = 2 EXP 252 + 27742317777372353535851937790883648493 by then_ (REWRITE_TAC [n_25519]) ARITH_TAC;
|miz}));;

let PRIME_P25519 = Miz3_inline.prove
 (`prime p_25519`,
  ("@binding:EC/curve25519.ml:42:4:PRIME_P25519:0", {miz|prime p_25519 by then_ (REWRITE_TAC [p_25519])
  ((o) CONV_TAC PRIME_RULE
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
     "74058212732561358302231226437062788676166966415465897661863160754340907";
     "57896044618658097711785492504343953926634992332820282019728792003956564819949"]);
|miz}));;

let PRIME_N25519 = Miz3_inline.prove
 (`prime n_25519`,
  ("@binding:EC/curve25519.ml:55:4:PRIME_N25519:0", {miz|prime n_25519 by then_ (REWRITE_TAC [n_25519])
  ((o) CONV_TAC PRIME_RULE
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
     "7237005577332262213973186563042994240857116359379907606001950938285454250989"]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Strong nonsingularity.                                                    *)
(* ------------------------------------------------------------------------- *)

let MONTGOMERY_STRONGLY_NONSINGULAR_CURVE25519 = Miz3_inline.prove
 (`montgomery_strongly_nonsingular curve25519`,
  ("@binding:EC/curve25519.ml:73:4:MONTGOMERY_STRONGLY_NONSINGULAR_CURVE25519:0", {miz|montgomery_strongly_nonsingular curve25519 by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (REWRITE_TAC
                                [montgomery_strongly_nonsingular; curve25519])
                             (REWRITE_TAC [A_25519; p_25519]))
                          (CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV)))
                       (REWRITE_TAC [INTEGER_MOD_RING_ROOT_EXISTS]))
                    (REWRITE_TAC [INT_OF_NUM_CLAUSES]))
                 (CONV_TAC NUM_REDUCE_CONV))
              (SIMP_TAC
                 [EULER_CRITERION; REWRITE_RULE [p_25519] PRIME_P25519]))
           (CONV_TAC
              (DEPTH_CONV
                 (orelsec_ (orelsec_ NUM_SUB_CONV NUM_DIV_CONV) DIVIDES_CONV))))
        (REWRITE_TAC [CONG])) (CONV_TAC (ONCE_DEPTH_CONV EXP_MOD_CONV)))
  (CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let MONTGOMERY_NONSINGULAR_CURVE25519 = Miz3_inline.prove
 (`montgomery_nonsingular curve25519`,
  ("@binding:EC/curve25519.ml:86:4:MONTGOMERY_NONSINGULAR_CURVE25519:0", {miz|montgomery_nonsingular curve25519 by then_
  (then_ (REWRITE_TAC [montgomery_nonsingular; curve25519; p_25519])
     (REWRITE_TAC [A_25519; p_25519; IN_INTEGER_MOD_RING_CARRIER]))
  (CONV_TAC (DEPTH_CONV (orelsec_ INTEGER_MOD_RING_RED_CONV INT_RED_CONV)));
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group and proof of its key properties.            *)
(* ------------------------------------------------------------------------- *)

let curve25519_group = define
 `curve25519_group =
    montgomery_group(integer_mod_ring p_25519,&A_25519,&1)`;;

let CURVE25519_GROUP = Miz3_inline.prove
 (`group_carrier curve25519_group =
     montgomery_curve(integer_mod_ring p_25519,&A_25519,&1) /\
   group_id curve25519_group =
     NONE /\
   group_inv curve25519_group =
     montgomery_neg(integer_mod_ring p_25519,&A_25519,&1) /\
   group_mul curve25519_group =
     montgomery_add(integer_mod_ring p_25519,&A_25519,&1)`,
  ("@binding:EC/curve25519.ml:101:4:CURVE25519_GROUP:0", {miz|group_carrier curve25519_group =
montgomery_curve (integer_mod_ring p_25519,&A_25519,&1) /\
group_id curve25519_group = NONE /\
group_inv curve25519_group =
montgomery_neg (integer_mod_ring p_25519,&A_25519,&1) /\
group_mul curve25519_group =
montgomery_add (integer_mod_ring p_25519,&A_25519,&1) by then_
  (then_
     (then_
        (then_
           (then_ (REWRITE_TAC [curve25519_group])
              (MATCH_MP_TAC MONTGOMERY_GROUP))
           (REWRITE_TAC
              [FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_P25519]))
        (REWRITE_TAC [A_25519; B_25519; p_25519; montgomery_nonsingular]))
     (SIMP_TAC [INTEGER_MOD_RING_CLAUSES; ARITH; IN_ELIM_THM]))
  (CONV_TAC INT_REDUCE_CONV);
|miz}));;

add_ecgroup [A_25519; B_25519; p_25519] CURVE25519_GROUP;;

let FINITE_GROUP_CARRIER_CURVE25519 = Miz3_inline.prove
 (`FINITE(group_carrier curve25519_group)`,
  ("@binding:EC/curve25519.ml:118:4:FINITE_GROUP_CARRIER_CURVE25519:0", {miz|FINITE (group_carrier curve25519_group) by then_
  (then_
     (then_
        (then_ (REWRITE_TAC [CURVE25519_GROUP])
           (MATCH_MP_TAC FINITE_MONTGOMERY_CURVE))
        (REWRITE_TAC
           [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING; PRIME_P25519]))
     (REWRITE_TAC [p_25519])) (CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let GENERATOR_IN_GROUP_CARRIER_CURVE25519 = Miz3_inline.prove
 (`C_25519 IN group_carrier curve25519_group`,
  ("@binding:EC/curve25519.ml:125:4:GENERATOR_IN_GROUP_CARRIER_CURVE25519:0", {miz|C_25519 IN group_carrier curve25519_group by (REWRITE_TAC [C_25519] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_CURVE25519_C25519 = Miz3_inline.prove
 (`group_element_order curve25519_group C_25519 = n_25519`,
  ("@binding:EC/curve25519.ml:129:4:GROUP_ELEMENT_ORDER_CURVE25519_C25519:0", {miz|group_element_order curve25519_group C_25519 = n_25519 [1]
proof
  (NONE :(int#int)option) = (NONE :(int#int)option) [2] by REFL_TAC;
  group_pow curve25519_group
  (SOME
  ((int_of_num 9),
   (int_of_num 14781619447589544791020593568409986887264606134616475288964881837755586237401)))
  7237005577332262213973186563042994240857116359379907606001950938285454250989 =
  NONE [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV ECGROUP_POW_CONV)),2;
  group_pow curve25519_group
  (SOME
  ((int_of_num 9),
   (int_of_num 14781619447589544791020593568409986887264606134616475288964881837755586237401)))
  n_25519 =
  NONE [4] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [n_25519]),3;
  ~(C_25519 = group_id curve25519_group) /\
  group_pow curve25519_group C_25519 n_25519 =
  group_id curve25519_group [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [C_25519; el 1 (CONJUNCTS CURVE25519_GROUP); option_DISTINCT]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [GROUP_ELEMENT_ORDER_UNIQUE_PRIME;
  GENERATOR_IN_GROUP_CARRIER_CURVE25519;
  PRIME_N25519]),5;
|miz}));;

let FULLGENERATOR_IN_GROUP_CARRIER_CURVE25519 = Miz3_inline.prove
 (`CC_25519 IN group_carrier curve25519_group`,
  ("@binding:EC/curve25519.ml:138:4:FULLGENERATOR_IN_GROUP_CARRIER_CURVE25519:0", {miz|CC_25519 IN group_carrier curve25519_group by (REWRITE_TAC [CC_25519] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_CURVE25519_CC25519 = Miz3_inline.prove
 (`group_element_order curve25519_group CC_25519 = 8 * n_25519`,
  ("@binding:EC/curve25519.ml:142:4:GROUP_ELEMENT_ORDER_CURVE25519_CC25519:0", {miz|group_element_order curve25519_group CC_25519 = 8 * n_25519 by thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (thenl_
                    (then_
                       (thenl_
                          (then_
                             (ABBREV_TAC
                                `h = SOME
     (&39382357235489614581723060781553021112529911719440698176882885853963445705823,
      &10506421237558716435988711236408671798265365380393424752549290025458740468278)
    :(int#int)option`)
                             (SUBGOAL_THEN
                                `h IN group_carrier curve25519_group /\
    group_element_order curve25519_group h = 8`
                                STRIP_ASSUME_TAC))
                          [then_
                             (then_
                                (then_
                                   (then_
                                      (then_
                                         (then_
                                            (thenl_
                                               (then_
                                                  (then_
                                                     (then_
                                                        (thenl_
                                                           (then_
                                                              (then_
                                                                 (EXPAND_TAC
                                                                    "h")
                                                                 (MATCH_MP_TAC
                                                                    (
                                                                    TAUT
                                                                    `p /\ (p ==> q) ==> p /\ q`)))
                                                              CONJ_TAC)
                                                           [CONV_TAC
                                                              ECGROUP_CARRIER_CONV;
                                                           SIMP_TAC
                                                             [GROUP_ELEMENT_ORDER_UNIQUE_ALT;
                                                             ARITH]])
                                                        DISCH_TAC)
                                                     (REWRITE_TAC
                                                        [CURVE25519_GROUP]))
                                                  CONJ_TAC)
                                               [then_
                                                  (CONV_TAC
                                                     (LAND_CONV
                                                        ECGROUP_POW_CONV))
                                                  REFL_TAC;
                                               ALL_TAC])
                                            (REWRITE_TAC [IMP_CONJ_ALT]))
                                         (CONV_TAC EXPAND_CASES_CONV))
                                      (CONV_TAC NUM_REDUCE_CONV))
                                   (REPEAT CONJ_TAC))
                                (CONV_TAC
                                   (RAND_CONV (LAND_CONV ECGROUP_POW_CONV))))
                             (REWRITE_TAC [option_DISTINCT]);
                          ALL_TAC])
                       (SUBGOAL_THEN
                          `CC_25519 = group_mul curve25519_group h C_25519`
                          SUBST1_TAC))
                    [then_
                       (then_
                          (then_ (EXPAND_TAC "h")
                             (REWRITE_TAC [C_25519; CC_25519]))
                          (CONV_TAC (RAND_CONV ECGROUP_MUL_CONV))) REFL_TAC;
                    ALL_TAC])
                 (W
                    ((o)
                       ((o)
                          ((o) MP_TAC
                             (PART_MATCH ((o) lhand rand)
                                GROUP_ELEMENT_ORDER_MUL_EQ)) lhand) snd)))
              (ASM_REWRITE_TAC [GROUP_ELEMENT_ORDER_CURVE25519_C25519]))
           (DISCH_THEN MATCH_MP_TAC))
        (REWRITE_TAC [GENERATOR_IN_GROUP_CARRIER_CURVE25519])) CONJ_TAC)
  [then_
     (then_ (then_ (EXPAND_TAC "h") (REWRITE_TAC [C_25519]))
        (CONV_TAC (BINOP_CONV ECGROUP_MUL_CONV))) REFL_TAC;
  then_ (REWRITE_TAC [n_25519]) (CONV_TAC COPRIME_CONV)];
|miz}));;

let SIZE_CURVE25519_GROUP = Miz3_inline.prove
 (`group_carrier curve25519_group HAS_SIZE (8 * n_25519)`,
  ("@binding:EC/curve25519.ml:177:4:SIZE_CURVE25519_GROUP:0", {miz|group_carrier curve25519_group HAS_SIZE 8 * n_25519 by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (then_
                                      (REWRITE_TAC
                                         [HAS_SIZE;
                                         FINITE_GROUP_CARRIER_CURVE25519])
                                      (MP_TAC
                                         (ISPECL
                                            [`curve25519_group`;
                                            `CC_25519`]
                                            GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER)))
                                   (REWRITE_TAC
                                      [FINITE_GROUP_CARRIER_CURVE25519;
                                      FULLGENERATOR_IN_GROUP_CARRIER_CURVE25519]))
                                (REWRITE_TAC
                                   [divides;
                                   LEFT_IMP_EXISTS_THM;
                                   GROUP_ELEMENT_ORDER_CURVE25519_CC25519]))
                             (X_GEN_TAC `d:num`))
                          (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
                             (ARITH_RULE
                                `d = 0 \/ d = 1 \/ 2 <= d`)))
                       (ASM_SIMP_TAC
                          [CARD_EQ_0;
                          FINITE_GROUP_CARRIER_CURVE25519;
                          MULT_CLAUSES;
                          GROUP_CARRIER_NONEMPTY]))
                    (MATCH_MP_TAC
                       (ARITH_RULE
                          `s < 16 * n /\ 2 * n <= d * n ==> s = (8 * n) * d ==> x = 8 * n`)))
                 (REWRITE_TAC [LE_MULT_RCANCEL; n_25519; ARITH_EQ]))
              (ASM_REWRITE_TAC [GSYM n_25519; CURVE25519_GROUP]))
           (W
              ((o)
                 ((o)
                    ((o) MP_TAC
                       (PART_MATCH ((o) lhand rand)
                          CARD_BOUND_MONTGOMERY_CURVE)) lhand) snd)))
        (REWRITE_TAC [FIELD_INTEGER_MOD_RING; PRIME_P25519]))
     (SIMP_TAC
        [FINITE_INTEGER_MOD_RING;
        CARD_INTEGER_MOD_RING;
        IN_INTEGER_MOD_RING_CARRIER;
        n_25519;
        p_25519;
        INTEGER_MOD_RING;
        A_25519;
        INT_OF_NUM_CLAUSES;
        ARITH_EQ])) ARITH_TAC;
|miz}));;

let GENERATED_CURVE25519_GROUP = Miz3_inline.prove
 (`subgroup_generated curve25519_group {CC_25519} = curve25519_group`,
  ("@binding:EC/curve25519.ml:202:4:GENERATED_CURVE25519_GROUP:0", {miz|subgroup_generated curve25519_group {CC_25519} = curve25519_group
proof
  group_element_order curve25519_group CC_25519 =
  CARD (group_carrier curve25519_group) [sufficient] by REWRITE_TAC
    [GROUP_ELEMENT_ORDER_CURVE25519_CC25519;
    REWRITE_RULE [HAS_SIZE] SIZE_CURVE25519_GROUP];
qed by SIMP_TAC
  [SUBGROUP_GENERATED_ELEMENT_ORDER;
  FULLGENERATOR_IN_GROUP_CARRIER_CURVE25519;
  FINITE_GROUP_CARRIER_CURVE25519], sufficient;
|miz}));;

let CYCLIC_CURVE25519_GROUP = Miz3_inline.prove
 (`cyclic_group curve25519_group`,
  ("@binding:EC/curve25519.ml:210:4:CYCLIC_CURVE25519_GROUP:0", {miz|cyclic_group curve25519_group by MESON_TAC [CYCLIC_GROUP_ALT; GENERATED_CURVE25519_GROUP];
|miz}));;

let ABELIAN_CURVE25519_GROUP = Miz3_inline.prove
 (`abelian_group curve25519_group`,
  ("@binding:EC/curve25519.ml:214:4:ABELIAN_CURVE25519_GROUP:0", {miz|abelian_group curve25519_group by MESON_TAC [CYCLIC_CURVE25519_GROUP; CYCLIC_IMP_ABELIAN_GROUP];
|miz}));;

(* ========================================================================= *)
(* The GM/T 0003.1 SM2 elliptic curve for commercial cryptography.           *)
(* ========================================================================= *)

needs "EC/weierstrass.ml";;
needs "EC/excluderoots.ml";;
needs "EC/computegroup.ml";;

add_curve weierstrass_curve;;
add_curveneg weierstrass_neg;;
add_curveadd weierstrass_add;;

(* ------------------------------------------------------------------------- *)
(* The curve parameters, with a = -3 assumed.                                *)
(* ------------------------------------------------------------------------- *)

(*** Taken from Table 11 in section 5.2.9 of
https://trustedcomputinggroup.org/wp-content/uploads/TCGAlgorithmRegistry_Rev01.15.pdf
*** except we just consider a = -3 modulo the prime so don't represent it explicitly.
***)

let p_sm2 = new_definition `p_sm2 = 0xFFFFFFFEFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF`;;
let n_sm2 = new_definition `n_sm2 = 0xFFFFFFFEFFFFFFFFFFFFFFFFFFFFFFFF7203DF6B21C6052B53BBF40939D54123`;;
let b_sm2 = new_definition `b_sm2 = 0x28E9FA9E9D9F5E344D5A9E4BCF6509A7F39789F515AB8F92DDBCBD414D940E93`;;
let g_sm2 = new_definition `g_sm2 = SOME(&0x32C4AE2C1F1981195F9904466A39C9948FE30BBFF2660BE1715A4589334C74C7:int,&0xBC3736A2F4F6779C59BDCEE36B692153D0A9877CC62A474002DF32E52139F0A0:int)`;;

let ccsm2 = define
 `ccsm2 =
    (integer_mod_ring p_sm2,
     ring_neg (integer_mod_ring p_sm2) (&3),
     &b_sm2:int)`;;

(* ------------------------------------------------------------------------- *)
(* Primality of the field characteristic and group order.                    *)
(* ------------------------------------------------------------------------- *)

let P_SM2 = Miz3_inline.prove
 (`p_sm2 = 2 EXP 256 - 2 EXP 224 - 2 EXP 96 + 2 EXP 64 - 1`,
  ("@binding:EC/ccsm2.ml:37:4:P_SM2:0", {miz|p_sm2 = 2 EXP 256 - 2 EXP 224 - 2 EXP 96 + 2 EXP 64 - 1 by (REWRITE_TAC [p_sm2] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let PRIME_PSM2 = time Miz3_inline.prove
 (`prime p_sm2`,
  ("@binding:EC/ccsm2.ml:41:4:PRIME_PSM2:0", {miz|prime p_sm2
proof
  prime
  115792089210356248756420345214020892766250353991924191454421193933289684991999 [sufficient] by (o) CONV_TAC PRIME_RULE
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
    "43";
    "53";
    "61";
    "67";
    "71";
    "73";
    "79";
    "97";
    "101";
    "103";
    "137";
    "241";
    "337";
    "367";
    "571";
    "743";
    "769";
    "823";
    "1213";
    "1447";
    "2273";
    "2473";
    "4547";
    "5303";
    "5711";
    "30223";
    "34511";
    "54983";
    "71209";
    "179429";
    "363761";
    "3079049";
    "6158099";
    "8214737";
    "3017783777";
    "348253387243";
    "4641351449027";
    "417514796639753";
    "4773264379806847";
    "66013261729388519804782124120027";
    "115792089210356248756420345214020892766250353991924191454421193933289684991999"];
qed by REWRITE_TAC [p_sm2], sufficient;
|miz}));;

let PRIME_NSM2 = time Miz3_inline.prove
 (`prime n_sm2`,
  ("@binding:EC/ccsm2.ml:54:4:PRIME_NSM2:0", {miz|prime n_sm2
proof
  prime
  115792089210356248756420345214020892766061623724957744567843809356293439045923 [sufficient] by (o) CONV_TAC PRIME_RULE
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
    "41";
    "43";
    "53";
    "59";
    "61";
    "71";
    "79";
    "83";
    "89";
    "101";
    "103";
    "127";
    "179";
    "181";
    "233";
    "251";
    "359";
    "431";
    "719";
    "1013";
    "3037";
    "3049";
    "4957";
    "5801";
    "7759";
    "12149";
    "14057";
    "84163";
    "110899";
    "9061163";
    "10042883";
    "17965699";
    "107615843";
    "117774739";
    "1413296869";
    "2566129871";
    "2368433183657";
    "5636460199499";
    "101456283590983";
    "3258964060712033";
    "18120927127286907576013935251791662753637";
    "125197554539772723432468576818475380947471091418362477724521";
    "115792089210356248756420345214020892766061623724957744567843809356293439045923"];
qed by REWRITE_TAC [n_sm2], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group and proof of its key properties.            *)
(* ------------------------------------------------------------------------- *)

let sm2_group = define
 `sm2_group =
   weierstrass_group
    (integer_mod_ring p_sm2,
     ring_neg (integer_mod_ring p_sm2) (&3),
     &b_sm2)`;;

let SM2_GROUP = Miz3_inline.prove
 (`group_carrier sm2_group =
     weierstrass_curve
      (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2) /\
   group_id sm2_group =
     NONE /\
   group_inv sm2_group =
     weierstrass_neg
      (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2) /\
   group_mul sm2_group =
     weierstrass_add
      (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2)`,
  ("@binding:EC/ccsm2.ml:79:4:SM2_GROUP:0", {miz|group_carrier sm2_group =
weierstrass_curve
(integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2) /\
group_id sm2_group = NONE /\
group_inv sm2_group =
weierstrass_neg
(integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2) /\
group_mul sm2_group =
weierstrass_add
(integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2)
proof
  ~(115792089210356248756420345214020892766250353991924191454421193933289684991999 =
    2) /\
  ~(115792089210356248756420345214020892766250353991924191454421193933289684991999 =
    3) /\
  ring_neg
  (integer_mod_ring
  115792089210356248756420345214020892766250353991924191454421193933289684991999)
  (&3) IN
  ring_carrier
  (integer_mod_ring
  115792089210356248756420345214020892766250353991924191454421193933289684991999) /\
  &18505919022281880113072981827955639221458448578012075254857346196103069175443 IN
  ring_carrier
  (integer_mod_ring
  115792089210356248756420345214020892766250353991924191454421193933289684991999) /\
  ~(ring_add
    (integer_mod_ring
    115792089210356248756420345214020892766250353991924191454421193933289684991999)
    (ring_mul
     (integer_mod_ring
     115792089210356248756420345214020892766250353991924191454421193933289684991999)
     (ring_of_num
      (integer_mod_ring
      115792089210356248756420345214020892766250353991924191454421193933289684991999)
     4)
    (ring_pow
     (integer_mod_ring
     115792089210356248756420345214020892766250353991924191454421193933289684991999)
     (ring_neg
      (integer_mod_ring
      115792089210356248756420345214020892766250353991924191454421193933289684991999)
     (&3))
    3))
    (ring_mul
     (integer_mod_ring
     115792089210356248756420345214020892766250353991924191454421193933289684991999)
     (ring_of_num
      (integer_mod_ring
      115792089210356248756420345214020892766250353991924191454421193933289684991999)
     27)
    (ring_pow
     (integer_mod_ring
     115792089210356248756420345214020892766250353991924191454421193933289684991999)
     (&18505919022281880113072981827955639221458448578012075254857346196103069175443)
    2)) =
    ring_0
    (integer_mod_ring
    115792089210356248756420345214020892766250353991924191454421193933289684991999)) [sufficient4] by (SIMP_TAC [INTEGER_MOD_RING_CLAUSES; ARITH; IN_ELIM_THM] THEN CONV_TAC INT_REDUCE_CONV);
  ~(p_sm2 = 2) /\
  ~(p_sm2 = 3) /\
  ring_neg (integer_mod_ring p_sm2) (&3) IN
  ring_carrier (integer_mod_ring p_sm2) /\
  &b_sm2 IN ring_carrier (integer_mod_ring p_sm2) /\
  weierstrass_nonsingular
  (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2) [sufficient3] by REWRITE_TAC [p_sm2; b_sm2; weierstrass_nonsingular], sufficient4;
  field (integer_mod_ring p_sm2) /\
  ~(ring_char (integer_mod_ring p_sm2) = 2) /\
  ~(ring_char (integer_mod_ring p_sm2) = 3) /\
  ring_neg (integer_mod_ring p_sm2) (&3) IN
  ring_carrier (integer_mod_ring p_sm2) /\
  &b_sm2 IN ring_carrier (integer_mod_ring p_sm2) /\
  weierstrass_nonsingular
  (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2) [sufficient2] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_PSM2], sufficient3;
  group_carrier
  (weierstrass_group
  (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2)) =
  weierstrass_curve
  (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2) /\
  group_id
  (weierstrass_group
  (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2)) =
  NONE /\
  group_inv
  (weierstrass_group
  (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2)) =
  weierstrass_neg
  (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2) /\
  group_mul
  (weierstrass_group
  (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2)) =
  weierstrass_add
  (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2) [sufficient] by MATCH_MP_TAC WEIERSTRASS_GROUP, sufficient2;
qed by REWRITE_TAC [sm2_group], sufficient;
|miz}));;

add_ecgroup [p_sm2; b_sm2] SM2_GROUP;;

let NO_ROOTS_SM2 = Miz3_inline.prove
 (`!x:int. ~((x pow 3 - &3 * x + &b_sm2 == &0) (mod &p_sm2))`,
  ("@binding:EC/ccsm2.ml:100:4:NO_ROOTS_SM2:0", {miz|!(x:int).
    ~((int_add:int->int->int)
      ((int_sub:int->int->int) ((int_pow:int->num->int) (x:int) 3)
      ((int_mul:int->int->int) ((int_of_num:num->int)3) (x:int)))
      ((int_of_num:num->int)(b_sm2:num)) ==
      (int_of_num:num->int)0)
     ((int_mod:int->int->int->bool) ((int_of_num:num->int)(p_sm2:num))) [1] by EXCLUDE_MODULAR_CUBIC_ROOTS_TAC PRIME_PSM2 [p_sm2; b_sm2];
|miz}));;

let GENERATOR_IN_GROUP_CARRIER_SM2 = Miz3_inline.prove
 (`g_sm2 IN group_carrier sm2_group`,
  ("@binding:EC/ccsm2.ml:104:4:GENERATOR_IN_GROUP_CARRIER_SM2:0", {miz|g_sm2 IN group_carrier sm2_group by (REWRITE_TAC [g_sm2] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_SM2 = Miz3_inline.prove
 (`group_element_order sm2_group g_sm2 = n_sm2`,
  ("@binding:EC/ccsm2.ml:108:4:GROUP_ELEMENT_ORDER_SM2:0", {miz|(group_element_order:((int#int)option)group->(int#int)option->num)
(sm2_group:((int#int)option)group)
(g_sm2:(int#int)option) =
(n_sm2:num) [1]
proof
  (NONE:(int#int)option) = (NONE:(int#int)option) [2] by REFL_TAC;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (sm2_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)22963146547237050559479531362550074578802567295341616970375194840604139615431,
   (int_of_num:num->int)85132369209828568825618990617112496413088388631904505083283536607588877201568))
  115792089210356248756420345214020892766061623724957744567843809356293439045923 =
  (NONE:(int#int)option) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV ECGROUP_POW_CONV)),2;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (sm2_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)22963146547237050559479531362550074578802567295341616970375194840604139615431,
   (int_of_num:num->int)85132369209828568825618990617112496413088388631904505083283536607588877201568))
  (n_sm2:num) =
  (NONE:(int#int)option) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [n_sm2]),3;
  ~((g_sm2:(int#int)option) =
    (group_id:((int#int)option)group->(int#int)option)
    (sm2_group:((int#int)option)group)) /\
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (sm2_group:((int#int)option)group)
  (g_sm2:(int#int)option)
  (n_sm2:num) =
  (group_id:((int#int)option)group->(int#int)option)
  (sm2_group:((int#int)option)group) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [g_sm2; el 1 (CONJUNCTS SM2_GROUP); option_DISTINCT]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [GROUP_ELEMENT_ORDER_UNIQUE_PRIME;
  GENERATOR_IN_GROUP_CARRIER_SM2;
  PRIME_NSM2]),5;
|miz}));;

let FINITE_GROUP_CARRIER_SM2 = Miz3_inline.prove
 (`FINITE(group_carrier sm2_group)`,
  ("@binding:EC/ccsm2.ml:116:4:FINITE_GROUP_CARRIER_SM2:0", {miz|FINITE (group_carrier sm2_group)
proof
  ~(p_sm2 = 0) [sufficient3] by (REWRITE_TAC [p_sm2] THEN CONV_TAC NUM_REDUCE_CONV);
  field (integer_mod_ring p_sm2) /\
  FINITE (ring_carrier (integer_mod_ring p_sm2)) [sufficient2] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING; PRIME_PSM2], sufficient3;
  FINITE
  (weierstrass_curve
  (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2)) [sufficient] by MATCH_MP_TAC FINITE_WEIERSTRASS_CURVE, sufficient2;
qed by REWRITE_TAC [SM2_GROUP], sufficient;
|miz}));;

let SIZE_SM2_GROUP = Miz3_inline.prove
 (`group_carrier sm2_group HAS_SIZE n_sm2`,
  ("@binding:EC/ccsm2.ml:122:4:SIZE_SM2_GROUP:0", {miz|group_carrier sm2_group HAS_SIZE n_sm2
proof
  exists a.
      FINITE (group_carrier sm2_group) /\
      CARD (group_carrier sm2_group) < 3 * n_sm2 /\
      (forall x.
           x IN group_carrier sm2_group /\ group_inv sm2_group x = x
           ==> x = group_id sm2_group) /\
      a IN group_carrier sm2_group /\
      group_element_order sm2_group a = n_sm2 [sufficient]
  proof
    take g_sm2;
    CARD
    (weierstrass_curve
    (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2)) <
    3 * n_sm2 /\
    (forall x.
         x IN
         weierstrass_curve
         (integer_mod_ring p_sm2,
          ring_neg (integer_mod_ring p_sm2) (&3),
          &b_sm2) /\
         weierstrass_neg
         (integer_mod_ring p_sm2,
          ring_neg (integer_mod_ring p_sm2) (&3),
          &b_sm2)
         x =
         x
         ==> x = NONE) [sufficient3]
    proof
      thus CARD
      (weierstrass_curve
      (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2)) <
      3 * n_sm2
      proof
        ~(p_sm2 = 0) [first2] by (REWRITE_TAC [p_sm2] THEN CONV_TAC NUM_REDUCE_CONV);
        CARD
        (weierstrass_curve
        (integer_mod_ring p_sm2,ring_neg (integer_mod_ring p_sm2) (&3),&b_sm2)) <=
        2 * CARD (ring_carrier (integer_mod_ring p_sm2)) + 1
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_sm2,
             ring_neg (integer_mod_ring p_sm2) (&3),
             &b_sm2)) <
            3 * n_sm2 [second2]
        proof
          231584178420712497512840690428041785532500707983848382908842387866579369983999 <
          3 * n_sm2 [sufficient25] by (REWRITE_TAC [n_sm2] THEN CONV_TAC NUM_REDUCE_CONV);
          2 * CARD (ring_carrier (integer_mod_ring p_sm2)) + 1 < 3 * n_sm2 [sufficient24] by SIMP_TAC [CARD_INTEGER_MOD_RING; p_sm2; ARITH], sufficient25;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] LET_TRANS), sufficient24;
        (~(p_sm2 = 0)
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_sm2,
              ring_neg (integer_mod_ring p_sm2) (&3),
              &b_sm2)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_sm2)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_sm2,
             ring_neg (integer_mod_ring p_sm2) (&3),
             &b_sm2)) <
            3 * n_sm2 [sufficient23] by ANTS_TAC, first2, second2;
        (prime p_sm2 /\ ~(p_sm2 = 0)
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_sm2,
              ring_neg (integer_mod_ring p_sm2) (&3),
              &b_sm2)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_sm2)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_sm2,
             ring_neg (integer_mod_ring p_sm2) (&3),
             &b_sm2)) <
            3 * n_sm2 [sufficient22] by REWRITE_TAC [PRIME_PSM2], sufficient23;
        (field (integer_mod_ring p_sm2) /\
         FINITE (ring_carrier (integer_mod_ring p_sm2))
         ==> CARD
             (weierstrass_curve
             (integer_mod_ring p_sm2,
              ring_neg (integer_mod_ring p_sm2) (&3),
              &b_sm2)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_sm2)) + 1)
        ==> CARD
            (weierstrass_curve
            (integer_mod_ring p_sm2,
             ring_neg (integer_mod_ring p_sm2) (&3),
             &b_sm2)) <
            3 * n_sm2 [sufficient21] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING], sufficient22;
      qed by W
        ((o)
           ((o)
              ((o) MP_TAC
                 (PART_MATCH ((o) lhand rand) CARD_BOUND_WEIERSTRASS_CURVE)) lhand)
           snd), sufficient21;
      thus forall x.
          x IN
          weierstrass_curve
          (integer_mod_ring p_sm2,
           ring_neg (integer_mod_ring p_sm2) (&3),
           &b_sm2) /\
          weierstrass_neg
          (integer_mod_ring p_sm2,
           ring_neg (integer_mod_ring p_sm2) (&3),
           &b_sm2)
          x =
          x
          ==> x = NONE
      proof
        now [sufficient6]
          let x y be int;
          thus ~((x IN ring_carrier (integer_mod_ring p_sm2) /\
             y IN ring_carrier (integer_mod_ring p_sm2) /\
             ring_pow (integer_mod_ring p_sm2) y 2 =
             ring_add (integer_mod_ring p_sm2)
             (ring_pow (integer_mod_ring p_sm2) x 3)
             (ring_add (integer_mod_ring p_sm2)
              (ring_mul (integer_mod_ring p_sm2)
               (ring_neg (integer_mod_ring p_sm2) (&3))
              x)
             (&b_sm2))) /\
            SOME (x,ring_neg (integer_mod_ring p_sm2) y) = SOME (x,y))
          proof
            ~(((&0 <= x /\
                x <
                &115792089210356248756420345214020892766250353991924191454421193933289684991999) /\
               (&0 <= y /\
                y <
                &115792089210356248756420345214020892766250353991924191454421193933289684991999) /\
               y pow 2 rem
               &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
               (x pow 3 + -- &3 * x + &b_sm2) rem
               &115792089210356248756420345214020892766250353991924191454421193933289684991999) /\
              --y rem
              &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
              y) [sufficient11]
            proof
              cases;
              suppose y = &0 [case_hyp];
                now [sufficient14]
                  assume &0 <= x [hyp];
                  assume x <
                  &115792089210356248756420345214020892766250353991924191454421193933289684991999 [hyp2];
                  thus (x pow 3 + -- &3 * x + &b_sm2) rem
                  &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
                  &0
                  ==> false
                  proof
                    ~(x pow 3 - &3 * x + &b_sm2 == &0) (mod &p_sm2)
                    ==> (x pow 3 + -- &3 * x + &b_sm2) rem
                        &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
                        &0
                    ==> false [sufficient15] by REWRITE_TAC [INT_ARITH `y - &3 * x + b:int = y + (-- &3) * x + b`; GSYM INT_REM_EQ; p_sm2; INT_REM_ZERO];
                  qed by MP_TAC (SPEC `x:int` NO_ROOTS_SM2), case_hyp, hyp, hyp2, sufficient15;
                end;
                ~((&0 <= x /\
                   x <
                   &115792089210356248756420345214020892766250353991924191454421193933289684991999) /\
                  &0 =
                  (x pow 3 + -- &3 * x + &b_sm2) rem
                  &115792089210356248756420345214020892766250353991924191454421193933289684991999) [sufficient13] by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ((o) MP_TAC SYM)), case_hyp, sufficient14;
                ~((((&0 :int) <= x /\
                    x <
                    &115792089210356248756420345214020892766250353991924191454421193933289684991999) /\
                   ((&0 :int) <= (&0 :int) /\
                    (&0 :int) <
                    &115792089210356248756420345214020892766250353991924191454421193933289684991999) /\
                   (&0 :int) pow 2 rem
                   &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
                   (x pow 3 + -- &3 * x + &b_sm2) rem
                   &115792089210356248756420345214020892766250353991924191454421193933289684991999) /\
                  -- (&0 :int) rem
                  &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
                  (&0 :int)) [sufficient12] by CONV_TAC INT_REDUCE_CONV, case_hyp, sufficient13;
              qed by ASM_REWRITE_TAC [], case_hyp, sufficient12;
              suppose ~(y = &0) [case_hyp2];
                now [sufficient16]
                  assume &0 <= x [hyp3];
                  assume x <
                  &115792089210356248756420345214020892766250353991924191454421193933289684991999 [hyp4];
                  assume &0 <= y [hyp5];
                  assume y <
                  &115792089210356248756420345214020892766250353991924191454421193933289684991999 [hyp6];
                  assume y pow 2 rem
                  &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
                  (x pow 3 + -- &3 * x + &b_sm2) rem
                  &115792089210356248756420345214020892766250353991924191454421193933289684991999 [hyp7];
                  assume --y rem
                  &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
                  y [hyp8];
                  thus false
                  proof
                    y rem
                    &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
                    y
                    ==> --y rem
                        &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
                        y rem
                        &115792089210356248756420345214020892766250353991924191454421193933289684991999 [fact] by MATCH_MP
                      (INT_ARITH
                         `--y rem p = y ==> y rem p = y ==> (--y rem p = y rem p)`), hyp8;
                    y rem
                    &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
                    y [first] by ASM_SIMP_TAC [INT_REM_LT], case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                    --y rem
                    &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
                    y rem
                    &115792089210356248756420345214020892766250353991924191454421193933289684991999
                    ==> false [second]
                    proof
                      ~(&115792089210356248756420345214020892766250353991924191454421193933289684991999 divides
                        y) [sufficient20] by (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE)) THEN ASM_INT_ARITH_TAC), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                      (coprime
                       (&2,
                        &115792089210356248756420345214020892766250353991924191454421193933289684991999)
                       ==> &115792089210356248756420345214020892766250353991924191454421193933289684991999 divides
                           y)
                      ==> false [sufficient19] by REWRITE_TAC [GSYM num_coprime; ARITH; COPRIME_2], sufficient20;
                      ~(&115792089210356248756420345214020892766250353991924191454421193933289684991999 divides
                        &2 * y) [sufficient18] by DISCH_THEN
                        ((o) MP_TAC
                           (MATCH_MP
                              (INTEGER_RULE
                                 `p divides (a * b:int) ==> coprime(a,p) ==> p divides b`))), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient19;
                    qed by REWRITE_TAC
                      [INT_REM_EQ;
                      INTEGER_RULE `(--y:int == y) (mod p) <=> p divides (&2 * y)`], sufficient18;
                    (y rem
                     &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
                     y
                     ==> --y rem
                         &115792089210356248756420345214020892766250353991924191454421193933289684991999 =
                         y rem
                         &115792089210356248756420345214020892766250353991924191454421193933289684991999)
                    ==> false [sufficient17] by ANTS_TAC, case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first, second;
                  qed by MATCH_MP_TAC, sufficient17, fact;
                end;
              qed by STRIP_TAC, case_hyp2, sufficient16;
            end;
            ~((((&115792089210356248756420345214020892766250353991924191454421193933289684991999 :int) =
                &0 \/
                &0 <= x /\
                x <
                (&115792089210356248756420345214020892766250353991924191454421193933289684991999 :int)) /\
               ((&115792089210356248756420345214020892766250353991924191454421193933289684991999 :int) =
                &0 \/
                &0 <= y /\
                y <
                (&115792089210356248756420345214020892766250353991924191454421193933289684991999 :int)) /\
               y pow 2 rem
               (&115792089210356248756420345214020892766250353991924191454421193933289684991999 :int) =
               (x pow 3 + -- &3 * x + &b_sm2) rem
               (&115792089210356248756420345214020892766250353991924191454421193933289684991999 :int)) /\
              --y rem
              (&115792089210356248756420345214020892766250353991924191454421193933289684991999 :int) =
              y) [sufficient10] by CONV_TAC INT_REDUCE_CONV, sufficient11;
            ~(((&p_sm2 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_sm2) /\
               (&p_sm2 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_sm2) /\
               y pow 2 rem &p_sm2 = (x pow 3 + -- &3 * x + &b_sm2) rem &p_sm2) /\
              x,--y rem &p_sm2 = x,y) [sufficient9] by REWRITE_TAC [p_sm2; PAIR_EQ], sufficient10;
            ~(((&p_sm2 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_sm2) /\
               (&p_sm2 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_sm2) /\
               y pow 2 rem &p_sm2 =
               (x pow 3 rem &p_sm2 +
                ((-- &3 rem &p_sm2 * x) rem &p_sm2 + &b_sm2) rem &p_sm2) rem
               &p_sm2) /\
              x,--y rem &p_sm2 = x,y) [sufficient8] by CONV_TAC INT_REM_DOWN_CONV, sufficient9;
            ~((x IN ring_carrier (integer_mod_ring p_sm2) /\
               y IN ring_carrier (integer_mod_ring p_sm2) /\
               ring_pow (integer_mod_ring p_sm2) y 2 =
               ring_add (integer_mod_ring p_sm2)
               (ring_pow (integer_mod_ring p_sm2) x 3)
               (ring_add (integer_mod_ring p_sm2)
                (ring_mul (integer_mod_ring p_sm2)
                 (ring_neg (integer_mod_ring p_sm2) (&3))
                x)
               (&b_sm2))) /\
              x,ring_neg (integer_mod_ring p_sm2) y = x,y) [sufficient7] by REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES], sufficient8;
          qed by REWRITE_TAC [option_INJ], sufficient7;
        end;
        forall p1 p2.
            ~((p1 IN ring_carrier (integer_mod_ring p_sm2) /\
               p2 IN ring_carrier (integer_mod_ring p_sm2) /\
               ring_pow (integer_mod_ring p_sm2) p2 2 =
               ring_add (integer_mod_ring p_sm2)
               (ring_pow (integer_mod_ring p_sm2) p1 3)
               (ring_add (integer_mod_ring p_sm2)
                (ring_mul (integer_mod_ring p_sm2)
                 (ring_neg (integer_mod_ring p_sm2) (&3))
                p1)
               (&b_sm2))) /\
              SOME (p1,ring_neg (integer_mod_ring p_sm2) p2) = SOME (p1,p2)) [sufficient5] by MAP_EVERY X_GEN_TAC [`x:int`; `y:int`], sufficient6;
        forall p1 p2.
            weierstrass_curve
            (integer_mod_ring p_sm2,
             ring_neg (integer_mod_ring p_sm2) (&3),
             &b_sm2)
            (SOME (p1,p2)) /\
            weierstrass_neg
            (integer_mod_ring p_sm2,
             ring_neg (integer_mod_ring p_sm2) (&3),
             &b_sm2)
            (SOME (p1,p2)) =
            SOME (p1,p2)
            ==> SOME (p1,p2) = NONE [sufficient4] by REWRITE_TAC [weierstrass_curve; weierstrass_neg; option_DISTINCT], sufficient5;
      qed by REWRITE_TAC [FORALL_OPTION_THM; IN; FORALL_PAIR_THM], sufficient4;
    end;
    CARD (group_carrier sm2_group) < 3 * n_sm2 /\
    (forall x.
         x IN group_carrier sm2_group /\ group_inv sm2_group x = x
         ==> x = group_id sm2_group) [sufficient2] by REWRITE_TAC [SM2_GROUP], sufficient3;
  qed by REWRITE_TAC
    [GENERATOR_IN_GROUP_CARRIER_SM2;
    GROUP_ELEMENT_ORDER_SM2;
    FINITE_GROUP_CARRIER_SM2], sufficient2;
qed by MATCH_MP_TAC GROUP_ADHOC_ORDER_UNIQUE_LEMMA, sufficient;
|miz}));;

let SM2_GROUP_ORDER = Miz3_inline.prove
 (`CARD(group_carrier sm2_group) = n_sm2`,
  ("@binding:EC/ccsm2.ml:159:4:SM2_GROUP_ORDER:0", {miz|CARD (group_carrier sm2_group) = n_sm2 by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] SIZE_SM2_GROUP];
|miz}));;

let SM2_GROUP_ELEMENT_ORDER = Miz3_inline.prove
 (`!P. P IN group_carrier sm2_group
       ==> group_element_order sm2_group P =
           if P = group_id sm2_group then 1 else n_sm2`,
  ("@binding:EC/ccsm2.ml:163:4:SM2_GROUP_ELEMENT_ORDER:0", {miz|forall P.
    P IN group_carrier sm2_group
    ==> group_element_order sm2_group P =
        (if P = group_id sm2_group then 1 else n_sm2) by MESON_TAC [SIZE_SM2_GROUP; HAS_SIZE; GROUP_ELEMENT_ORDER_PRIME; PRIME_NSM2];
|miz}));;

let GENERATED_SM2_GROUP = Miz3_inline.prove
 (`subgroup_generated sm2_group {g_sm2} = sm2_group`,
  ("@binding:EC/ccsm2.ml:169:4:GENERATED_SM2_GROUP:0", {miz|subgroup_generated sm2_group {g_sm2} = sm2_group
proof
  group_element_order sm2_group g_sm2 = CARD (group_carrier sm2_group) [sufficient] by REWRITE_TAC [GROUP_ELEMENT_ORDER_SM2; REWRITE_RULE [HAS_SIZE] SIZE_SM2_GROUP];
qed by SIMP_TAC
  [SUBGROUP_GENERATED_ELEMENT_ORDER;
  GENERATOR_IN_GROUP_CARRIER_SM2;
  FINITE_GROUP_CARRIER_SM2], sufficient;
|miz}));;

let CYCLIC_SM2_GROUP = Miz3_inline.prove
 (`cyclic_group sm2_group`,
  ("@binding:EC/ccsm2.ml:177:4:CYCLIC_SM2_GROUP:0", {miz|cyclic_group sm2_group by MESON_TAC [CYCLIC_GROUP_ALT; GENERATED_SM2_GROUP];
|miz}));;

let ABELIAN_SM2_GROUP = Miz3_inline.prove
 (`abelian_group sm2_group`,
  ("@binding:EC/ccsm2.ml:181:4:ABELIAN_SM2_GROUP:0", {miz|abelian_group sm2_group by MESON_TAC [CYCLIC_SM2_GROUP; CYCLIC_IMP_ABELIAN_GROUP];
|miz}));;

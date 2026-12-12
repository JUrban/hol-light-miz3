(* ========================================================================= *)
(* The SECG-recommended elliptic curve secp192k1.                            *)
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

let p_192k1 = define `p_192k1 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFEE37`;;
let n_192k1 = define `n_192k1 = 0xFFFFFFFFFFFFFFFFFFFFFFFE26F2FC170F69466A74DEFD8D`;;
let G_192K1 = define `G_192K1 = SOME(&0xDB4FF10EC057E9AE26B07D0280B7F4341DA5D1B1EAE06C7D:int,&0x9B2F2F6D9C5628A7844163D015BE86344082AA88D95E2F9D:int)`;;

(* ------------------------------------------------------------------------- *)
(* Primality of the field characteristic and group order.                    *)
(* ------------------------------------------------------------------------- *)

let P_192K1 = Miz3_inline.prove
 (`p_192k1 = 2 EXP 192 - 2 EXP 32 - 4553`,
  ("@binding:EC/secp192k1.ml:26:4:P_192K1:0", {miz|p_192k1 = 2 EXP 192 - 2 EXP 32 - 4553 by (REWRITE_TAC [p_192k1] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let P_192K1_ALT = Miz3_inline.prove
 (`p_192k1 =
   2 EXP 192 - 2 EXP 32 - 2 EXP 12 - 2 EXP 8 - 2 EXP 7 - 2 EXP 6 - 2 EXP 3 - 1`,
  ("@binding:EC/secp192k1.ml:30:4:P_192K1_ALT:0", {miz|p_192k1 =
2 EXP 192 -
2 EXP 32 -
2 EXP 12 -
2 EXP 8 -
2 EXP 7 -
2 EXP 6 -
2 EXP 3 -
1 by (REWRITE_TAC [p_192k1] THEN CONV_TAC NUM_REDUCE_CONV);
|miz}));;

let PRIME_P192K1 = time Miz3_inline.prove
 (`prime p_192k1`,
  ("@binding:EC/secp192k1.ml:35:4:PRIME_P192K1:0", {miz|prime p_192k1
proof
  prime 6277101735386680763835789423207666416102355444459739541047 [sufficient] by (o) CONV_TAC PRIME_RULE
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
    "43";
    "47";
    "61";
    "79";
    "103";
    "149";
    "193";
    "251";
    "281";
    "487";
    "563";
    "1559";
    "2473";
    "2683";
    "3119";
    "7057";
    "393721";
    "706151";
    "3651619";
    "8473813";
    "14606477";
    "2307823367";
    "11113956389";
    "16189543961";
    "138580737803";
    "1295233555201613";
    "10489845818524887021689201254173392444641"];
qed by REWRITE_TAC [p_192k1], sufficient;
|miz}));;

let PRIME_N192K1 = time Miz3_inline.prove
 (`prime n_192k1`,
  ("@binding:EC/secp192k1.ml:45:4:PRIME_N192K1:0", {miz|prime n_192k1
proof
  prime 6277101735386680763835789423061264271957123915200845512077 [sufficient] by (o) CONV_TAC PRIME_RULE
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
    "41";
    "59";
    "73";
    "83";
    "97";
    "137";
    "167";
    "443";
    "971";
    "2341";
    "4933";
    "11519";
    "29131";
    "54151";
    "169361";
    "444791";
    "445097";
    "552913";
    "815669";
    "866417";
    "1611297632578441";
    "31767070186748510944261247684750677";
    "434093022356392396149847294750353440317757907331";
    "143250697377609490729449607267616635304860109419231"];
qed by REWRITE_TAC [n_192k1], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group and proof of its key properties.            *)
(* ------------------------------------------------------------------------- *)

let p192k1_group = define
 `p192k1_group = weierstrass_group(integer_mod_ring p_192k1,&0,&3)`;;

let P192K1_GROUP = Miz3_inline.prove
 (`group_carrier p192k1_group =
     weierstrass_curve(integer_mod_ring p_192k1,&0,&3) /\
   group_id p192k1_group =
     NONE /\
   group_inv p192k1_group =
     weierstrass_neg(integer_mod_ring p_192k1,&0,&3) /\
   group_mul p192k1_group =
     weierstrass_add(integer_mod_ring p_192k1,&0,&3)`,
  ("@binding:EC/secp192k1.ml:63:4:P192K1_GROUP:0", {miz|group_carrier p192k1_group =
weierstrass_curve (integer_mod_ring p_192k1,&0,&3) /\
group_id p192k1_group = NONE /\
group_inv p192k1_group =
weierstrass_neg (integer_mod_ring p_192k1,&0,&3) /\
group_mul p192k1_group =
weierstrass_add (integer_mod_ring p_192k1,&0,&3)
proof
  ~(6277101735386680763835789423207666416102355444459739541047 = 2) /\
  ~(6277101735386680763835789423207666416102355444459739541047 = 3) /\
  &0 IN
  ring_carrier
  (integer_mod_ring
  6277101735386680763835789423207666416102355444459739541047) /\
  &3 IN
  ring_carrier
  (integer_mod_ring
  6277101735386680763835789423207666416102355444459739541047) /\
  ~(ring_add
    (integer_mod_ring
    6277101735386680763835789423207666416102355444459739541047)
    (ring_mul
     (integer_mod_ring
     6277101735386680763835789423207666416102355444459739541047)
     (ring_of_num
      (integer_mod_ring
      6277101735386680763835789423207666416102355444459739541047)
     4)
    (ring_pow
     (integer_mod_ring
     6277101735386680763835789423207666416102355444459739541047)
     (&0)
    3))
    (ring_mul
     (integer_mod_ring
     6277101735386680763835789423207666416102355444459739541047)
     (ring_of_num
      (integer_mod_ring
      6277101735386680763835789423207666416102355444459739541047)
     27)
    (ring_pow
     (integer_mod_ring
     6277101735386680763835789423207666416102355444459739541047)
     (&3)
    2)) =
    ring_0
    (integer_mod_ring
    6277101735386680763835789423207666416102355444459739541047)) [sufficient4] by (SIMP_TAC [INTEGER_MOD_RING_CLAUSES; ARITH; IN_ELIM_THM] THEN CONV_TAC INT_REDUCE_CONV);
  ~(p_192k1 = 2) /\
  ~(p_192k1 = 3) /\
  &0 IN ring_carrier (integer_mod_ring p_192k1) /\
  &3 IN ring_carrier (integer_mod_ring p_192k1) /\
  weierstrass_nonsingular (integer_mod_ring p_192k1,&0,&3) [sufficient3] by REWRITE_TAC [p_192k1; weierstrass_nonsingular], sufficient4;
  field (integer_mod_ring p_192k1) /\
  ~(ring_char (integer_mod_ring p_192k1) = 2) /\
  ~(ring_char (integer_mod_ring p_192k1) = 3) /\
  &0 IN ring_carrier (integer_mod_ring p_192k1) /\
  &3 IN ring_carrier (integer_mod_ring p_192k1) /\
  weierstrass_nonsingular (integer_mod_ring p_192k1,&0,&3) [sufficient2] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_P192K1], sufficient3;
  group_carrier (weierstrass_group (integer_mod_ring p_192k1,&0,&3)) =
  weierstrass_curve (integer_mod_ring p_192k1,&0,&3) /\
  group_id (weierstrass_group (integer_mod_ring p_192k1,&0,&3)) = NONE /\
  group_inv (weierstrass_group (integer_mod_ring p_192k1,&0,&3)) =
  weierstrass_neg (integer_mod_ring p_192k1,&0,&3) /\
  group_mul (weierstrass_group (integer_mod_ring p_192k1,&0,&3)) =
  weierstrass_add (integer_mod_ring p_192k1,&0,&3) [sufficient] by MATCH_MP_TAC WEIERSTRASS_GROUP, sufficient2;
qed by REWRITE_TAC [p192k1_group], sufficient;
|miz}));;

add_ecgroup [p_192k1] P192K1_GROUP;;

let NO_ROOTS_192K1 = Miz3_inline.prove
 (`!x:int. ~((x pow 3 + &3 == &0) (mod &p_192k1))`,
  ("@binding:EC/secp192k1.ml:81:4:NO_ROOTS_192K1:0", {miz|!(x:int).
    ~((int_add:int->int->int) ((int_pow:int->num->int) (x:int) 3)
      ((int_of_num:num->int)3) ==
      (int_of_num:num->int)0)
     ((int_mod:int->int->int->bool)
     ((int_of_num:num->int)(p_192k1:num))) [1] by EXCLUDE_MODULAR_CUBIC_ROOTS_TAC PRIME_P192K1 [p_192k1];
|miz}));;

let GENERATOR_IN_GROUP_CARRIER_192K1 = Miz3_inline.prove
 (`G_192K1 IN group_carrier p192k1_group`,
  ("@binding:EC/secp192k1.ml:85:4:GENERATOR_IN_GROUP_CARRIER_192K1:0", {miz|G_192K1 IN group_carrier p192k1_group by (REWRITE_TAC [G_192K1] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_G192K1 = Miz3_inline.prove
 (`group_element_order p192k1_group G_192K1 = n_192k1`,
  ("@binding:EC/secp192k1.ml:89:4:GROUP_ELEMENT_ORDER_G192K1:0", {miz|(group_element_order:((int#int)option)group->(int#int)option->num)
(p192k1_group:((int#int)option)group)
(G_192K1:(int#int)option) =
(n_192k1:num) [1]
proof
  (NONE:(int#int)option) = (NONE:(int#int)option) [2] by REFL_TAC;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p192k1_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)5377521262291226325198505011805525673063229037935769709693,
   (int_of_num:num->int)3805108391982600717572440947423858335415441070543209377693))
  6277101735386680763835789423061264271957123915200845512077 =
  (NONE:(int#int)option) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV ECGROUP_POW_CONV)),2;
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p192k1_group:((int#int)option)group)
  ((SOME:int#int->(int#int)option)
  ((int_of_num:num->int)5377521262291226325198505011805525673063229037935769709693,
   (int_of_num:num->int)3805108391982600717572440947423858335415441070543209377693))
  (n_192k1:num) =
  (NONE:(int#int)option) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [n_192k1]),3;
  ~((G_192K1:(int#int)option) =
    (group_id:((int#int)option)group->(int#int)option)
    (p192k1_group:((int#int)option)group)) /\
  (group_pow:((int#int)option)group->(int#int)option->num->(int#int)option)
  (p192k1_group:((int#int)option)group)
  (G_192K1:(int#int)option)
  (n_192k1:num) =
  (group_id:((int#int)option)group->(int#int)option)
  (p192k1_group:((int#int)option)group) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [G_192K1; el 1 (CONJUNCTS P192K1_GROUP); option_DISTINCT]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [GROUP_ELEMENT_ORDER_UNIQUE_PRIME;
  GENERATOR_IN_GROUP_CARRIER_192K1;
  PRIME_N192K1]),5;
|miz}));;

let FINITE_GROUP_CARRIER_P192K1 = Miz3_inline.prove
 (`FINITE(group_carrier p192k1_group)`,
  ("@binding:EC/secp192k1.ml:98:4:FINITE_GROUP_CARRIER_P192K1:0", {miz|FINITE (group_carrier p192k1_group)
proof
  ~(p_192k1 = 0) [sufficient3] by (REWRITE_TAC [p_192k1] THEN CONV_TAC NUM_REDUCE_CONV);
  field (integer_mod_ring p_192k1) /\
  FINITE (ring_carrier (integer_mod_ring p_192k1)) [sufficient2] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING; PRIME_P192K1], sufficient3;
  FINITE (weierstrass_curve (integer_mod_ring p_192k1,&0,&3)) [sufficient] by MATCH_MP_TAC FINITE_WEIERSTRASS_CURVE, sufficient2;
qed by REWRITE_TAC [P192K1_GROUP], sufficient;
|miz}));;

let SIZE_P192K1_GROUP = Miz3_inline.prove
 (`group_carrier p192k1_group HAS_SIZE n_192k1`,
  ("@binding:EC/secp192k1.ml:105:4:SIZE_P192K1_GROUP:0", {miz|group_carrier p192k1_group HAS_SIZE n_192k1
proof
  exists a.
      FINITE (group_carrier p192k1_group) /\
      CARD (group_carrier p192k1_group) < 3 * n_192k1 /\
      (forall x.
           x IN group_carrier p192k1_group /\
           group_inv p192k1_group x = x
           ==> x = group_id p192k1_group) /\
      a IN group_carrier p192k1_group /\
      group_element_order p192k1_group a = n_192k1 [sufficient]
  proof
    take G_192K1;
    CARD (weierstrass_curve (integer_mod_ring p_192k1,&0,&3)) < 3 * n_192k1 /\
    (forall x.
         x IN weierstrass_curve (integer_mod_ring p_192k1,&0,&3) /\
         weierstrass_neg (integer_mod_ring p_192k1,&0,&3) x = x
         ==> x = NONE) [sufficient3]
    proof
      thus CARD (weierstrass_curve (integer_mod_ring p_192k1,&0,&3)) < 3 * n_192k1
      proof
        ~(p_192k1 = 0) [first2] by (REWRITE_TAC [p_192k1] THEN CONV_TAC NUM_REDUCE_CONV);
        CARD (weierstrass_curve (integer_mod_ring p_192k1,&0,&3)) <=
        2 * CARD (ring_carrier (integer_mod_ring p_192k1)) + 1
        ==> CARD (weierstrass_curve (integer_mod_ring p_192k1,&0,&3)) <
            3 * n_192k1 [second2]
        proof
          12554203470773361527671578846415332832204710888919479082095 <
          3 * n_192k1 [sufficient25] by (REWRITE_TAC [n_192k1] THEN CONV_TAC NUM_REDUCE_CONV);
          2 * CARD (ring_carrier (integer_mod_ring p_192k1)) + 1 < 3 * n_192k1 [sufficient24] by SIMP_TAC [CARD_INTEGER_MOD_RING; p_192k1; ARITH], sufficient25;
        qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] LET_TRANS), sufficient24;
        (~(p_192k1 = 0)
         ==> CARD (weierstrass_curve (integer_mod_ring p_192k1,&0,&3)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_192k1)) + 1)
        ==> CARD (weierstrass_curve (integer_mod_ring p_192k1,&0,&3)) <
            3 * n_192k1 [sufficient23] by ANTS_TAC, first2, second2;
        (prime p_192k1 /\ ~(p_192k1 = 0)
         ==> CARD (weierstrass_curve (integer_mod_ring p_192k1,&0,&3)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_192k1)) + 1)
        ==> CARD (weierstrass_curve (integer_mod_ring p_192k1,&0,&3)) <
            3 * n_192k1 [sufficient22] by REWRITE_TAC [PRIME_P192K1], sufficient23;
        (field (integer_mod_ring p_192k1) /\
         FINITE (ring_carrier (integer_mod_ring p_192k1))
         ==> CARD (weierstrass_curve (integer_mod_ring p_192k1,&0,&3)) <=
             2 * CARD (ring_carrier (integer_mod_ring p_192k1)) + 1)
        ==> CARD (weierstrass_curve (integer_mod_ring p_192k1,&0,&3)) <
            3 * n_192k1 [sufficient21] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING], sufficient22;
      qed by W
        ((o)
           ((o)
              ((o) MP_TAC
                 (PART_MATCH ((o) lhand rand) CARD_BOUND_WEIERSTRASS_CURVE)) lhand)
           snd), sufficient21;
      thus forall x.
          x IN weierstrass_curve (integer_mod_ring p_192k1,&0,&3) /\
          weierstrass_neg (integer_mod_ring p_192k1,&0,&3) x = x
          ==> x = NONE
      proof
        now [sufficient6]
          let x y be int;
          thus ~((x IN ring_carrier (integer_mod_ring p_192k1) /\
             y IN ring_carrier (integer_mod_ring p_192k1) /\
             ring_pow (integer_mod_ring p_192k1) y 2 =
             ring_add (integer_mod_ring p_192k1)
             (ring_pow (integer_mod_ring p_192k1) x 3)
             (ring_add (integer_mod_ring p_192k1)
              (ring_mul (integer_mod_ring p_192k1) (&0) x)
             (&3))) /\
            SOME (x,ring_neg (integer_mod_ring p_192k1) y) = SOME (x,y))
          proof
            ~(((&0 <= x /\
                x < &6277101735386680763835789423207666416102355444459739541047) /\
               (&0 <= y /\
                y < &6277101735386680763835789423207666416102355444459739541047) /\
               y pow 2 rem
               &6277101735386680763835789423207666416102355444459739541047 =
               (x pow 3 + &0 * x + &3) rem
               &6277101735386680763835789423207666416102355444459739541047) /\
              --y rem &6277101735386680763835789423207666416102355444459739541047 =
              y) [sufficient11]
            proof
              cases;
              suppose y = &0 [case_hyp];
                now [sufficient14]
                  assume &0 <= x [hyp];
                  assume x < &6277101735386680763835789423207666416102355444459739541047 [hyp2];
                  thus (x pow 3 + &0 * x + &3) rem
                  &6277101735386680763835789423207666416102355444459739541047 =
                  &0
                  ==> false
                  proof
                    ~(x pow 3 + &3 == &0) (mod &p_192k1)
                    ==> (x pow 3 + &0 * x + &3) rem
                        &6277101735386680763835789423207666416102355444459739541047 =
                        &0
                    ==> false [sufficient15] by REWRITE_TAC [INT_MUL_LZERO; INT_ADD_LID; GSYM INT_REM_EQ; p_192k1; INT_REM_ZERO];
                  qed by MP_TAC (SPEC `x:int` NO_ROOTS_192K1), case_hyp, hyp, hyp2, sufficient15;
                end;
                ~((&0 <= x /\
                   x < &6277101735386680763835789423207666416102355444459739541047) /\
                  &0 =
                  (x pow 3 + &0 * x + &3) rem
                  &6277101735386680763835789423207666416102355444459739541047) [sufficient13] by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ((o) MP_TAC SYM)), case_hyp, sufficient14;
                ~((((&0 :int) <= x /\
                    x < &6277101735386680763835789423207666416102355444459739541047) /\
                   ((&0 :int) <= (&0 :int) /\
                    (&0 :int) <
                    &6277101735386680763835789423207666416102355444459739541047) /\
                   (&0 :int) pow 2 rem
                   &6277101735386680763835789423207666416102355444459739541047 =
                   (x pow 3 + (&0 :int) * x + &3) rem
                   &6277101735386680763835789423207666416102355444459739541047) /\
                  -- (&0 :int) rem
                  &6277101735386680763835789423207666416102355444459739541047 =
                  (&0 :int)) [sufficient12] by CONV_TAC INT_REDUCE_CONV, case_hyp, sufficient13;
              qed by ASM_REWRITE_TAC [], case_hyp, sufficient12;
              suppose ~(y = &0) [case_hyp2];
                now [sufficient16]
                  assume &0 <= x [hyp3];
                  assume x < &6277101735386680763835789423207666416102355444459739541047 [hyp4];
                  assume &0 <= y [hyp5];
                  assume y < &6277101735386680763835789423207666416102355444459739541047 [hyp6];
                  assume y pow 2 rem &6277101735386680763835789423207666416102355444459739541047 =
                  (x pow 3 + &0 * x + &3) rem
                  &6277101735386680763835789423207666416102355444459739541047 [hyp7];
                  assume --y rem &6277101735386680763835789423207666416102355444459739541047 = y [hyp8];
                  thus false
                  proof
                    y rem &6277101735386680763835789423207666416102355444459739541047 = y
                    ==> --y rem &6277101735386680763835789423207666416102355444459739541047 =
                        y rem &6277101735386680763835789423207666416102355444459739541047 [fact] by MATCH_MP
                      (INT_ARITH
                         `--y rem p = y ==> y rem p = y ==> (--y rem p = y rem p)`), hyp8;
                    y rem &6277101735386680763835789423207666416102355444459739541047 = y [first] by ASM_SIMP_TAC [INT_REM_LT], case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                    --y rem &6277101735386680763835789423207666416102355444459739541047 =
                    y rem &6277101735386680763835789423207666416102355444459739541047
                    ==> false [second]
                    proof
                      ~(&6277101735386680763835789423207666416102355444459739541047 divides
                        y) [sufficient20] by (DISCH_THEN ((o) MP_TAC (MATCH_MP INT_DIVIDES_LE)) THEN ASM_INT_ARITH_TAC), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                      (coprime
                       (&2,&6277101735386680763835789423207666416102355444459739541047)
                       ==> &6277101735386680763835789423207666416102355444459739541047 divides
                           y)
                      ==> false [sufficient19] by REWRITE_TAC [GSYM num_coprime; ARITH; COPRIME_2], sufficient20;
                      ~(&6277101735386680763835789423207666416102355444459739541047 divides
                        &2 * y) [sufficient18] by DISCH_THEN
                        ((o) MP_TAC
                           (MATCH_MP
                              (INTEGER_RULE
                                 `p divides (a * b:int) ==> coprime(a,p) ==> p divides b`))), case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient19;
                    qed by REWRITE_TAC
                      [INT_REM_EQ;
                      INTEGER_RULE `(--y:int == y) (mod p) <=> p divides (&2 * y)`], sufficient18;
                    (y rem &6277101735386680763835789423207666416102355444459739541047 = y
                     ==> --y rem
                         &6277101735386680763835789423207666416102355444459739541047 =
                         y rem &6277101735386680763835789423207666416102355444459739541047)
                    ==> false [sufficient17] by ANTS_TAC, case_hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first, second;
                  qed by MATCH_MP_TAC, sufficient17, fact;
                end;
              qed by STRIP_TAC, case_hyp2, sufficient16;
            end;
            ~((((&6277101735386680763835789423207666416102355444459739541047 :int) =
                &0 \/
                &0 <= x /\
                x <
                (&6277101735386680763835789423207666416102355444459739541047 :int)) /\
               ((&6277101735386680763835789423207666416102355444459739541047 :int) =
                &0 \/
                &0 <= y /\
                y <
                (&6277101735386680763835789423207666416102355444459739541047 :int)) /\
               y pow 2 rem
               (&6277101735386680763835789423207666416102355444459739541047 :int) =
               (x pow 3 + &0 * x + &3) rem
               (&6277101735386680763835789423207666416102355444459739541047 :int)) /\
              --y rem
              (&6277101735386680763835789423207666416102355444459739541047 :int) =
              y) [sufficient10] by CONV_TAC INT_REDUCE_CONV, sufficient11;
            ~(((&p_192k1 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_192k1) /\
               (&p_192k1 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_192k1) /\
               y pow 2 rem &p_192k1 = (x pow 3 + (&0 :int) * x + &3) rem &p_192k1) /\
              x,--y rem &p_192k1 = x,y) [sufficient9] by REWRITE_TAC [p_192k1; PAIR_EQ], sufficient10;
            ~(((&p_192k1 = (&0 :int) \/ (&0 :int) <= x /\ x < &p_192k1) /\
               (&p_192k1 = (&0 :int) \/ (&0 :int) <= y /\ y < &p_192k1) /\
               y pow 2 rem &p_192k1 =
               (x pow 3 rem &p_192k1 +
                (((&0 :int) * x) rem &p_192k1 + &3) rem &p_192k1) rem
               &p_192k1) /\
              x,--y rem &p_192k1 = x,y) [sufficient8] by CONV_TAC INT_REM_DOWN_CONV, sufficient9;
            ~((x IN ring_carrier (integer_mod_ring p_192k1) /\
               y IN ring_carrier (integer_mod_ring p_192k1) /\
               ring_pow (integer_mod_ring p_192k1) y 2 =
               ring_add (integer_mod_ring p_192k1)
               (ring_pow (integer_mod_ring p_192k1) x 3)
               (ring_add (integer_mod_ring p_192k1)
                (ring_mul (integer_mod_ring p_192k1) (&0) x)
               (&3))) /\
              x,ring_neg (integer_mod_ring p_192k1) y = x,y) [sufficient7] by REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES], sufficient8;
          qed by REWRITE_TAC [option_INJ], sufficient7;
        end;
        forall p1 p2.
            ~((p1 IN ring_carrier (integer_mod_ring p_192k1) /\
               p2 IN ring_carrier (integer_mod_ring p_192k1) /\
               ring_pow (integer_mod_ring p_192k1) p2 2 =
               ring_add (integer_mod_ring p_192k1)
               (ring_pow (integer_mod_ring p_192k1) p1 3)
               (ring_add (integer_mod_ring p_192k1)
                (ring_mul (integer_mod_ring p_192k1) (&0) p1)
               (&3))) /\
              SOME (p1,ring_neg (integer_mod_ring p_192k1) p2) = SOME (p1,p2)) [sufficient5] by MAP_EVERY X_GEN_TAC [`x:int`; `y:int`], sufficient6;
        forall p1 p2.
            weierstrass_curve (integer_mod_ring p_192k1,&0,&3) (SOME (p1,p2)) /\
            weierstrass_neg (integer_mod_ring p_192k1,&0,&3) (SOME (p1,p2)) =
            SOME (p1,p2)
            ==> SOME (p1,p2) = NONE [sufficient4] by REWRITE_TAC [weierstrass_curve; weierstrass_neg; option_DISTINCT], sufficient5;
      qed by REWRITE_TAC [FORALL_OPTION_THM; IN; FORALL_PAIR_THM], sufficient4;
    end;
    CARD (group_carrier p192k1_group) < 3 * n_192k1 /\
    (forall x.
         x IN group_carrier p192k1_group /\ group_inv p192k1_group x = x
         ==> x = group_id p192k1_group) [sufficient2] by REWRITE_TAC [P192K1_GROUP], sufficient3;
  qed by REWRITE_TAC
    [GENERATOR_IN_GROUP_CARRIER_192K1;
    GROUP_ELEMENT_ORDER_G192K1;
    FINITE_GROUP_CARRIER_P192K1], sufficient2;
qed by MATCH_MP_TAC GROUP_ADHOC_ORDER_UNIQUE_LEMMA, sufficient;
|miz}));;

let P192K1_GROUP_ORDER = Miz3_inline.prove
 (`CARD(group_carrier p192k1_group) = n_192k1`,
  ("@binding:EC/secp192k1.ml:143:4:P192K1_GROUP_ORDER:0", {miz|CARD (group_carrier p192k1_group) = n_192k1 by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] SIZE_P192K1_GROUP];
|miz}));;

let P192K1_GROUP_ELEMENT_ORDER = Miz3_inline.prove
 (`!P. P IN group_carrier p192k1_group
       ==> group_element_order p192k1_group P =
           if P = group_id p192k1_group then 1 else n_192k1`,
  ("@binding:EC/secp192k1.ml:147:4:P192K1_GROUP_ELEMENT_ORDER:0", {miz|forall P.
    P IN group_carrier p192k1_group
    ==> group_element_order p192k1_group P =
        (if P = group_id p192k1_group then 1 else n_192k1) by MESON_TAC
  [SIZE_P192K1_GROUP; HAS_SIZE; GROUP_ELEMENT_ORDER_PRIME; PRIME_N192K1];
|miz}));;

let GENERATED_P192K1_GROUP = Miz3_inline.prove
 (`subgroup_generated p192k1_group {G_192K1} = p192k1_group`,
  ("@binding:EC/secp192k1.ml:154:4:GENERATED_P192K1_GROUP:0", {miz|subgroup_generated p192k1_group {G_192K1} = p192k1_group
proof
  group_element_order p192k1_group G_192K1 =
  CARD (group_carrier p192k1_group) [sufficient] by REWRITE_TAC
    [GROUP_ELEMENT_ORDER_G192K1; REWRITE_RULE [HAS_SIZE] SIZE_P192K1_GROUP];
qed by SIMP_TAC
  [SUBGROUP_GENERATED_ELEMENT_ORDER;
  GENERATOR_IN_GROUP_CARRIER_192K1;
  FINITE_GROUP_CARRIER_P192K1], sufficient;
|miz}));;

let CYCLIC_P192K1_GROUP = Miz3_inline.prove
 (`cyclic_group p192k1_group`,
  ("@binding:EC/secp192k1.ml:162:4:CYCLIC_P192K1_GROUP:0", {miz|cyclic_group p192k1_group by MESON_TAC [CYCLIC_GROUP_ALT; GENERATED_P192K1_GROUP];
|miz}));;

let ABELIAN_P192K1_GROUP = Miz3_inline.prove
 (`abelian_group p192k1_group`,
  ("@binding:EC/secp192k1.ml:166:4:ABELIAN_P192K1_GROUP:0", {miz|abelian_group p192k1_group by MESON_TAC [CYCLIC_P192K1_GROUP; CYCLIC_IMP_ABELIAN_GROUP];
|miz}));;

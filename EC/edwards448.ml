(* ========================================================================= *)
(* The Edwards curve commonly known as Goldilocks, edwards448.               *)
(* ========================================================================= *)

needs "EC/edwards.ml";;
needs "EC/excluderoots.ml";;
needs "EC/computegroup.ml";;

add_curve edwards_curve;;
add_curvezero edwards_0;;
add_curveneg edwards_neg;;
add_curveadd edwards_add;;

(* ------------------------------------------------------------------------- *)
(* Parameters for the edwards448 curve, based on the original Mike Hamburg   *)
(* paper "Ed448-Goldilocks" (https://eprint.iacr.org/2015/625.pdf).          *)
(* Here  n_448 is the large prime factor of the group order, the full        *)
(* group order being 4 * n_448. Likewise E_448 is the generator of the       *)
(* prime order subgroup and EE_448 is a generator for the full group.        *)
(* We use e_448 instead of a_448 as the name, to reserve the latter for any  *)
(* Weierstrass variants we might also add.                                   *)
(* ------------------------------------------------------------------------- *)

let p_448 = define `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;
let n_448 = define `n_448 = 181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779`;;
let e_448 = define`e_448 = 1`;;
let d_448 = define`d_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358`;;
let E_448 = define `E_448 = (&0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa955555555555555555555555555555555555555555555555555555555:int, &0xae05e9634ad7048db359d6205086c2b0036ed7a035884dd7b7e36d728ad8c4b80d6565833a2a3098bbbcb2bed1cda06bdaeafbcdea9386ed:int)`;;
let EE_448 = define `EE_448 = (&494088759867433727674302672526735089350544552303727723746126484473087719117037293890093462157703888342865036477787453078312060500281069:int,&242279574765202296849774602629334844784547120229106020093830066393555416020021691321995239242950195063812052916896239502005235079621290:int)`;;

(* ------------------------------------------------------------------------- *)
(* Some other equally usable basepoints.                                     *)
(*                                                                           *)
(*  - E_448 above is in the (revised version of) the original paper          *)
(*    https://eprint.iacr.org/2015/625.pdf                                   *)
(*                                                                           *)
(*  - F_448 is the one standardized here:                                    *)
(*    https://www.rfc-editor.org/rfc/rfc7748                                 *)
(*    https://datatracker.ietf.org/doc/html/                                 *)
(*       draft-ietf-lwig-curve-representations-23                            *)
(*                                                                           *)
(*  - H_448 is the one given in Hamburg's own                                *)
(*    http://ed448goldilocks.sourceforge.net/spec/                           *)
(* ------------------------------------------------------------------------- *)

let F_448 = define `F_448 = (&0x4f1970c66bed0ded221d15a622bf36da9e146570470f1767ea6de324a3d3a46412ae1af72ab66511433b80e18b00938e2626a82bc70cc05e:int,&0x693f46716eb6bc248876203756c9c7624bea73736ca3984087789c1e05a0c2d73ad3ff1ce67c39c4fdbd132c4ed7c8ad9808795bf230fa14:int)`;;

let H_448 = define `H_448 = (&117812161263436946737282484343310064665180535357016373416879082147939404277809514858788439644911793978499419995990477371552926308078495:int,&19:int)`;;

(* ------------------------------------------------------------------------- *)
(* Primality of the field characteristic and (sub)group order.               *)
(* ------------------------------------------------------------------------- *)

let P_448 = Miz3_inline.prove
 (`p_448 = 2 EXP 448 - 2 EXP 224 - 1`,
  ("@binding:EC/edwards448.ml:54:4:P_448:0", {miz|p_448 = 2 EXP 448 - 2 EXP 224 - 1 by (REWRITE_TAC [p_448] THEN ARITH_TAC);
|miz}));;

let N_448 = Miz3_inline.prove
 (`n_448 = 2 EXP 446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d`,
  ("@binding:EC/edwards448.ml:58:4:N_448:0", {miz|n_448 =
2 EXP 446 -
13818066809895115352007386748515426880336692474882178609894547503885 by (REWRITE_TAC [n_448] THEN ARITH_TAC);
|miz}));;

let PRIME_P448 = Miz3_inline.prove
 (`prime p_448`,
  ("@binding:EC/edwards448.ml:62:4:PRIME_P448:0", {miz|prime p_448
proof
  prime
  726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 [sufficient] by (o) CONV_TAC PRIME_RULE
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
    "59";
    "61";
    "67";
    "109";
    "137";
    "149";
    "151";
    "197";
    "223";
    "229";
    "271";
    "443";
    "463";
    "593";
    "613";
    "641";
    "727";
    "1481";
    "1549";
    "1979";
    "2437";
    "2531";
    "2683";
    "2963";
    "6197";
    "9749";
    "17449";
    "18287";
    "47497";
    "116989";
    "189989";
    "196687";
    "217003";
    "379979";
    "411743";
    "1466449";
    "1609403";
    "2916841";
    "6700417";
    "36753053";
    "1255525949";
    "1335912079";
    "1764234391";
    "3402277943";
    "32061889897";
    "25136521679249";
    "97859369123353";
    "34741861125639557";
    "36131535570665139281";
    "1469495262398780123809";
    "167773885276849215533569";
    "596242599987116128415063";
    "37414057161322375957408148834323969"];
qed by REWRITE_TAC [p_448], sufficient;
|miz}));;

let PRIME_N448 = Miz3_inline.prove
 (`prime n_448`,
  ("@binding:EC/edwards448.ml:76:4:PRIME_N448:0", {miz|prime n_448
proof
  prime
  181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779 [sufficient] by (o) CONV_TAC PRIME_RULE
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
    "43";
    "53";
    "61";
    "67";
    "71";
    "79";
    "83";
    "89";
    "97";
    "101";
    "113";
    "137";
    "167";
    "173";
    "179";
    "193";
    "197";
    "311";
    "337";
    "347";
    "373";
    "431";
    "691";
    "821";
    "991";
    "1609";
    "1933";
    "2239";
    "3217";
    "3449";
    "4051";
    "6577";
    "14221";
    "16657";
    "34483";
    "41389";
    "51473";
    "64817";
    "74551";
    "142211";
    "227393";
    "766223";
    "816763";
    "894613";
    "3009341";
    "3578453";
    "4847597";
    "7156907";
    "9801157";
    "15643211";
    "35796097";
    "47840521";
    "671065561";
    "765448337";
    "8464734851";
    "342682509629";
    "95024118539459";
    "760192948315673";
    "2746144996771313789";
    "163131120638915058577002756917";
    "929098197455246849020086750707";
    "6730519843040614479184435237013";
    "3591893631361984318311655378233263";
    "392279121964710096549298451519713063";
    "547972593843380542316719287015009101629889568888367769396279985548530313239"];
qed by REWRITE_TAC [n_448], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group and proof of its key properties.            *)
(* ------------------------------------------------------------------------- *)

let edwards448_group = define
 `edwards448_group =
    edwards_group(integer_mod_ring p_448,&e_448,&d_448)`;;

let EDWARDS_NONSINGULAR_448 = Miz3_inline.prove
 (`edwards_nonsingular (integer_mod_ring p_448,&e_448,&d_448)`,
  ("@binding:EC/edwards448.ml:101:4:EDWARDS_NONSINGULAR_448:0", {miz|(edwards_nonsingular:(int)ring#int#int->bool)
((integer_mod_ring:num->(int)ring) (p_448:num),
 (int_of_num:num->int)(e_448:num),
 (int_of_num:num->int)(d_448:num)) [1]
proof
  1 =
  1 MOD
  726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 /\
  ~(726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365438 =
    1 MOD
    726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) [2]
    by CONV_TAC NUM_REDUCE_CONV;
  1 EXP
  363419362147803445274661903944002267176820680343659030140745099590306164083365386343198191849338272965044442230921818680526749009182719 MOD
  726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 =
  1 MOD
  726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 /\
  ~(726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358 EXP
    363419362147803445274661903944002267176820680343659030140745099590306164083365386343198191849338272965044442230921818680526749009182719 MOD
    726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 =
    1 MOD
    726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV EXP_MOD_CONV)),2;
  ((F:bool) \/
   (1 EXP
    363419362147803445274661903944002267176820680343659030140745099590306164083365386343198191849338272965044442230921818680526749009182719 ==
    1)
   ((num_mod:num->num->num->bool)
   726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)) /\
  ~((F:bool) \/
    (726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358 EXP
     363419362147803445274661903944002267176820680343659030140745099590306164083365386343198191849338272965044442230921818680526749009182719 ==
     1)
    ((num_mod:num->num->num->bool)
    726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONG]),3;
  ((num_divides:num->num->bool)
   726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439
   1 \/
   (1 EXP
    ((726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 -
      1) DIV
     2) ==
    1)
   ((num_mod:num->num->num->bool)
   726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)) /\
  ~((num_divides:num->num->bool)
    726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439
    726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358 \/
    (726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358 EXP
     ((726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 -
       1) DIV
      2) ==
     1)
    ((num_mod:num->num->num->bool)
    726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC
  (DEPTH_CONV (orelsec_ (orelsec_ NUM_SUB_CONV NUM_DIV_CONV) DIVIDES_CONV))),4;
  (?(b:num).
       ((b:num) EXP 2 == 1)
       ((num_mod:num->num->num->bool)
       726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)) /\
  ~(?(c:num).
        ((c:num) EXP 2 ==
         726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358)
        ((num_mod:num->num->num->bool)
        726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [EULER_CRITERION; REWRITE_RULE [p_448] PRIME_P448]),5;
  ((726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 =
    0 \/
    1 <
    726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) /\
   (?(b:num).
        ((b:num) EXP 2 == 1)
        ((num_mod:num->num->num->bool)
        726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439))) /\
  (726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358 =
   0 \/
   ~((726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 =
      0 \/
      726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358 <
      726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) /\
     (?(c:num).
          ((c:num) EXP 2 ==
           726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358)
          ((num_mod:num->num->num->bool)
          726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),6;
  (((p_448:num) = 0 \/ (e_448:num) < (p_448:num)) /\
   (?(b:num).
        ((b:num) EXP 2 == (e_448:num))
        ((num_mod:num->num->num->bool) (p_448:num)))) /\
  ((int_of_num:num->int)(d_448:num) =
   (ring_0:(int)ring->int)
   ((integer_mod_ring:num->(int)ring) (p_448:num)) \/
   ~(((p_448:num) = 0 \/ (d_448:num) < (p_448:num)) /\
     (?(c:num).
          ((c:num) EXP 2 == (d_448:num))
          ((num_mod:num->num->num->bool) (p_448:num))))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INTEGER_MOD_RING; INT_OF_NUM_EQ; e_448; d_448; p_448]),7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [edwards_nonsingular; INTEGER_MOD_RING_ROOT_EXISTS]),8;
|miz}));;

let EDWARDS448_GROUP = Miz3_inline.prove
 (`group_carrier edwards448_group =
     edwards_curve(integer_mod_ring p_448,&e_448,&d_448) /\
   group_id edwards448_group =
     edwards_0(integer_mod_ring p_448,&e_448,&d_448) /\
   group_inv edwards448_group =
     edwards_neg(integer_mod_ring p_448,&e_448,&d_448) /\
   group_mul edwards448_group =
     edwards_add(integer_mod_ring p_448,&e_448,&d_448)`,
  ("@binding:EC/edwards448.ml:112:4:EDWARDS448_GROUP:0", {miz|group_carrier edwards448_group =
edwards_curve (integer_mod_ring p_448,&e_448,&d_448) /\
group_id edwards448_group =
edwards_0 (integer_mod_ring p_448,&e_448,&d_448) /\
group_inv edwards448_group =
edwards_neg (integer_mod_ring p_448,&e_448,&d_448) /\
group_mul edwards448_group =
edwards_add (integer_mod_ring p_448,&e_448,&d_448)
proof
  &1 IN
  ring_carrier
  (integer_mod_ring
  726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) /\
  &726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358 IN
  ring_carrier
  (integer_mod_ring
  726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) [sufficient5] by (REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER] THEN CONV_TAC INT_REDUCE_CONV);
  &e_448 IN ring_carrier (integer_mod_ring p_448) /\
  &d_448 IN ring_carrier (integer_mod_ring p_448) [sufficient4] by REWRITE_TAC [e_448; d_448; p_448], sufficient5;
  field (integer_mod_ring p_448) /\
  &e_448 IN ring_carrier (integer_mod_ring p_448) /\
  &d_448 IN ring_carrier (integer_mod_ring p_448) [sufficient3] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; PRIME_P448], sufficient4;
  field (integer_mod_ring p_448) /\
  &e_448 IN ring_carrier (integer_mod_ring p_448) /\
  &d_448 IN ring_carrier (integer_mod_ring p_448) /\
  edwards_nonsingular (integer_mod_ring p_448,&e_448,&d_448) [sufficient2] by REWRITE_TAC [EDWARDS_NONSINGULAR_448], sufficient3;
  group_carrier (edwards_group (integer_mod_ring p_448,&e_448,&d_448)) =
  edwards_curve (integer_mod_ring p_448,&e_448,&d_448) /\
  group_id (edwards_group (integer_mod_ring p_448,&e_448,&d_448)) =
  edwards_0 (integer_mod_ring p_448,&e_448,&d_448) /\
  group_inv (edwards_group (integer_mod_ring p_448,&e_448,&d_448)) =
  edwards_neg (integer_mod_ring p_448,&e_448,&d_448) /\
  group_mul (edwards_group (integer_mod_ring p_448,&e_448,&d_448)) =
  edwards_add (integer_mod_ring p_448,&e_448,&d_448) [sufficient] by MATCH_MP_TAC EDWARDS_GROUP, sufficient2;
qed by REWRITE_TAC [edwards448_group], sufficient;
|miz}));;

add_ecgroup [e_448; d_448; p_448] EDWARDS448_GROUP;;

let FINITE_GROUP_CARRIER_EDWARDS448 = Miz3_inline.prove
 (`FINITE(group_carrier edwards448_group)`,
  ("@binding:EC/edwards448.ml:129:4:FINITE_GROUP_CARRIER_EDWARDS448:0", {miz|FINITE (group_carrier edwards448_group)
proof
  ~(p_448 = 0) [sufficient3] by (REWRITE_TAC [p_448] THEN CONV_TAC NUM_REDUCE_CONV);
  field (integer_mod_ring p_448) /\
  FINITE (ring_carrier (integer_mod_ring p_448)) [sufficient2] by REWRITE_TAC [FINITE_INTEGER_MOD_RING; FIELD_INTEGER_MOD_RING; PRIME_P448], sufficient3;
  FINITE (edwards_curve (integer_mod_ring p_448,&e_448,&d_448)) [sufficient] by MATCH_MP_TAC FINITE_EDWARDS_CURVE, sufficient2;
qed by REWRITE_TAC [EDWARDS448_GROUP], sufficient;
|miz}));;

let GENERATOR_IN_GROUP_CARRIER_EDWARDS448 = Miz3_inline.prove
 (`E_448 IN group_carrier edwards448_group`,
  ("@binding:EC/edwards448.ml:136:4:GENERATOR_IN_GROUP_CARRIER_EDWARDS448:0", {miz|E_448 IN group_carrier edwards448_group by (REWRITE_TAC [E_448] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_EDWARDS448_E448 = prove
 (`group_element_order edwards448_group E_448 = n_448`,
  SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME;
           GENERATOR_IN_GROUP_CARRIER_EDWARDS448; PRIME_N448] THEN
  REWRITE_TAC[E_448; el 1 (CONJUNCTS EDWARDS448_GROUP)] THEN
  REWRITE_TAC[edwards_0; PAIR_EQ; INTEGER_MOD_RING] THEN
  REWRITE_TAC[n_448; p_448] THEN CONV_TAC INT_REDUCE_CONV THEN
  CONV_TAC(LAND_CONV ECGROUP_POW_CONV) THEN REFL_TAC);;

let GENERATOR_IN_GROUP_CARRIER_F448 = Miz3_inline.prove
 (`F_448 IN group_carrier edwards448_group`,
  ("@binding:EC/edwards448.ml:149:4:GENERATOR_IN_GROUP_CARRIER_F448:0", {miz|F_448 IN group_carrier edwards448_group by (REWRITE_TAC [F_448] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_EDWARDS448_F448 = prove
 (`group_element_order edwards448_group F_448 = n_448`,
  SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME;
           GENERATOR_IN_GROUP_CARRIER_F448; PRIME_N448] THEN
  REWRITE_TAC[F_448; el 1 (CONJUNCTS EDWARDS448_GROUP)] THEN
  REWRITE_TAC[edwards_0; PAIR_EQ; INTEGER_MOD_RING] THEN
  REWRITE_TAC[n_448; p_448] THEN CONV_TAC INT_REDUCE_CONV THEN
  CONV_TAC(LAND_CONV ECGROUP_POW_CONV) THEN REFL_TAC);;

let GENERATOR_IN_GROUP_CARRIER_H448 = Miz3_inline.prove
 (`H_448 IN group_carrier edwards448_group`,
  ("@binding:EC/edwards448.ml:162:4:GENERATOR_IN_GROUP_CARRIER_H448:0", {miz|H_448 IN group_carrier edwards448_group by (REWRITE_TAC [H_448] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_EDWARDS448_H448 = prove
 (`group_element_order edwards448_group H_448 = n_448`,
  SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME;
           GENERATOR_IN_GROUP_CARRIER_H448; PRIME_N448] THEN
  REWRITE_TAC[H_448; el 1 (CONJUNCTS EDWARDS448_GROUP)] THEN
  REWRITE_TAC[edwards_0; PAIR_EQ; INTEGER_MOD_RING] THEN
  REWRITE_TAC[n_448; p_448] THEN CONV_TAC INT_REDUCE_CONV THEN
  CONV_TAC(LAND_CONV ECGROUP_POW_CONV) THEN REFL_TAC);;

let EDWARDS448_ORDER_1 = Miz3_inline.prove
 (`{p | p IN group_carrier edwards448_group /\
        group_element_order edwards448_group p = 1} = {(&0,&1)}`,
  ("@binding:EC/edwards448.ml:175:4:EDWARDS448_ORDER_1:0", {miz|{p | p IN group_carrier edwards448_group /\
     group_element_order edwards448_group p = 1} =
{(&0,&1)}
proof
  now [sufficient2]
    let x y be int;
    thus x,y IN group_carrier edwards448_group /\
    group_element_order edwards448_group (x,y) = 1 <=>
    x,y = &0,&1
    proof
      exists a'.
          a' IN group_carrier edwards448_group /\
          (x,y IN group_carrier edwards448_group
           ==> (group_element_order edwards448_group (x,y) = 1 <=> x,y = a')) /\
          a' = &0,&1 [sufficient3]
      proof
        take group_id edwards448_group;
        (&0 :int),&1 rem &p_448 = (&0 :int),&1 [sufficient5] by (REWRITE_TAC [p_448; PAIR_EQ] THEN CONV_TAC INT_REDUCE_CONV);
        group_id edwards448_group = &0,&1 [sufficient4] by REWRITE_TAC [EDWARDS448_GROUP; edwards_0; INTEGER_MOD_RING_CLAUSES], sufficient5;
      qed by REWRITE_TAC [GROUP_ELEMENT_ORDER_EQ_1; GROUP_ID], sufficient4;
    qed by MATCH_MP_TAC
      (MESON []
         `!a'. a' IN G /\ (x IN G ==> (P x <=> x = a')) /\ a' = a
             ==> (x IN G /\ P x <=> x = a)`), sufficient3;
  end;
  forall p1 p2.
      p1,p2 IN group_carrier edwards448_group /\
      group_element_order edwards448_group (p1,p2) = 1 <=>
      p1,p2 = &0,&1 [sufficient] by MAP_EVERY X_GEN_TAC [`x:int`; `y:int`], sufficient2;
qed by REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_SING], sufficient;
|miz}));;

let EDWARDS448_ORDER_2 = Miz3_inline.prove
 (`{p | p IN group_carrier edwards448_group /\
        group_element_order edwards448_group p = 2} = {(&0,&p_448 - &1)}`,
  ("@binding:EC/edwards448.ml:188:4:EDWARDS448_ORDER_2:0", {miz|{p | p IN group_carrier edwards448_group /\
     group_element_order edwards448_group p = 2} =
{(&0,&p_448 - &1)}
proof
  now [sufficient2]
    let x y be int;
    thus x,y IN group_carrier edwards448_group /\
    group_element_order edwards448_group (x,y) = 2 <=>
    x,y = &0,&p_448 - &1
    proof
      &0,&p_448 - &1 IN group_carrier edwards448_group /\
      (x,y IN group_carrier edwards448_group
       ==> (group_element_order edwards448_group (x,y) = 2 <=>
            x,y = &0,&p_448 - &1)) [sufficient3]
      proof
        thus &0,&p_448 - &1 IN group_carrier edwards448_group
        proof
          &0 IN ring_carrier (integer_mod_ring p_448) /\
          &p_448 - &1 IN ring_carrier (integer_mod_ring p_448) /\
          ring_add (integer_mod_ring p_448)
          (ring_mul (integer_mod_ring p_448) (&e_448)
          (ring_pow (integer_mod_ring p_448) (&0) 2))
          (ring_pow (integer_mod_ring p_448) (&p_448 - &1) 2) =
          ring_add (integer_mod_ring p_448) (ring_1 (integer_mod_ring p_448))
          (ring_mul (integer_mod_ring p_448) (&d_448)
          (ring_mul (integer_mod_ring p_448)
           (ring_pow (integer_mod_ring p_448) (&0) 2)
          (ring_pow (integer_mod_ring p_448) (&p_448 - &1) 2))) [sufficient13] by (REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; p_448; d_448] THEN CONV_TAC (DEPTH_CONV (orelsec_ INTEGER_MOD_RING_RED_CONV INT_RED_CONV)));
          edwards_curve (integer_mod_ring p_448,&e_448,&d_448) (&0,&p_448 - &1) [sufficient12] by REWRITE_TAC [edwards_curve], sufficient13;
        qed by REWRITE_TAC [EDWARDS448_GROUP; IN], sufficient12;
        thus x,y IN group_carrier edwards448_group
        ==> (group_element_order edwards448_group (x,y) = 2 <=>
             x,y = &0,&p_448 - &1)
        proof
          assume x,y IN group_carrier edwards448_group [hyp];
          field (integer_mod_ring p_448) /\
          ~(ring_char (integer_mod_ring p_448) = 2) /\
          &e_448 IN ring_carrier (integer_mod_ring p_448) /\
          &d_448 IN ring_carrier (integer_mod_ring p_448) /\
          edwards_nonsingular (integer_mod_ring p_448,&e_448,&d_448) /\
          x,y IN
          group_carrier (edwards_group (integer_mod_ring p_448,&e_448,&d_448)) [first]
          proof
            ~((&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int) =
              &2) /\
            &1 IN
            ring_carrier
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) /\
            &726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358 IN
            ring_carrier
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) [sufficient9] by (REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER] THEN CONV_TAC INT_REDUCE_CONV), hyp;
            ~(p_448 = 2) /\
            &e_448 IN ring_carrier (integer_mod_ring p_448) /\
            &d_448 IN ring_carrier (integer_mod_ring p_448) [sufficient8] by REWRITE_TAC [e_448; d_448; p_448; GSYM INT_OF_NUM_EQ], sufficient9;
            ~(ring_char (integer_mod_ring p_448) = 2) /\
            &e_448 IN ring_carrier (integer_mod_ring p_448) /\
            &d_448 IN ring_carrier (integer_mod_ring p_448) /\
            x,y IN
            group_carrier (edwards_group (integer_mod_ring p_448,&e_448,&d_448)) [sufficient7] by ASM_REWRITE_TAC [GSYM edwards448_group; INTEGER_MOD_RING_CHAR], hyp, sufficient8;
            field (integer_mod_ring p_448) /\
            ~(ring_char (integer_mod_ring p_448) = 2) /\
            &e_448 IN ring_carrier (integer_mod_ring p_448) /\
            &d_448 IN ring_carrier (integer_mod_ring p_448) /\
            x,y IN
            group_carrier (edwards_group (integer_mod_ring p_448,&e_448,&d_448)) [sufficient6] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; PRIME_P448], sufficient7;
          qed by REWRITE_TAC [EDWARDS_NONSINGULAR_448], sufficient6;
          (group_element_order
           (edwards_group (integer_mod_ring p_448,&e_448,&d_448))
           (x,y) =
           2 <=>
           x,y =
           ring_0 (integer_mod_ring p_448),
           ring_neg (integer_mod_ring p_448) (ring_1 (integer_mod_ring p_448)))
          ==> (group_element_order
               (edwards_group (integer_mod_ring p_448,&e_448,&d_448))
               (x,y) =
               2 <=>
               x,y = &0,&p_448 - &1) [second]
          proof
            ring_0 (integer_mod_ring p_448),
            ring_neg (integer_mod_ring p_448) (ring_1 (integer_mod_ring p_448)) =
            &0,&p_448 - &1 [sufficient11] by (REWRITE_TAC [PAIR_EQ; p_448] THEN CONV_TAC (DEPTH_CONV (orelsec_ INTEGER_MOD_RING_RED_CONV INT_RED_CONV))), hyp;
            x,y =
            ring_0 (integer_mod_ring p_448),
            ring_neg (integer_mod_ring p_448) (ring_1 (integer_mod_ring p_448)) <=>
            x,y = &0,&p_448 - &1 [sufficient10] by AP_TERM_TAC, sufficient11;
          qed by DISCH_THEN SUBST1_TAC, hyp, sufficient10;
          (field (integer_mod_ring p_448) /\
           ~(ring_char (integer_mod_ring p_448) = 2) /\
           &e_448 IN ring_carrier (integer_mod_ring p_448) /\
           &d_448 IN ring_carrier (integer_mod_ring p_448) /\
           edwards_nonsingular (integer_mod_ring p_448,&e_448,&d_448) /\
           x,y IN
           group_carrier (edwards_group (integer_mod_ring p_448,&e_448,&d_448))
           ==> (group_element_order
                (edwards_group (integer_mod_ring p_448,&e_448,&d_448))
                (x,y) =
                2 <=>
                x,y =
                ring_0 (integer_mod_ring p_448),
                ring_neg (integer_mod_ring p_448)
                (ring_1 (integer_mod_ring p_448))))
          ==> (group_element_order
               (edwards_group (integer_mod_ring p_448,&e_448,&d_448))
               (x,y) =
               2 <=>
               x,y = &0,&p_448 - &1) [sufficient5] by ANTS_TAC, hyp, first, second;
          group_element_order
          (edwards_group (integer_mod_ring p_448,&e_448,&d_448))
          (x,y) =
          2 <=>
          x,y = &0,&p_448 - &1 [sufficient4] by W
            ((o)
               ((o)
                  ((o) MP_TAC
                     (PART_MATCH ((o) lhand rand) EDWARDS_GROUP_ELEMENT_ORDER_EQ_2))
                  lhand) snd), hyp, sufficient5;
        qed by REWRITE_TAC [edwards448_group], sufficient4;
      end;
    qed by MATCH_MP_TAC
      (MESON []
         `a IN G /\ (x IN G ==> (P x <=> x = a))
        ==> (x IN G /\ P x <=> x = a)`), sufficient3;
  end;
  forall p1 p2.
      p1,p2 IN group_carrier edwards448_group /\
      group_element_order edwards448_group (p1,p2) = 2 <=>
      p1,p2 = &0,&p_448 - &1 [sufficient] by MAP_EVERY X_GEN_TAC [`x:int`; `y:int`], sufficient2;
qed by REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_SING], sufficient;
|miz}));;

let EDWARDS448_ORDER_4 = Miz3_inline.prove
 (`{p | p IN group_carrier edwards448_group /\
        group_element_order edwards448_group p = 4} =
   {(&1,&0), (&p_448 - &1,&0)}`,
  ("@binding:EC/edwards448.ml:214:4:EDWARDS448_ORDER_4:0", {miz|{p | p IN group_carrier edwards448_group /\
     group_element_order edwards448_group p = 4} =
{(&1,&0), (&p_448 - &1,&0)}
proof
  now [sufficient3]
    let x y be int;
    thus x,y IN group_carrier edwards448_group /\
    group_element_order edwards448_group (x,y) = 4 <=>
    x,y = &1,&0 \/ x,y = &p_448 - &1,&0
    proof
      (&1,&0 IN group_carrier edwards448_group /\
       &p_448 - &1,&0 IN group_carrier edwards448_group) /\
      (x,y IN group_carrier edwards448_group
       ==> (group_element_order edwards448_group (x,y) = 4 <=>
            x,y = &1,&0 \/ x,y = &p_448 - &1,&0)) [sufficient4]
      proof
        thus &1,&0 IN group_carrier edwards448_group /\
        &p_448 - &1,&0 IN group_carrier edwards448_group
        proof
          (((&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int) =
            (&0 :int) \/
            (&0 :int) <= &1 /\
            &1 <
            (&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int)) /\
           ((&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int) =
            (&0 :int) \/
            (&0 :int) <= (&0 :int) /\
            (&0 :int) <
            (&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int)) /\
           ring_add
           (integer_mod_ring
           726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
           (ring_mul
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
            (&1)
           (ring_pow
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
            (&1)
           2))
           (ring_pow
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
            (&0 :int)
           2) =
           ring_add
           (integer_mod_ring
           726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
           (ring_1
           (integer_mod_ring
           726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439))
           (ring_mul
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
            (&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358)
           (ring_mul
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
            (ring_pow
             (integer_mod_ring
             726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
             (&1)
            2)
           (ring_pow
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
            (&0 :int)
           2)))) /\
          ((&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int) =
           (&0 :int) \/
           (&0 :int) <=
           (&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int) -
           &1 /\
           (&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int) -
           &1 <
           (&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int)) /\
          ((&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int) =
           (&0 :int) \/
           (&0 :int) <= (&0 :int) /\
           (&0 :int) <
           (&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int)) /\
          ring_add
          (integer_mod_ring
          726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
          (ring_mul
           (integer_mod_ring
           726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
           (&1)
          (ring_pow
           (integer_mod_ring
           726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
           ((&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int) -
            &1)
          2))
          (ring_pow
           (integer_mod_ring
           726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
           (&0 :int)
          2) =
          ring_add
          (integer_mod_ring
          726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
          (ring_1
          (integer_mod_ring
          726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439))
          (ring_mul
           (integer_mod_ring
           726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
           (&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358)
          (ring_mul
           (integer_mod_ring
           726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
           (ring_pow
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
            ((&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int) -
             &1)
           2)
          (ring_pow
           (integer_mod_ring
           726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
           (&0 :int)
          2))) [sufficient16] by CONV_TAC (DEPTH_CONV (orelsec_ INTEGER_MOD_RING_RED_CONV INT_RED_CONV));
          (&1 IN ring_carrier (integer_mod_ring p_448) /\
           &0 IN ring_carrier (integer_mod_ring p_448) /\
           ring_add (integer_mod_ring p_448)
           (ring_mul (integer_mod_ring p_448) (&e_448)
           (ring_pow (integer_mod_ring p_448) (&1) 2))
           (ring_pow (integer_mod_ring p_448) (&0) 2) =
           ring_add (integer_mod_ring p_448) (ring_1 (integer_mod_ring p_448))
           (ring_mul (integer_mod_ring p_448) (&d_448)
           (ring_mul (integer_mod_ring p_448)
            (ring_pow (integer_mod_ring p_448) (&1) 2)
           (ring_pow (integer_mod_ring p_448) (&0) 2)))) /\
          &p_448 - &1 IN ring_carrier (integer_mod_ring p_448) /\
          &0 IN ring_carrier (integer_mod_ring p_448) /\
          ring_add (integer_mod_ring p_448)
          (ring_mul (integer_mod_ring p_448) (&e_448)
          (ring_pow (integer_mod_ring p_448) (&p_448 - &1) 2))
          (ring_pow (integer_mod_ring p_448) (&0) 2) =
          ring_add (integer_mod_ring p_448) (ring_1 (integer_mod_ring p_448))
          (ring_mul (integer_mod_ring p_448) (&d_448)
          (ring_mul (integer_mod_ring p_448)
           (ring_pow (integer_mod_ring p_448) (&p_448 - &1) 2)
          (ring_pow (integer_mod_ring p_448) (&0) 2))) [sufficient15] by REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; p_448; d_448; e_448], sufficient16;
          edwards_curve (integer_mod_ring p_448,&e_448,&d_448) (&1,&0) /\
          edwards_curve (integer_mod_ring p_448,&e_448,&d_448) (&p_448 - &1,&0) [sufficient14] by REWRITE_TAC [edwards_curve], sufficient15;
        qed by REWRITE_TAC [EDWARDS448_GROUP; IN], sufficient14;
        thus x,y IN group_carrier edwards448_group
        ==> (group_element_order edwards448_group (x,y) = 4 <=>
             x,y = &1,&0 \/ x,y = &p_448 - &1,&0)
        proof
          assume x,y IN group_carrier edwards448_group [hyp];
          field (integer_mod_ring p_448) /\
          ~(ring_char (integer_mod_ring p_448) = 2) /\
          &e_448 IN ring_carrier (integer_mod_ring p_448) /\
          &d_448 IN ring_carrier (integer_mod_ring p_448) /\
          &1 IN ring_carrier (integer_mod_ring p_448) /\
          ring_mul (integer_mod_ring p_448) (&e_448)
          (ring_pow (integer_mod_ring p_448) (&1) 2) =
          ring_1 (integer_mod_ring p_448) /\
          edwards_nonsingular (integer_mod_ring p_448,&e_448,&d_448) /\
          x,y IN
          group_carrier (edwards_group (integer_mod_ring p_448,&e_448,&d_448)) [first]
          proof
            ~((&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 :int) =
              &2) /\
            &1 IN
            ring_carrier
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) /\
            &726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358 IN
            ring_carrier
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) /\
            &1 IN
            ring_carrier
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) /\
            ring_mul
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
            (&1)
            (ring_pow
             (integer_mod_ring
             726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
             (&1)
            2) =
            ring_1
            (integer_mod_ring
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) [sufficient10] by (REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER] THEN CONV_TAC (DEPTH_CONV (orelsec_ INTEGER_MOD_RING_RED_CONV INT_RED_CONV))), hyp;
            ~(p_448 = 2) /\
            &e_448 IN ring_carrier (integer_mod_ring p_448) /\
            &d_448 IN ring_carrier (integer_mod_ring p_448) /\
            &1 IN ring_carrier (integer_mod_ring p_448) /\
            ring_mul (integer_mod_ring p_448) (&e_448)
            (ring_pow (integer_mod_ring p_448) (&1) 2) =
            ring_1 (integer_mod_ring p_448) [sufficient9] by REWRITE_TAC [e_448; d_448; p_448; GSYM INT_OF_NUM_EQ], sufficient10;
            ~(ring_char (integer_mod_ring p_448) = 2) /\
            &e_448 IN ring_carrier (integer_mod_ring p_448) /\
            &d_448 IN ring_carrier (integer_mod_ring p_448) /\
            &1 IN ring_carrier (integer_mod_ring p_448) /\
            ring_mul (integer_mod_ring p_448) (&e_448)
            (ring_pow (integer_mod_ring p_448) (&1) 2) =
            ring_1 (integer_mod_ring p_448) /\
            x,y IN
            group_carrier (edwards_group (integer_mod_ring p_448,&e_448,&d_448)) [sufficient8] by ASM_REWRITE_TAC [GSYM edwards448_group; INTEGER_MOD_RING_CHAR], hyp, sufficient9;
            field (integer_mod_ring p_448) /\
            ~(ring_char (integer_mod_ring p_448) = 2) /\
            &e_448 IN ring_carrier (integer_mod_ring p_448) /\
            &d_448 IN ring_carrier (integer_mod_ring p_448) /\
            &1 IN ring_carrier (integer_mod_ring p_448) /\
            ring_mul (integer_mod_ring p_448) (&e_448)
            (ring_pow (integer_mod_ring p_448) (&1) 2) =
            ring_1 (integer_mod_ring p_448) /\
            x,y IN
            group_carrier (edwards_group (integer_mod_ring p_448,&e_448,&d_448)) [sufficient7] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; PRIME_P448], sufficient8;
          qed by REWRITE_TAC [EDWARDS_NONSINGULAR_448], sufficient7;
          (group_element_order
           (edwards_group (integer_mod_ring p_448,&e_448,&d_448))
           (x,y) =
           4 <=>
           x,y = &1,ring_0 (integer_mod_ring p_448) \/
           x,y =
           ring_neg (integer_mod_ring p_448) (&1),ring_0 (integer_mod_ring p_448))
          ==> (group_element_order
               (edwards_group (integer_mod_ring p_448,&e_448,&d_448))
               (x,y) =
               4 <=>
               x,y = &1,&0 \/ x,y = &p_448 - &1,&0) [second]
          proof
            x,y = &1,ring_0 (integer_mod_ring p_448) <=> x,y = &1,&0 [first2]
            proof
              (&1 :int),ring_0 (integer_mod_ring p_448) = (&1 :int),&0 [sufficient12] by (REWRITE_TAC [PAIR_EQ; p_448] THEN CONV_TAC (DEPTH_CONV (orelsec_ INTEGER_MOD_RING_RED_CONV INT_RED_CONV))), hyp;
            qed by AP_TERM_TAC, sufficient12;
            x,y =
            ring_neg (integer_mod_ring p_448) (&1),ring_0 (integer_mod_ring p_448) <=>
            x,y = &p_448 - &1,&0 [second2]
            proof
              ring_neg (integer_mod_ring p_448) (&1),ring_0 (integer_mod_ring p_448) =
              &p_448 - &1,&0 [sufficient13] by (REWRITE_TAC [PAIR_EQ; p_448] THEN CONV_TAC (DEPTH_CONV (orelsec_ INTEGER_MOD_RING_RED_CONV INT_RED_CONV))), hyp;
            qed by AP_TERM_TAC, sufficient13;
            x,y = &1,ring_0 (integer_mod_ring p_448) \/
            x,y =
            ring_neg (integer_mod_ring p_448) (&1),ring_0 (integer_mod_ring p_448) <=>
            x,y = &1,&0 \/ x,y = &p_448 - &1,&0 [sufficient11] by BINOP_TAC, hyp, first2, second2;
          qed by DISCH_THEN SUBST1_TAC, hyp, sufficient11;
          (field (integer_mod_ring p_448) /\
           ~(ring_char (integer_mod_ring p_448) = 2) /\
           &e_448 IN ring_carrier (integer_mod_ring p_448) /\
           &d_448 IN ring_carrier (integer_mod_ring p_448) /\
           &1 IN ring_carrier (integer_mod_ring p_448) /\
           ring_mul (integer_mod_ring p_448) (&e_448)
           (ring_pow (integer_mod_ring p_448) (&1) 2) =
           ring_1 (integer_mod_ring p_448) /\
           edwards_nonsingular (integer_mod_ring p_448,&e_448,&d_448) /\
           x,y IN
           group_carrier (edwards_group (integer_mod_ring p_448,&e_448,&d_448))
           ==> (group_element_order
                (edwards_group (integer_mod_ring p_448,&e_448,&d_448))
                (x,y) =
                4 <=>
                x,y = &1,ring_0 (integer_mod_ring p_448) \/
                x,y =
                ring_neg (integer_mod_ring p_448) (&1),
                ring_0 (integer_mod_ring p_448)))
          ==> (group_element_order
               (edwards_group (integer_mod_ring p_448,&e_448,&d_448))
               (x,y) =
               4 <=>
               x,y = &1,&0 \/ x,y = &p_448 - &1,&0) [sufficient6] by ANTS_TAC, hyp, first, second;
          group_element_order
          (edwards_group (integer_mod_ring p_448,&e_448,&d_448))
          (x,y) =
          4 <=>
          x,y = &1,&0 \/ x,y = &p_448 - &1,&0 [sufficient5] by MP_TAC
            (ISPECL
               [`integer_mod_ring p_448`;
               `&e_448:int`;
               `&d_448:int`;
               `&1:int`;
               `(x,y):int#int`] EDWARDS_GROUP_ELEMENT_ORDER_EQ_4), hyp, sufficient6;
        qed by REWRITE_TAC [edwards448_group], sufficient5;
      end;
    qed by MATCH_MP_TAC
      (MESON []
         `(a IN G /\ b IN G) /\ (x IN G ==> (P x <=> x = a \/ x = b))
        ==> (x IN G /\ P x <=> x = a \/ x = b)`), sufficient4;
  end;
  forall p1 p2.
      p1,p2 IN group_carrier edwards448_group /\
      group_element_order edwards448_group (p1,p2) = 4 <=>
      p1,p2 = &1,&0 \/ p1,p2 = &p_448 - &1,&0 [sufficient2] by MAP_EVERY X_GEN_TAC [`x:int`; `y:int`], sufficient3;
  forall p1 p2.
      p1,p2 IN group_carrier edwards448_group /\
      group_element_order edwards448_group (p1,p2) = 4 <=>
      p1,p2 IN {(&1,&0), (&p_448 - &1,&0)} [sufficient] by REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY], sufficient2;
qed by REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM], sufficient;
|miz}));;

let EDWARDS448_ORDER_8 = Miz3_inline.prove
 (`{p | p IN group_carrier edwards448_group /\
        group_element_order edwards448_group p = 8} = {}`,
  ("@binding:EC/edwards448.ml:245:4:EDWARDS448_ORDER_8:0", {miz|{(p:int#int) | (p:int#int) IN
               (group_carrier:(int#int)group->int#int->bool)
               (edwards448_group:(int#int)group) /\
               (group_element_order:(int#int)group->int#int->num)
               (edwards448_group:(int#int)group)
               (p:int#int) =
               8} =
{} [1]
proof
  !(x:int) (y:int).
      ~((x:int),(y:int) IN
        (group_carrier:(int#int)group->int#int->bool)
        (edwards448_group:(int#int)group) /\
        (group_element_order:(int#int)group->int#int->num)
        (edwards448_group:(int#int)group)
        ((x:int),(y:int)) =
        8) [2]
  proof
    let x y be int;
    (x:int),(y:int) IN
    (group_carrier:(int#int)group->int#int->bool)
    (edwards448_group:(int#int)group)
    ==> ~((group_element_order:(int#int)group->int#int->num)
    (edwards448_group:(int#int)group)
    ((x:int),(y:int)) =
    8) [3]
    proof
      assume (x:int),(y:int) IN
             (group_carrier:(int#int)group->int#int->bool)
             (edwards448_group:(int#int)group) [4];
      ~((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 =
        (int_of_num:num->int)2) /\
      ((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 =
       (int_of_num:num->int)0 \/
       (int_le:int->int->bool) ((int_of_num:num->int)0)
       ((int_of_num:num->int)1) /\
       (int_lt:int->int->bool) ((int_of_num:num->int)1)
       ((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)) /\
      ((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 =
       (int_of_num:num->int)0 \/
       (int_le:int->int->bool) ((int_of_num:num->int)0)
       ((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358) /\
       (int_lt:int->int->bool)
       ((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358)
       ((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)) [5]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC INT_REDUCE_CONV),4;
      ~((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 =
        (int_of_num:num->int)2) /\
      (int_of_num:num->int)1 IN
      (ring_carrier:(int)ring->int->bool)
      ((integer_mod_ring:num->(int)ring)
      726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) /\
      (int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358 IN
      (ring_carrier:(int)ring->int->bool)
      ((integer_mod_ring:num->(int)ring)
      726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER]),4,5;
      ~((p_448:num) = 2) /\
      (int_of_num:num->int)(e_448:num) IN
      (ring_carrier:(int)ring->int->bool)
      ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
      (int_of_num:num->int)(d_448:num) IN
      (ring_carrier:(int)ring->int->bool)
      ((integer_mod_ring:num->(int)ring) (p_448:num)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [e_448; d_448; p_448; GSYM INT_OF_NUM_EQ]),4,6;
      ~((ring_char:(int)ring->num)
        ((integer_mod_ring:num->(int)ring) (p_448:num)) =
        2) /\
      (int_of_num:num->int)(e_448:num) IN
      (ring_carrier:(int)ring->int->bool)
      ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
      (int_of_num:num->int)(d_448:num) IN
      (ring_carrier:(int)ring->int->bool)
      ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
      (x:int),(y:int) IN
      (group_carrier:(int#int)group->int#int->bool)
      ((edwards_group:(int)ring#int#int->(int#int)group)
      ((integer_mod_ring:num->(int)ring) (p_448:num),
       (int_of_num:num->int)(e_448:num),
       (int_of_num:num->int)(d_448:num))) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM edwards448_group; INTEGER_MOD_RING_CHAR]),4,7;
      (field:(int)ring->bool)
      ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
      ~((ring_char:(int)ring->num)
        ((integer_mod_ring:num->(int)ring) (p_448:num)) =
        2) /\
      (int_of_num:num->int)(e_448:num) IN
      (ring_carrier:(int)ring->int->bool)
      ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
      (int_of_num:num->int)(d_448:num) IN
      (ring_carrier:(int)ring->int->bool)
      ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
      (x:int),(y:int) IN
      (group_carrier:(int#int)group->int#int->bool)
      ((edwards_group:(int)ring#int#int->(int#int)group)
      ((integer_mod_ring:num->(int)ring) (p_448:num),
       (int_of_num:num->int)(e_448:num),
       (int_of_num:num->int)(d_448:num))) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FIELD_INTEGER_MOD_RING; PRIME_P448]),4,8;
      (field:(int)ring->bool)
      ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
      ~((ring_char:(int)ring->num)
        ((integer_mod_ring:num->(int)ring) (p_448:num)) =
        2) /\
      (int_of_num:num->int)(e_448:num) IN
      (ring_carrier:(int)ring->int->bool)
      ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
      (int_of_num:num->int)(d_448:num) IN
      (ring_carrier:(int)ring->int->bool)
      ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
      (edwards_nonsingular:(int)ring#int#int->bool)
      ((integer_mod_ring:num->(int)ring) (p_448:num),
       (int_of_num:num->int)(e_448:num),
       (int_of_num:num->int)(d_448:num)) /\
      (x:int),(y:int) IN
      (group_carrier:(int#int)group->int#int->bool)
      ((edwards_group:(int)ring#int#int->(int#int)group)
      ((integer_mod_ring:num->(int)ring) (p_448:num),
       (int_of_num:num->int)(e_448:num),
       (int_of_num:num->int)(d_448:num))) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EDWARDS_NONSINGULAR_448]),4,9;
      !(z:int).
          (int_pow:int->num->int) (x:int) 4 = (z:int)
          ==> ~((int_mul:int->int->int) ((int_of_num:num->int)4)
                ((int_mul:int->int->int)
                 ((int_pow:int->num->int)
                  ((int_of_num:num->int)(e_448:num))
                 2)
                (z:int)) ==
                (int_pow:int->num->int)
                ((int_add:int->int->int) ((int_of_num:num->int)1)
                ((int_mul:int->int->int)
                 ((int_of_num:num->int)(e_448:num))
                ((int_mul:int->int->int)
                 ((int_of_num:num->int)(d_448:num))
                (z:int))))
                2)
               ((int_mod:int->int->int->bool)
               ((int_of_num:num->int)(p_448:num))) [11]
      proof
        let z be int;
        assume (int_pow:int->num->int) (x:int) 4 = (z:int) [12];
        ~(726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365438 =
          1 MOD
          726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC NUM_REDUCE_CONV),4,12;
        ~(156328 EXP
          363419362147803445274661903944002267176820680343659030140745099590306164083365386343198191849338272965044442230921818680526749009182719 MOD
          726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 =
          1 MOD
          726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV EXP_MOD_CONV)),4,12,13;
        ~((F:bool) \/
          (156328 EXP
           363419362147803445274661903944002267176820680343659030140745099590306164083365386343198191849338272965044442230921818680526749009182719 ==
           1)
          ((num_mod:num->num->num->bool)
          726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [CONG]),4,12,14;
        ~((num_divides:num->num->bool)
          726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439
          156328 \/
          (156328 EXP
           ((726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439 -
             1) DIV
            2) ==
           1)
          ((num_mod:num->num->num->bool)
          726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC
  (DEPTH_CONV (orelsec_ (orelsec_ NUM_SUB_CONV NUM_DIV_CONV) DIVIDES_CONV))),4,12,15;
        ~(?(n:num).
              ((n:num) EXP 2 == 156328)
              ((num_mod:num->num->num->bool)
              726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [EULER_CRITERION; REWRITE_RULE [p_448] PRIME_P448]),4,12,16;
        ~(?(n:num).
              ((int_pow:int->num->int) ((int_of_num:num->int)(n:num)) 2 ==
               (int_of_num:num->int)156328)
              ((int_mod:int->int->int->bool)
              ((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439))) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_OF_NUM_CLAUSES; GSYM num_congruent]),4,12,17;
        ~(?(n:num).
              ((int_pow:int->num->int) ((int_of_num:num->int)(n:num)) 2 ==
               (int_mul:int->int->int) ((int_of_num:num->int)4)
               ((int_add:int->int->int)
                ((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
               ((int_sub:int->int->int) ((int_of_num:num->int)1)
               ((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358))))
              ((int_mod:int->int->int->bool)
              ((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439))) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC INT_REDUCE_CONV),4,12,18;
        ~(?(n:num).
              ((int_pow:int->num->int) ((int_of_num:num->int)(n:num)) 2 ==
               (int_mul:int->int->int) ((int_of_num:num->int)4)
               ((int_add:int->int->int)
                ((int_of_num:num->int)(p_448:num))
               ((int_sub:int->int->int) ((int_of_num:num->int)1)
               ((int_of_num:num->int)(d_448:num)))))
              ((int_mod:int->int->int->bool)
              ((int_of_num:num->int)(p_448:num)))) [20]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [p_448; d_448]),4,12,19;
        !(n:num).
            ~((int_pow:int->num->int) ((int_of_num:num->int)(n:num)) 2 ==
              (int_mul:int->int->int) ((int_of_num:num->int)4)
              ((int_add:int->int->int)
               ((int_of_num:num->int)(p_448:num))
              ((int_sub:int->int->int) ((int_of_num:num->int)1)
              ((int_of_num:num->int)(d_448:num)))))
             ((int_mod:int->int->int->bool)
             ((int_of_num:num->int)(p_448:num))) [21]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM NOT_EXISTS_THM]),4,12,20;
        !(w:int).
            ~((int_pow:int->num->int) ((int_abs:int->int) (w:int)) 2 ==
              (int_mul:int->int->int) ((int_of_num:num->int)4)
              ((int_add:int->int->int)
               ((int_of_num:num->int)(p_448:num))
              ((int_sub:int->int->int) ((int_of_num:num->int)1)
              ((int_of_num:num->int)(d_448:num)))))
             ((int_mod:int->int->int->bool)
             ((int_of_num:num->int)(p_448:num))) [22]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM INT_FORALL_ABS]),4,12,21;
        ~((int_pow:int->num->int)
          ((int_abs:int->int)
          ((int_add:int->int->int)
           ((int_mul:int->int->int)
            ((int_pow:int->num->int) ((int_of_num:num->int)(d_448:num))
            2)
           (z:int))
          ((int_sub:int->int->int) ((int_of_num:num->int)(d_448:num))
          ((int_of_num:num->int)2))))
          2 ==
          (int_mul:int->int->int) ((int_of_num:num->int)4)
          ((int_add:int->int->int) ((int_of_num:num->int)(p_448:num))
          ((int_sub:int->int->int) ((int_of_num:num->int)1)
          ((int_of_num:num->int)(d_448:num)))))
         ((int_mod:int->int->int->bool)
         ((int_of_num:num->int)(p_448:num))) [23]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC
  ((parse_term "&d_448 pow 2 * z + &d_448 - &2:int"), (parse_term "w:int"))),4,12,22;
        ~((int_pow:int->num->int)
          ((int_add:int->int->int)
           ((int_mul:int->int->int)
            ((int_pow:int->num->int) ((int_of_num:num->int)(d_448:num))
            2)
           (z:int))
          ((int_sub:int->int->int) ((int_of_num:num->int)(d_448:num))
          ((int_of_num:num->int)2)))
          2 ==
          (int_mul:int->int->int) ((int_of_num:num->int)4)
          ((int_add:int->int->int) ((int_of_num:num->int)(p_448:num))
          ((int_sub:int->int->int) ((int_of_num:num->int)1)
          ((int_of_num:num->int)(d_448:num)))))
         ((int_mod:int->int->int->bool)
         ((int_of_num:num->int)(p_448:num))) [24]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [GSYM INT_POW2_ABS]),4,12,23;
        ((int_pow:int->num->int)
         ((int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_pow:int->num->int) ((int_of_num:num->int)(d_448:num))
           2)
          (z:int))
         ((int_sub:int->int->int) ((int_of_num:num->int)(d_448:num))
         ((int_of_num:num->int)2)))
         2 ==
         (int_mul:int->int->int) ((int_of_num:num->int)4)
         ((int_add:int->int->int) ((int_of_num:num->int)(p_448:num))
         ((int_sub:int->int->int) ((int_of_num:num->int)1)
         ((int_of_num:num->int)(d_448:num)))))
        ((int_mod:int->int->int->bool)
        ((int_of_num:num->int)(p_448:num)))
        ==> (F:bool) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),4,12,24;
        ~((int_mul:int->int->int) ((int_of_num:num->int)4) (z:int) ==
          (int_pow:int->num->int)
          ((int_add:int->int->int) ((int_of_num:num->int)1)
          ((int_mul:int->int->int) ((int_of_num:num->int)(d_448:num))
          (z:int)))
          2)
         ((int_mod:int->int->int->bool)
         ((int_of_num:num->int)(p_448:num))) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (INTEGER_RULE
           (parse_term
              "(&4 * z:int == (&1 + d * z) pow 2) (mod p)\n    ==> ((d pow 2 * z + (d - &2)) pow 2 == &4 * (p + &1 - d)) (mod p)"))))),4,12,25;
        ~((int_mul:int->int->int) ((int_of_num:num->int)4) (z:int) ==
          (int_pow:int->num->int)
          ((int_add:int->int->int) ((int_of_num:num->int)1)
          ((int_mul:int->int->int)
           ((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358)
          (z:int)))
          2)
         ((int_mod:int->int->int->bool)
         ((int_of_num:num->int)(p_448:num))) [27]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM d_448]),4,12,26;
        ~((int_mul:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)4)
          ((int_pow:int->num->int) ((int_of_num:num->int)1) 2))
          (z:int) ==
          (int_pow:int->num->int)
          ((int_add:int->int->int) ((int_of_num:num->int)1)
          ((int_mul:int->int->int)
           ((int_mul:int->int->int) ((int_of_num:num->int)1)
           ((int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358))
          (z:int)))
          2)
         ((int_mod:int->int->int->bool)
         ((int_of_num:num->int)(p_448:num))) [28]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC INT_REDUCE_CONV),4,12,27;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [e_448; d_448; INT_MUL_ASSOC]),4,12,28;
      ~((int_mul:int->int->int) ((int_of_num:num->int)4)
        ((int_mul:int->int->int)
         ((int_pow:int->num->int) ((int_of_num:num->int)(e_448:num)) 2)
        ((int_pow:int->num->int) (x:int) 4)) ==
        (int_pow:int->num->int)
        ((int_add:int->int->int) ((int_of_num:num->int)1)
        ((int_mul:int->int->int) ((int_of_num:num->int)(e_448:num))
        ((int_mul:int->int->int) ((int_of_num:num->int)(d_448:num))
        ((int_pow:int->num->int) (x:int) 4))))
        2)
       ((int_mod:int->int->int->bool)
       ((int_of_num:num->int)(p_448:num))) [29]
        by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "z:int = x pow 4")),4,11;
      (int_mul:int->int->int) ((int_of_num:num->int)4)
      ((int_mul:int->int->int)
       ((int_pow:int->num->int) ((int_of_num:num->int)(e_448:num)) 2)
      ((int_pow:int->num->int) (x:int) 4)) rem
      (int_of_num:num->int)(p_448:num) =
      (int_pow:int->num->int)
      ((int_add:int->int->int) ((int_of_num:num->int)1)
      ((int_mul:int->int->int) ((int_of_num:num->int)(e_448:num))
      ((int_mul:int->int->int) ((int_of_num:num->int)(d_448:num))
      ((int_pow:int->num->int) (x:int) 4))))
      2 rem
      (int_of_num:num->int)(p_448:num)
      ==> (F:bool) [30]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_REM_EQ]),4,29;
      ~((int_mul:int->int->int) ((int_of_num:num->int)(e_448:num))
        ((int_pow:int->num->int) (x:int) 2) rem
        (int_of_num:num->int)(p_448:num) =
        (int_pow:int->num->int) (y:int) 2 rem
        (int_of_num:num->int)(p_448:num) /\
        (int_mul:int->int->int) ((int_of_num:num->int)4)
        ((int_mul:int->int->int)
         ((int_pow:int->num->int) ((int_of_num:num->int)(e_448:num)) 2)
        ((int_pow:int->num->int) (x:int) 4)) rem
        (int_of_num:num->int)(p_448:num) =
        (int_pow:int->num->int)
        ((int_add:int->int->int) ((int_of_num:num->int)1)
        ((int_mul:int->int->int) ((int_of_num:num->int)(e_448:num))
        ((int_mul:int->int->int) ((int_of_num:num->int)(d_448:num))
        ((int_pow:int->num->int) (x:int) 4))))
        2 rem
        (int_of_num:num->int)(p_448:num)) [31]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),4,30;
      ~((int_mul:int->int->int) ((int_of_num:num->int)(e_448:num))
        ((int_pow:int->num->int) (x:int) 2 rem
         (int_of_num:num->int)(p_448:num)) rem
        (int_of_num:num->int)(p_448:num) =
        (int_pow:int->num->int) (y:int) 2 rem
        (int_of_num:num->int)(p_448:num) /\
        (int_mul:int->int->int)
        ((int_of_num:num->int)4 rem (int_of_num:num->int)(p_448:num))
        ((int_mul:int->int->int)
         ((int_pow:int->num->int) ((int_of_num:num->int)(e_448:num)) 2 rem
          (int_of_num:num->int)(p_448:num))
         ((int_pow:int->num->int) (x:int) 4 rem
          (int_of_num:num->int)(p_448:num)) rem
         (int_of_num:num->int)(p_448:num)) rem
        (int_of_num:num->int)(p_448:num) =
        (int_pow:int->num->int)
        ((int_add:int->int->int)
         ((int_of_num:num->int)1 rem (int_of_num:num->int)(p_448:num))
         ((int_mul:int->int->int) ((int_of_num:num->int)(e_448:num))
          ((int_mul:int->int->int) ((int_of_num:num->int)(d_448:num))
           ((int_pow:int->num->int) (x:int) 4 rem
            (int_of_num:num->int)(p_448:num)) rem
           (int_of_num:num->int)(p_448:num)) rem
          (int_of_num:num->int)(p_448:num)) rem
         (int_of_num:num->int)(p_448:num))
        2 rem
        (int_of_num:num->int)(p_448:num)) [32]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC INT_REM_DOWN_CONV),4,31;
      ~((ring_mul:(int)ring->int->int->int)
        ((integer_mod_ring:num->(int)ring) (p_448:num))
        ((int_of_num:num->int)(e_448:num))
        ((ring_pow:(int)ring->int->num->int)
         ((integer_mod_ring:num->(int)ring) (p_448:num))
         (x:int)
        2) =
        (ring_pow:(int)ring->int->num->int)
        ((integer_mod_ring:num->(int)ring) (p_448:num))
        (y:int)
        2 /\
        (ring_mul:(int)ring->int->int->int)
        ((integer_mod_ring:num->(int)ring) (p_448:num))
        ((ring_of_num:(int)ring->num->int)
         ((integer_mod_ring:num->(int)ring) (p_448:num))
        4)
        ((ring_mul:(int)ring->int->int->int)
         ((integer_mod_ring:num->(int)ring) (p_448:num))
         ((ring_pow:(int)ring->int->num->int)
          ((integer_mod_ring:num->(int)ring) (p_448:num))
          ((int_of_num:num->int)(e_448:num))
         2)
        ((ring_pow:(int)ring->int->num->int)
         ((integer_mod_ring:num->(int)ring) (p_448:num))
         (x:int)
        4)) =
        (ring_pow:(int)ring->int->num->int)
        ((integer_mod_ring:num->(int)ring) (p_448:num))
        ((ring_add:(int)ring->int->int->int)
         ((integer_mod_ring:num->(int)ring) (p_448:num))
         ((ring_1:(int)ring->int)
         ((integer_mod_ring:num->(int)ring) (p_448:num)))
        ((ring_mul:(int)ring->int->int->int)
         ((integer_mod_ring:num->(int)ring) (p_448:num))
         ((int_of_num:num->int)(e_448:num))
        ((ring_mul:(int)ring->int->int->int)
         ((integer_mod_ring:num->(int)ring) (p_448:num))
         ((int_of_num:num->int)(d_448:num))
        ((ring_pow:(int)ring->int->num->int)
         ((integer_mod_ring:num->(int)ring) (p_448:num))
         (x:int)
        4))))
        2) [33]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INTEGER_MOD_RING_CLAUSES]),4,32;
      ((group_element_order:(int#int)group->int#int->num)
       ((edwards_group:(int)ring#int#int->(int#int)group)
       ((integer_mod_ring:num->(int)ring) (p_448:num),
        (int_of_num:num->int)(e_448:num),
        (int_of_num:num->int)(d_448:num)))
       ((x:int),(y:int)) =
       8) =
      ((ring_mul:(int)ring->int->int->int)
       ((integer_mod_ring:num->(int)ring) (p_448:num))
       ((int_of_num:num->int)(e_448:num))
       ((ring_pow:(int)ring->int->num->int)
        ((integer_mod_ring:num->(int)ring) (p_448:num))
        (x:int)
       2) =
       (ring_pow:(int)ring->int->num->int)
       ((integer_mod_ring:num->(int)ring) (p_448:num))
       (y:int)
       2 /\
       (ring_mul:(int)ring->int->int->int)
       ((integer_mod_ring:num->(int)ring) (p_448:num))
       ((ring_of_num:(int)ring->num->int)
        ((integer_mod_ring:num->(int)ring) (p_448:num))
       4)
       ((ring_mul:(int)ring->int->int->int)
        ((integer_mod_ring:num->(int)ring) (p_448:num))
        ((ring_pow:(int)ring->int->num->int)
         ((integer_mod_ring:num->(int)ring) (p_448:num))
         ((int_of_num:num->int)(e_448:num))
        2)
       ((ring_pow:(int)ring->int->num->int)
        ((integer_mod_ring:num->(int)ring) (p_448:num))
        (x:int)
       4)) =
       (ring_pow:(int)ring->int->num->int)
       ((integer_mod_ring:num->(int)ring) (p_448:num))
       ((ring_add:(int)ring->int->int->int)
        ((integer_mod_ring:num->(int)ring) (p_448:num))
        ((ring_1:(int)ring->int)
        ((integer_mod_ring:num->(int)ring) (p_448:num)))
       ((ring_mul:(int)ring->int->int->int)
        ((integer_mod_ring:num->(int)ring) (p_448:num))
        ((int_of_num:num->int)(e_448:num))
       ((ring_mul:(int)ring->int->int->int)
        ((integer_mod_ring:num->(int)ring) (p_448:num))
        ((int_of_num:num->int)(d_448:num))
       ((ring_pow:(int)ring->int->num->int)
        ((integer_mod_ring:num->(int)ring) (p_448:num))
        (x:int)
       4))))
       2)
      ==> ~((group_element_order:(int#int)group->int#int->num)
            ((edwards_group:(int)ring#int#int->(int#int)group)
            ((integer_mod_ring:num->(int)ring) (p_448:num),
             (int_of_num:num->int)(e_448:num),
             (int_of_num:num->int)(d_448:num)))
            ((x:int),(y:int)) =
            8) [34]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),4,33;
      ((field:(int)ring->bool)
       ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
       ~((ring_char:(int)ring->num)
         ((integer_mod_ring:num->(int)ring) (p_448:num)) =
         2) /\
       (int_of_num:num->int)(e_448:num) IN
       (ring_carrier:(int)ring->int->bool)
       ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
       (int_of_num:num->int)(d_448:num) IN
       (ring_carrier:(int)ring->int->bool)
       ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
       (edwards_nonsingular:(int)ring#int#int->bool)
       ((integer_mod_ring:num->(int)ring) (p_448:num),
        (int_of_num:num->int)(e_448:num),
        (int_of_num:num->int)(d_448:num)) /\
       (x:int),(y:int) IN
       (group_carrier:(int#int)group->int#int->bool)
       ((edwards_group:(int)ring#int#int->(int#int)group)
       ((integer_mod_ring:num->(int)ring) (p_448:num),
        (int_of_num:num->int)(e_448:num),
        (int_of_num:num->int)(d_448:num)))
       ==> ((group_element_order:(int#int)group->int#int->num)
            ((edwards_group:(int)ring#int#int->(int#int)group)
            ((integer_mod_ring:num->(int)ring) (p_448:num),
             (int_of_num:num->int)(e_448:num),
             (int_of_num:num->int)(d_448:num)))
            ((x:int),(y:int)) =
            8) =
           ((ring_mul:(int)ring->int->int->int)
            ((integer_mod_ring:num->(int)ring) (p_448:num))
            ((int_of_num:num->int)(e_448:num))
            ((ring_pow:(int)ring->int->num->int)
             ((integer_mod_ring:num->(int)ring) (p_448:num))
             (x:int)
            2) =
            (ring_pow:(int)ring->int->num->int)
            ((integer_mod_ring:num->(int)ring) (p_448:num))
            (y:int)
            2 /\
            (ring_mul:(int)ring->int->int->int)
            ((integer_mod_ring:num->(int)ring) (p_448:num))
            ((ring_of_num:(int)ring->num->int)
             ((integer_mod_ring:num->(int)ring) (p_448:num))
            4)
            ((ring_mul:(int)ring->int->int->int)
             ((integer_mod_ring:num->(int)ring) (p_448:num))
             ((ring_pow:(int)ring->int->num->int)
              ((integer_mod_ring:num->(int)ring) (p_448:num))
              ((int_of_num:num->int)(e_448:num))
             2)
            ((ring_pow:(int)ring->int->num->int)
             ((integer_mod_ring:num->(int)ring) (p_448:num))
             (x:int)
            4)) =
            (ring_pow:(int)ring->int->num->int)
            ((integer_mod_ring:num->(int)ring) (p_448:num))
            ((ring_add:(int)ring->int->int->int)
             ((integer_mod_ring:num->(int)ring) (p_448:num))
             ((ring_1:(int)ring->int)
             ((integer_mod_ring:num->(int)ring) (p_448:num)))
            ((ring_mul:(int)ring->int->int->int)
             ((integer_mod_ring:num->(int)ring) (p_448:num))
             ((int_of_num:num->int)(e_448:num))
            ((ring_mul:(int)ring->int->int->int)
             ((integer_mod_ring:num->(int)ring) (p_448:num))
             ((int_of_num:num->int)(d_448:num))
            ((ring_pow:(int)ring->int->num->int)
             ((integer_mod_ring:num->(int)ring) (p_448:num))
             (x:int)
            4))))
            2))
      ==> ~((group_element_order:(int#int)group->int#int->num)
            ((edwards_group:(int)ring#int#int->(int#int)group)
            ((integer_mod_ring:num->(int)ring) (p_448:num),
             (int_of_num:num->int)(e_448:num),
             (int_of_num:num->int)(d_448:num)))
            ((x:int),(y:int)) =
            8) [35] by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),4,10,34;
      ~((group_element_order:(int#int)group->int#int->num)
        ((edwards_group:(int)ring#int#int->(int#int)group)
        ((integer_mod_ring:num->(int)ring) (p_448:num),
         (int_of_num:num->int)(e_448:num),
         (int_of_num:num->int)(d_448:num)))
        ((x:int),(y:int)) =
        8) [36] by MIZ3_HOL_BRANCHES [""] 1 (W
  ((o)
     ((o)
        ((o) MP_TAC
           (PART_MATCH ((o) lhand rand)
              EDWARDS_GROUP_ELEMENT_ORDER_EQ_8_EQUIV)) rand) snd)),4,35;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [edwards448_group]),4,36;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "~(p /\\ q) <=> p ==> ~q")]),3;
  !(p1:int) (p2:int).
      ~((p1:int),(p2:int) IN
        (group_carrier:(int#int)group->int#int->bool)
        (edwards448_group:(int#int)group) /\
        (group_element_order:(int#int)group->int#int->num)
        (edwards448_group:(int#int)group)
        ((p1:int),(p2:int)) =
        8) [37]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:int"; parse_term "y:int"]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; NOT_IN_EMPTY]),37;
|miz}));;

let FULLGENERATOR_IN_GROUP_CARRIER_EDWARDS448 = Miz3_inline.prove
 (`EE_448 IN group_carrier edwards448_group`,
  ("@binding:EC/edwards448.ml:280:4:FULLGENERATOR_IN_GROUP_CARRIER_EDWARDS448:0", {miz|EE_448 IN group_carrier edwards448_group by (REWRITE_TAC [EE_448] THEN CONV_TAC ECGROUP_CARRIER_CONV);
|miz}));;

let GROUP_ELEMENT_ORDER_EDWARDS448_EE448 = Miz3_inline.prove
 (`group_element_order edwards448_group EE_448 = 4 * n_448`,
  ("@binding:EC/edwards448.ml:284:4:GROUP_ELEMENT_ORDER_EDWARDS448_EE448:0", {miz|group_element_order edwards448_group EE_448 = 4 * n_448
proof
  set h = (&1 :int),(&0 :int) [definition];
  &1,&0 = h [fold] by SYM, definition;
  h IN group_carrier edwards448_group /\
  group_element_order edwards448_group h = 4 [first]
  proof
    h IN
    {x | x IN group_carrier edwards448_group /\
         group_element_order edwards448_group x = 4} [sufficient] by (EXPAND_TAC "h" THEN REWRITE_TAC [EDWARDS448_ORDER_4; IN_INSERT]), fold;
  qed by ONCE_REWRITE_TAC
    [SET_RULE `h IN s /\ P h <=> h IN {x | x IN s /\ P x}`], sufficient;
  now [second]
    assume h IN group_carrier edwards448_group [hyp];
    assume group_element_order edwards448_group h = 4 [hyp2];
    thus group_element_order edwards448_group EE_448 = 4 * n_448
    proof
      EE_448 = group_mul edwards448_group h E_448 [first2]
      proof
        &494088759867433727674302672526735089350544552303727723746126484473087719117037293890093462157703888342865036477787453078312060500281069,
        &242279574765202296849774602629334844784547120229106020093830066393555416020021691321995239242950195063812052916896239502005235079621290 =
        group_mul edwards448_group (&1,&0)
        (&484559149530404593699549205258669689569094240458212040187660132787056912146709081364401144455726350866276831544947397859048262938744149,
         &494088759867433727674302672526735089350544552303727723746126484473087719117037293890093462157703888342865036477787453078312060500281069) [sufficient3] by (CONV_TAC (RAND_CONV ECGROUP_MUL_CONV) THEN REFL_TAC), fold, hyp, hyp2;
        EE_448 = group_mul edwards448_group (&1,&0) E_448 [sufficient2] by REWRITE_TAC [E_448; EE_448], sufficient3;
      qed by EXPAND_TAC "h", fold, hyp, hyp2, sufficient2;
      group_element_order edwards448_group
      (group_mul edwards448_group h E_448) =
      4 * n_448 [second2]
      proof
        group_mul edwards448_group h E_448 = group_mul edwards448_group E_448 h /\
        coprime (4,n_448) [sufficient7]
        proof
          thus group_mul edwards448_group h E_448 = group_mul edwards448_group E_448 h
          proof
            group_mul edwards448_group (&1,&0)
            (&484559149530404593699549205258669689569094240458212040187660132787056912146709081364401144455726350866276831544947397859048262938744149,
             &494088759867433727674302672526735089350544552303727723746126484473087719117037293890093462157703888342865036477787453078312060500281069) =
            group_mul edwards448_group
            (&484559149530404593699549205258669689569094240458212040187660132787056912146709081364401144455726350866276831544947397859048262938744149,
             &494088759867433727674302672526735089350544552303727723746126484473087719117037293890093462157703888342865036477787453078312060500281069)
            (&1,&0) [sufficient9] by (CONV_TAC (BINOP_CONV ECGROUP_MUL_CONV) THEN REFL_TAC), fold, hyp, hyp2;
            group_mul edwards448_group (&1,&0) E_448 =
            group_mul edwards448_group E_448 (&1,&0) [sufficient8] by REWRITE_TAC [E_448], sufficient9;
          qed by EXPAND_TAC "h", fold, hyp, hyp2, sufficient8;
          thus coprime (4,n_448) by (REWRITE_TAC [n_448] THEN CONV_TAC COPRIME_CONV), fold, hyp, hyp2;
        end;
        E_448 IN group_carrier edwards448_group /\
        group_mul edwards448_group h E_448 = group_mul edwards448_group E_448 h /\
        coprime (4,n_448) [sufficient6] by REWRITE_TAC [GENERATOR_IN_GROUP_CARRIER_EDWARDS448], sufficient7;
        (E_448 IN group_carrier edwards448_group /\
         group_mul edwards448_group h E_448 =
         group_mul edwards448_group E_448 h /\
         coprime (4,n_448)
         ==> group_element_order edwards448_group
             (group_mul edwards448_group h E_448) =
             4 * n_448)
        ==> group_element_order edwards448_group
            (group_mul edwards448_group h E_448) =
            4 * n_448 [sufficient5] by DISCH_THEN MATCH_MP_TAC, fold, hyp, hyp2, sufficient6;
        (h IN group_carrier edwards448_group /\
         E_448 IN group_carrier edwards448_group /\
         group_mul edwards448_group h E_448 =
         group_mul edwards448_group E_448 h /\
         coprime
         (group_element_order edwards448_group h,
          group_element_order edwards448_group E_448)
         ==> group_element_order edwards448_group
             (group_mul edwards448_group h E_448) =
             group_element_order edwards448_group h *
             group_element_order edwards448_group E_448)
        ==> group_element_order edwards448_group
            (group_mul edwards448_group h E_448) =
            4 * n_448 [sufficient4] by ASM_REWRITE_TAC [GROUP_ELEMENT_ORDER_EDWARDS448_E448], fold, hyp, hyp2, sufficient5;
      qed by W
        ((o)
           ((o)
              ((o) MP_TAC (PART_MATCH ((o) lhand rand) GROUP_ELEMENT_ORDER_MUL_EQ))
              lhand) snd), fold, hyp, hyp2, sufficient4;
    qed by SUBGOAL_THEN `EE_448 = group_mul edwards448_group h E_448`
      SUBST1_TAC, fold, hyp, hyp2, first2, second2;
  end;
qed by SUBGOAL_THEN
  `h IN group_carrier edwards448_group /\
    group_element_order edwards448_group h = 4`
  STRIP_ASSUME_TAC, fold, first, second;
|miz}));;

let SIZE_EDWARDS448_GROUP = Miz3_inline.prove
 (`group_carrier edwards448_group HAS_SIZE (4 * n_448)`,
  ("@binding:EC/edwards448.ml:308:4:SIZE_EDWARDS448_GROUP:0", {miz|(group_carrier:(int#int)group->int#int->bool)
(edwards448_group:(int#int)group) HAS_SIZE
4 * (n_448:num) [1]
proof
  !(d:num).
      (CARD:(int#int->bool)->num)
      ((group_carrier:(int#int)group->int#int->bool)
      (edwards448_group:(int#int)group)) =
      (4 * (n_448:num)) * (d:num)
      ==> (CARD:(int#int->bool)->num)
          ((group_carrier:(int#int)group->int#int->bool)
          (edwards448_group:(int#int)group)) =
          4 * (n_448:num) [2]
  proof
    let d be num;
    (d:num) = 0
    ==> (CARD:(int#int->bool)->num)
    ((group_carrier:(int#int)group->int#int->bool)
    (edwards448_group:(int#int)group)) =
    (4 * (n_448:num)) * (d:num)
    ==> (CARD:(int#int->bool)->num)
    ((group_carrier:(int#int)group->int#int->bool)
    (edwards448_group:(int#int)group)) =
    4 * (n_448:num) [3]
    proof
      assume (d:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [CARD_EQ_0;
  MULT_CLAUSES;
  GROUP_CARRIER_NONEMPTY;
  FINITE_GROUP_CARRIER_EDWARDS448]),4;
    ~((d:num) = 0)
    ==> (CARD:(int#int->bool)->num)
    ((group_carrier:(int#int)group->int#int->bool)
    (edwards448_group:(int#int)group)) =
    (4 * (n_448:num)) * (d:num)
    ==> (CARD:(int#int->bool)->num)
    ((group_carrier:(int#int)group->int#int->bool)
    (edwards448_group:(int#int)group)) =
    4 * (n_448:num) [5]
    proof
      assume ~((d:num) = 0) [6];
      (d:num) = 1
      ==> (CARD:(int#int->bool)->num)
          ((group_carrier:(int#int)group->int#int->bool)
          (edwards448_group:(int#int)group)) =
          (4 * (n_448:num)) * (d:num)
      ==> (4 * (n_448:num)) * (d:num) = 4 * (n_448:num) [7]
      proof
        assume (d:num) = 1 [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES]),6,8;
      ~((d:num) = 1)
      ==> (CARD:(int#int->bool)->num)
          ((group_carrier:(int#int)group->int#int->bool)
          (edwards448_group:(int#int)group)) =
          (4 * (n_448:num)) * (d:num)
      ==> (4 * (n_448:num)) * (d:num) = 4 * (n_448:num) [9]
      proof
        assume ~((d:num) = 1) [10];
        (d:num) = 2
        ==> (CARD:(int#int->bool)->num)
            ((group_carrier:(int#int)group->int#int->bool)
            (edwards448_group:(int#int)group)) =
            (4 * (n_448:num)) * (d:num)
        ==> (4 * (n_448:num)) * (d:num) = 4 * (n_448:num) [11]
        proof
          assume (d:num) = 2 [12];
          (CARD:(int#int->bool)->num)
          ((group_carrier:(int#int)group->int#int->bool)
          (edwards448_group:(int#int)group)) =
          8 * (n_448:num)
          ==> (F:bool) [13]
          proof
            assume (CARD:(int#int->bool)->num)
                   ((group_carrier:(int#int)group->int#int->bool)
                   (edwards448_group:(int#int)group)) =
                   8 * (n_448:num) [14];
            !(h:int#int->bool).
                (CARD:(int#int->bool)->num) (h:int#int->bool) = 8
                ==> (h:int#int->bool) subgroup_of
                    (edwards448_group:(int#int)group)
                ==> (F:bool) [15]
            proof
              let h be int#int->bool;
              assume (CARD:(int#int->bool)->num) (h:int#int->bool) = 8 [16];
              assume (h:int#int->bool) subgroup_of
                     (edwards448_group:(int#int)group) [17];
              !(p:int#int).
                  (p:int#int) IN (h:int#int->bool)
                  ==> (p:int#int) IN
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [18]
              proof
                let p be int#int;
                (p:int#int) IN (h:int#int->bool)
                ==> (p:int#int) IN
                    {((int_of_num:num->int)0,(int_of_num:num->int)1),
                     ((int_of_num:num->int)0,
                      (int_sub:int->int->int)
                      ((int_of_num:num->int)(p_448:num))
                      ((int_of_num:num->int)1)),
                     ((int_of_num:num->int)1,(int_of_num:num->int)0),
                     ((int_sub:int->int->int)
                      ((int_of_num:num->int)(p_448:num))
                      ((int_of_num:num->int)1),
                      (int_of_num:num->int)0)} [19]
                proof
                  assume (p:int#int) IN (h:int#int->bool) [20];
                  (h:int#int->bool) SUBSET
                  (group_carrier:(int#int)group->int#int->bool)
                  (edwards448_group:(int#int)group)
                  ==> (p:int#int) IN
                      (group_carrier:(int#int)group->int#int->bool)
                      (edwards448_group:(int#int)group) /\
                      {((int_of_num:num->int)0,(int_of_num:num->int)1)} SUBSET
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [21]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,10,12,14,16,20;
                  (p:int#int) IN
                  (group_carrier:(int#int)group->int#int->bool)
                  (edwards448_group:(int#int)group) /\
                  {((int_of_num:num->int)0,(int_of_num:num->int)1)} SUBSET
                  {((int_of_num:num->int)0,(int_of_num:num->int)1),
                   ((int_of_num:num->int)0,
                    (int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1)),
                   ((int_of_num:num->int)1,(int_of_num:num->int)0),
                   ((int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1),
                    (int_of_num:num->int)0)} [22]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP SUBGROUP_OF_IMP_SUBSET))),6,10,12,14,17,16,20,21;
                  (p:int#int) IN
                  (group_carrier:(int#int)group->int#int->bool)
                  (edwards448_group:(int#int)group) /\
                  {(y:int#int) | (y:int#int) IN
                                 (group_carrier:(int#int)group->int#int->bool)
                                 (edwards448_group:(int#int)group) /\
                                 (group_element_order:(int#int)group->int#int->num)
                                 (edwards448_group:(int#int)group)
                                 (y:int#int) =
                                 1} SUBSET
                  {((int_of_num:num->int)0,(int_of_num:num->int)1),
                   ((int_of_num:num->int)0,
                    (int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1)),
                   ((int_of_num:num->int)1,(int_of_num:num->int)0),
                   ((int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1),
                    (int_of_num:num->int)0)} [23] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EDWARDS448_ORDER_1;
  EDWARDS448_ORDER_2;
  EDWARDS448_ORDER_4;
  EDWARDS448_ORDER_8]),6,10,12,14,17,16,20,22;
                  (group_element_order:(int#int)group->int#int->num)
                  (edwards448_group:(int#int)group)
                  (p:int#int) =
                  1
                  ==> (p:int#int) IN
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [24]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "x IN group_carrier G /\\\n      {y | y IN group_carrier G /\\ group_element_order G y = n} SUBSET s\n      ==> group_element_order G x = n ==> x IN s"))),6,10,12,14,17,16,20,23;
                  (h:int#int->bool) SUBSET
                  (group_carrier:(int#int)group->int#int->bool)
                  (edwards448_group:(int#int)group)
                  ==> (p:int#int) IN
                      (group_carrier:(int#int)group->int#int->bool)
                      (edwards448_group:(int#int)group) /\
                      {((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1))} SUBSET
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,10,12,14,16,20;
                  (p:int#int) IN
                  (group_carrier:(int#int)group->int#int->bool)
                  (edwards448_group:(int#int)group) /\
                  {((int_of_num:num->int)0,
                    (int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1))} SUBSET
                  {((int_of_num:num->int)0,(int_of_num:num->int)1),
                   ((int_of_num:num->int)0,
                    (int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1)),
                   ((int_of_num:num->int)1,(int_of_num:num->int)0),
                   ((int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1),
                    (int_of_num:num->int)0)} [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP SUBGROUP_OF_IMP_SUBSET))),6,10,12,14,17,16,20,25;
                  (p:int#int) IN
                  (group_carrier:(int#int)group->int#int->bool)
                  (edwards448_group:(int#int)group) /\
                  {(y:int#int) | (y:int#int) IN
                                 (group_carrier:(int#int)group->int#int->bool)
                                 (edwards448_group:(int#int)group) /\
                                 (group_element_order:(int#int)group->int#int->num)
                                 (edwards448_group:(int#int)group)
                                 (y:int#int) =
                                 2} SUBSET
                  {((int_of_num:num->int)0,(int_of_num:num->int)1),
                   ((int_of_num:num->int)0,
                    (int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1)),
                   ((int_of_num:num->int)1,(int_of_num:num->int)0),
                   ((int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1),
                    (int_of_num:num->int)0)} [27] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EDWARDS448_ORDER_1;
  EDWARDS448_ORDER_2;
  EDWARDS448_ORDER_4;
  EDWARDS448_ORDER_8]),6,10,12,14,17,16,20,26;
                  (group_element_order:(int#int)group->int#int->num)
                  (edwards448_group:(int#int)group)
                  (p:int#int) =
                  2
                  ==> (p:int#int) IN
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "x IN group_carrier G /\\\n      {y | y IN group_carrier G /\\ group_element_order G y = n} SUBSET s\n      ==> group_element_order G x = n ==> x IN s"))),6,10,12,14,17,16,20,27;
                  (h:int#int->bool) SUBSET
                  (group_carrier:(int#int)group->int#int->bool)
                  (edwards448_group:(int#int)group)
                  ==> (p:int#int) IN
                      (group_carrier:(int#int)group->int#int->bool)
                      (edwards448_group:(int#int)group) /\
                      {((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} SUBSET
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [29]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,10,12,14,16,20;
                  (p:int#int) IN
                  (group_carrier:(int#int)group->int#int->bool)
                  (edwards448_group:(int#int)group) /\
                  {((int_of_num:num->int)1,(int_of_num:num->int)0),
                   ((int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1),
                    (int_of_num:num->int)0)} SUBSET
                  {((int_of_num:num->int)0,(int_of_num:num->int)1),
                   ((int_of_num:num->int)0,
                    (int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1)),
                   ((int_of_num:num->int)1,(int_of_num:num->int)0),
                   ((int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1),
                    (int_of_num:num->int)0)} [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP SUBGROUP_OF_IMP_SUBSET))),6,10,12,14,17,16,20,29;
                  (p:int#int) IN
                  (group_carrier:(int#int)group->int#int->bool)
                  (edwards448_group:(int#int)group) /\
                  {(y:int#int) | (y:int#int) IN
                                 (group_carrier:(int#int)group->int#int->bool)
                                 (edwards448_group:(int#int)group) /\
                                 (group_element_order:(int#int)group->int#int->num)
                                 (edwards448_group:(int#int)group)
                                 (y:int#int) =
                                 4} SUBSET
                  {((int_of_num:num->int)0,(int_of_num:num->int)1),
                   ((int_of_num:num->int)0,
                    (int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1)),
                   ((int_of_num:num->int)1,(int_of_num:num->int)0),
                   ((int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1),
                    (int_of_num:num->int)0)} [31] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EDWARDS448_ORDER_1;
  EDWARDS448_ORDER_2;
  EDWARDS448_ORDER_4;
  EDWARDS448_ORDER_8]),6,10,12,14,17,16,20,30;
                  (group_element_order:(int#int)group->int#int->num)
                  (edwards448_group:(int#int)group)
                  (p:int#int) =
                  4
                  ==> (p:int#int) IN
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "x IN group_carrier G /\\\n      {y | y IN group_carrier G /\\ group_element_order G y = n} SUBSET s\n      ==> group_element_order G x = n ==> x IN s"))),6,10,12,14,17,16,20,31;
                  (h:int#int->bool) SUBSET
                  (group_carrier:(int#int)group->int#int->bool)
                  (edwards448_group:(int#int)group)
                  ==> (p:int#int) IN
                      (group_carrier:(int#int)group->int#int->bool)
                      (edwards448_group:(int#int)group) /\
                      {} SUBSET
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [33]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,10,12,14,16,20;
                  (p:int#int) IN
                  (group_carrier:(int#int)group->int#int->bool)
                  (edwards448_group:(int#int)group) /\
                  {} SUBSET
                  {((int_of_num:num->int)0,(int_of_num:num->int)1),
                   ((int_of_num:num->int)0,
                    (int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1)),
                   ((int_of_num:num->int)1,(int_of_num:num->int)0),
                   ((int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1),
                    (int_of_num:num->int)0)} [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP SUBGROUP_OF_IMP_SUBSET))),6,10,12,14,17,16,20,33;
                  (p:int#int) IN
                  (group_carrier:(int#int)group->int#int->bool)
                  (edwards448_group:(int#int)group) /\
                  {(y:int#int) | (y:int#int) IN
                                 (group_carrier:(int#int)group->int#int->bool)
                                 (edwards448_group:(int#int)group) /\
                                 (group_element_order:(int#int)group->int#int->num)
                                 (edwards448_group:(int#int)group)
                                 (y:int#int) =
                                 8} SUBSET
                  {((int_of_num:num->int)0,(int_of_num:num->int)1),
                   ((int_of_num:num->int)0,
                    (int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1)),
                   ((int_of_num:num->int)1,(int_of_num:num->int)0),
                   ((int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1),
                    (int_of_num:num->int)0)} [35] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EDWARDS448_ORDER_1;
  EDWARDS448_ORDER_2;
  EDWARDS448_ORDER_4;
  EDWARDS448_ORDER_8]),6,10,12,14,17,16,20,34;
                  (group_element_order:(int#int)group->int#int->num)
                  (edwards448_group:(int#int)group)
                  (p:int#int) =
                  8
                  ==> (p:int#int) IN
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [36]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "x IN group_carrier G /\\\n      {y | y IN group_carrier G /\\ group_element_order G y = n} SUBSET s\n      ==> group_element_order G x = n ==> x IN s"))),6,10,12,14,17,16,20,35;
                  ((group_element_order:(int#int)group->int#int->num)
                   (edwards448_group:(int#int)group)
                   (p:int#int) =
                   1
                   ==> (p:int#int) IN
                       {((int_of_num:num->int)0,(int_of_num:num->int)1),
                        ((int_of_num:num->int)0,
                         (int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1)),
                        ((int_of_num:num->int)1,(int_of_num:num->int)0),
                        ((int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1),
                         (int_of_num:num->int)0)}) /\
                  ((group_element_order:(int#int)group->int#int->num)
                   (edwards448_group:(int#int)group)
                   (p:int#int) =
                   2
                   ==> (p:int#int) IN
                       {((int_of_num:num->int)0,(int_of_num:num->int)1),
                        ((int_of_num:num->int)0,
                         (int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1)),
                        ((int_of_num:num->int)1,(int_of_num:num->int)0),
                        ((int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1),
                         (int_of_num:num->int)0)}) /\
                  ((group_element_order:(int#int)group->int#int->num)
                   (edwards448_group:(int#int)group)
                   (p:int#int) =
                   4
                   ==> (p:int#int) IN
                       {((int_of_num:num->int)0,(int_of_num:num->int)1),
                        ((int_of_num:num->int)0,
                         (int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1)),
                        ((int_of_num:num->int)1,(int_of_num:num->int)0),
                        ((int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1),
                         (int_of_num:num->int)0)}) /\
                  ((group_element_order:(int#int)group->int#int->num)
                   (edwards448_group:(int#int)group)
                   (p:int#int) =
                   8
                   ==> (p:int#int) IN
                       {((int_of_num:num->int)0,(int_of_num:num->int)1),
                        ((int_of_num:num->int)0,
                         (int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1)),
                        ((int_of_num:num->int)1,(int_of_num:num->int)0),
                        ((int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1),
                         (int_of_num:num->int)0)}) [37]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),6,10,12,14,17,16,20,24,28,32,36;
                  ((group_element_order:(int#int)group->int#int->num)
                   (edwards448_group:(int#int)group)
                   (p:int#int) =
                   2 EXP 0
                   ==> (p:int#int) IN
                       {((int_of_num:num->int)0,(int_of_num:num->int)1),
                        ((int_of_num:num->int)0,
                         (int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1)),
                        ((int_of_num:num->int)1,(int_of_num:num->int)0),
                        ((int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1),
                         (int_of_num:num->int)0)}) /\
                  ((group_element_order:(int#int)group->int#int->num)
                   (edwards448_group:(int#int)group)
                   (p:int#int) =
                   2 EXP 1
                   ==> (p:int#int) IN
                       {((int_of_num:num->int)0,(int_of_num:num->int)1),
                        ((int_of_num:num->int)0,
                         (int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1)),
                        ((int_of_num:num->int)1,(int_of_num:num->int)0),
                        ((int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1),
                         (int_of_num:num->int)0)}) /\
                  ((group_element_order:(int#int)group->int#int->num)
                   (edwards448_group:(int#int)group)
                   (p:int#int) =
                   2 EXP 2
                   ==> (p:int#int) IN
                       {((int_of_num:num->int)0,(int_of_num:num->int)1),
                        ((int_of_num:num->int)0,
                         (int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1)),
                        ((int_of_num:num->int)1,(int_of_num:num->int)0),
                        ((int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1),
                         (int_of_num:num->int)0)}) /\
                  ((group_element_order:(int#int)group->int#int->num)
                   (edwards448_group:(int#int)group)
                   (p:int#int) =
                   2 EXP 3
                   ==> (p:int#int) IN
                       {((int_of_num:num->int)0,(int_of_num:num->int)1),
                        ((int_of_num:num->int)0,
                         (int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1)),
                        ((int_of_num:num->int)1,(int_of_num:num->int)0),
                        ((int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1),
                         (int_of_num:num->int)0)}) [38]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),6,10,12,14,17,16,20,37;
                  !(i:num).
                      (i:num) < 4
                      ==> (group_element_order:(int#int)group->int#int->num)
                          (edwards448_group:(int#int)group)
                          (p:int#int) =
                          2 EXP (i:num)
                      ==> (p:int#int) IN
                          {((int_of_num:num->int)0,
                            (int_of_num:num->int)1),
                           ((int_of_num:num->int)0,
                            (int_sub:int->int->int)
                            ((int_of_num:num->int)(p_448:num))
                            ((int_of_num:num->int)1)),
                           ((int_of_num:num->int)1,
                            (int_of_num:num->int)0),
                           ((int_sub:int->int->int)
                            ((int_of_num:num->int)(p_448:num))
                            ((int_of_num:num->int)1),
                            (int_of_num:num->int)0)} [39]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC EXPAND_CASES_CONV),6,10,12,14,17,16,20,38;
                  !(i:num).
                      (i:num) < 4 /\
                      (group_element_order:(int#int)group->int#int->num)
                      (edwards448_group:(int#int)group)
                      (p:int#int) =
                      2 EXP (i:num)
                      ==> (p:int#int) IN
                          {((int_of_num:num->int)0,
                            (int_of_num:num->int)1),
                           ((int_of_num:num->int)0,
                            (int_sub:int->int->int)
                            ((int_of_num:num->int)(p_448:num))
                            ((int_of_num:num->int)1)),
                           ((int_of_num:num->int)1,
                            (int_of_num:num->int)0),
                           ((int_sub:int->int->int)
                            ((int_of_num:num->int)(p_448:num))
                            ((int_of_num:num->int)1),
                            (int_of_num:num->int)0)} [40]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ]),6,10,12,14,17,16,20,39;
                  (?(i:num).
                       (i:num) <= 3 /\
                       (group_element_order:(int#int)group->int#int->num)
                       (edwards448_group:(int#int)group)
                       (p:int#int) =
                       2 EXP (i:num))
                  ==> (p:int#int) IN
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [41]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "i <= 3 <=> i < 4"); LEFT_IMP_EXISTS_THM]),6,10,12,14,17,16,20,40;
                  (num_divides:num->num->bool)
                  ((group_element_order:(int#int)group->int#int->num)
                   (edwards448_group:(int#int)group)
                  (p:int#int))
                  8
                  ==> (p:int#int) IN
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [42]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [GSYM (NUM_REDUCE_CONV (parse_term "2 EXP 3")); DIVIDES_PRIMEPOW; PRIME_2]),6,10,12,14,17,16,20,41;
                  (num_divides:num->num->bool)
                  ((group_element_order:(int#int)group->int#int->num)
                   ((subgroup_generated:(int#int)group->(int#int->bool)->(int#int)group)
                    (edwards448_group:(int#int)group)
                   (h:int#int->bool))
                  (p:int#int))
                  8
                  ==> (p:int#int) IN
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED]),6,10,12,14,17,16,20,42;
                  ((p:int#int) IN
                   (group_carrier:(int#int)group->int#int->bool)
                   ((subgroup_generated:(int#int)group->(int#int->bool)->(int#int)group)
                    (edwards448_group:(int#int)group)
                   (h:int#int->bool)) /\
                   (FINITE:(int#int->bool)->bool)
                   ((group_carrier:(int#int)group->int#int->bool)
                   ((subgroup_generated:(int#int)group->(int#int->bool)->(int#int)group)
                    (edwards448_group:(int#int)group)
                   (h:int#int->bool)))
                   ==> (num_divides:num->num->bool)
                       ((group_element_order:(int#int)group->int#int->num)
                        ((subgroup_generated:(int#int)group->(int#int->bool)->(int#int)group)
                         (edwards448_group:(int#int)group)
                        (h:int#int->bool))
                       (p:int#int))
                       ((CARD:(int#int->bool)->num)
                       ((group_carrier:(int#int)group->int#int->bool)
                       ((subgroup_generated:(int#int)group->(int#int->bool)->(int#int)group)
                        (edwards448_group:(int#int)group)
                       (h:int#int->bool)))))
                  ==> (p:int#int) IN
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [44] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [FINITE_SUBGROUP_GENERATED;
  FINITE_GROUP_CARRIER_EDWARDS448;
  CARRIER_SUBGROUP_GENERATED_SUBGROUP]),6,10,12,14,17,16,20,43;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "subgroup_generated edwards448_group h";
     parse_term "p:int#int"] GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER)),6,10,12,14,17,16,20,44;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,10,12,14,17,16,19;
              !(x:int#int).
                  (x:int#int) IN (h:int#int->bool)
                  ==> (x:int#int) IN
                      {((int_of_num:num->int)0,(int_of_num:num->int)1),
                       ((int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1)),
                       ((int_of_num:num->int)1,(int_of_num:num->int)0),
                       ((int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1),
                        (int_of_num:num->int)0)} [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:int#int")),6,10,12,14,17,16,18;
              (h:int#int->bool) SUBSET
              {((int_of_num:num->int)0,(int_of_num:num->int)1),
               ((int_of_num:num->int)0,
                (int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1)),
               ((int_of_num:num->int)1,(int_of_num:num->int)0),
               ((int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1),
                (int_of_num:num->int)0)} [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),6,10,12,14,17,16,45;
              (h:int#int->bool) SUBSET
              {((int_of_num:num->int)0,(int_of_num:num->int)1),
               ((int_of_num:num->int)0,
                (int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1)),
               ((int_of_num:num->int)1,(int_of_num:num->int)0),
               ((int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1),
                (int_of_num:num->int)0)} /\
              (FINITE:(int#int->bool)->bool)
              {((int_of_num:num->int)0,(int_of_num:num->int)1),
               ((int_of_num:num->int)0,
                (int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1)),
               ((int_of_num:num->int)1,(int_of_num:num->int)0),
               ((int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1),
                (int_of_num:num->int)0)} [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_INSERT; FINITE_EMPTY]),6,10,12,14,17,16,46;
              (CARD:(int#int->bool)->num) (h:int#int->bool) <=
              (CARD:(int#int->bool)->num)
              {((int_of_num:num->int)0,(int_of_num:num->int)1),
               ((int_of_num:num->int)0,
                (int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1)),
               ((int_of_num:num->int)1,(int_of_num:num->int)0),
               ((int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1),
                (int_of_num:num->int)0)} [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),6,10,12,14,17,16,47;
              (if (int_of_num:num->int)0,(int_of_num:num->int)1 IN
                  {((int_of_num:num->int)0,
                    (int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1)),
                   ((int_of_num:num->int)1,(int_of_num:num->int)0),
                   ((int_sub:int->int->int)
                    ((int_of_num:num->int)(p_448:num))
                    ((int_of_num:num->int)1),
                    (int_of_num:num->int)0)}
               then if (int_of_num:num->int)0,
                       (int_sub:int->int->int)
                       ((int_of_num:num->int)(p_448:num))
                       ((int_of_num:num->int)1) IN
                       {((int_of_num:num->int)1,(int_of_num:num->int)0),
                        ((int_sub:int->int->int)
                         ((int_of_num:num->int)(p_448:num))
                         ((int_of_num:num->int)1),
                         (int_of_num:num->int)0)}
                    then if (int_of_num:num->int)1,
                            (int_of_num:num->int)0 IN
                            {((int_sub:int->int->int)
                              ((int_of_num:num->int)(p_448:num))
                              ((int_of_num:num->int)1),
                              (int_of_num:num->int)0)}
                         then if (int_sub:int->int->int)
                                 ((int_of_num:num->int)(p_448:num))
                                 ((int_of_num:num->int)1),
                                 (int_of_num:num->int)0 IN
                                 {}
                              then 0
                              else (SUC:num->num) 0
                         else (SUC:num->num)
                              (if (int_sub:int->int->int)
                                  ((int_of_num:num->int)(p_448:num))
                                  ((int_of_num:num->int)1),
                                  (int_of_num:num->int)0 IN
                                  {}
                               then 0
                               else (SUC:num->num) 0)
                    else (SUC:num->num)
                         (if (int_of_num:num->int)1,
                             (int_of_num:num->int)0 IN
                             {((int_sub:int->int->int)
                               ((int_of_num:num->int)(p_448:num))
                               ((int_of_num:num->int)1),
                               (int_of_num:num->int)0)}
                          then if (int_sub:int->int->int)
                                  ((int_of_num:num->int)(p_448:num))
                                  ((int_of_num:num->int)1),
                                  (int_of_num:num->int)0 IN
                                  {}
                               then 0
                               else (SUC:num->num) 0
                          else (SUC:num->num)
                               (if (int_sub:int->int->int)
                                   ((int_of_num:num->int)(p_448:num))
                                   ((int_of_num:num->int)1),
                                   (int_of_num:num->int)0 IN
                                   {}
                                then 0
                                else (SUC:num->num) 0))
               else (SUC:num->num)
                    (if (int_of_num:num->int)0,
                        (int_sub:int->int->int)
                        ((int_of_num:num->int)(p_448:num))
                        ((int_of_num:num->int)1) IN
                        {((int_of_num:num->int)1,
                          (int_of_num:num->int)0),
                         ((int_sub:int->int->int)
                          ((int_of_num:num->int)(p_448:num))
                          ((int_of_num:num->int)1),
                          (int_of_num:num->int)0)}
                     then if (int_of_num:num->int)1,
                             (int_of_num:num->int)0 IN
                             {((int_sub:int->int->int)
                               ((int_of_num:num->int)(p_448:num))
                               ((int_of_num:num->int)1),
                               (int_of_num:num->int)0)}
                          then if (int_sub:int->int->int)
                                  ((int_of_num:num->int)(p_448:num))
                                  ((int_of_num:num->int)1),
                                  (int_of_num:num->int)0 IN
                                  {}
                               then 0
                               else (SUC:num->num) 0
                          else (SUC:num->num)
                               (if (int_sub:int->int->int)
                                   ((int_of_num:num->int)(p_448:num))
                                   ((int_of_num:num->int)1),
                                   (int_of_num:num->int)0 IN
                                   {}
                                then 0
                                else (SUC:num->num) 0)
                     else (SUC:num->num)
                          (if (int_of_num:num->int)1,
                              (int_of_num:num->int)0 IN
                              {((int_sub:int->int->int)
                                ((int_of_num:num->int)(p_448:num))
                                ((int_of_num:num->int)1),
                                (int_of_num:num->int)0)}
                           then if (int_sub:int->int->int)
                                   ((int_of_num:num->int)(p_448:num))
                                   ((int_of_num:num->int)1),
                                   (int_of_num:num->int)0 IN
                                   {}
                                then 0
                                else (SUC:num->num) 0
                           else (SUC:num->num)
                                (if (int_sub:int->int->int)
                                    ((int_of_num:num->int)(p_448:num))
                                    ((int_of_num:num->int)1),
                                    (int_of_num:num->int)0 IN
                                    {}
                                 then 0
                                 else (SUC:num->num) 0)))) <=
              4 [49]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),6,10,12,14,17,16;
              (CARD:(int#int->bool)->num)
              {((int_of_num:num->int)0,(int_of_num:num->int)1),
               ((int_of_num:num->int)0,
                (int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1)),
               ((int_of_num:num->int)1,(int_of_num:num->int)0),
               ((int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1),
                (int_of_num:num->int)0)} <=
              4 [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY]),6,10,12,14,17,16,49;
              (CARD:(int#int->bool)->num) (h:int#int->bool) <=
              (CARD:(int#int->bool)->num)
              {((int_of_num:num->int)0,(int_of_num:num->int)1),
               ((int_of_num:num->int)0,
                (int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1)),
               ((int_of_num:num->int)1,(int_of_num:num->int)0),
               ((int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1),
                (int_of_num:num->int)0)} /\
              (CARD:(int#int->bool)->num)
              {((int_of_num:num->int)0,(int_of_num:num->int)1),
               ((int_of_num:num->int)0,
                (int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1)),
               ((int_of_num:num->int)1,(int_of_num:num->int)0),
               ((int_sub:int->int->int)
                ((int_of_num:num->int)(p_448:num))
                ((int_of_num:num->int)1),
                (int_of_num:num->int)0)} <=
              4 [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,10,12,14,17,16,48,50;
              (CARD:(int#int->bool)->num) (h:int#int->bool) <= 4 [52]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS
  (parse_term
     "CARD{(&0:int,&1:int), (&0,&p_448 - &1), (&1,&0), (&p_448 - &1,&0)}")),6,10,12,14,17,16,51;
              ~(8 <= 4) [53]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),6,10,12,14,17,16;
              (CARD:(int#int->bool)->num) (h:int#int->bool) <= 4
              ==> (F:bool) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,12,14,17,16,53;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "CARD(h:int#int->bool) <= 4") MP_TAC),6,10,12,14,17,16,52,54;
            ~(?(h:int#int->bool).
                  (h:int#int->bool) subgroup_of
                  (edwards448_group:(int#int)group) /\
                  (CARD:(int#int->bool)->num) (h:int#int->bool) = 8) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "h:int#int->bool") STRIP_ASSUME_TAC)),6,10,12,14,15;
            (T:bool) /\
            ~(?(h:int#int->bool).
                  (h:int#int->bool) subgroup_of
                  (edwards448_group:(int#int)group) /\
                  (CARD:(int#int->bool)->num) (h:int#int->bool) = 8) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC []),6,10,12,14,55;
            (num_divides:num->num->bool) 8
            1453677448591213781098647615776009068707282721374636120562980398361168031692316685729566042333539007706482349672733298438190046877198232 /\
            ~(?(h:int#int->bool).
                  (h:int#int->bool) subgroup_of
                  (edwards448_group:(int#int)group) /\
                  (CARD:(int#int->bool)->num) (h:int#int->bool) = 8) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV DIVIDES_CONV)),6,10,12,14,56;
            (num_divides:num->num->bool) (2 EXP 3)
            (8 *
             181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779) /\
            ~(?(h:int#int->bool).
                  (h:int#int->bool) subgroup_of
                  (edwards448_group:(int#int)group) /\
                  (CARD:(int#int->bool)->num) (h:int#int->bool) =
                  2 EXP 3) [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),6,10,12,14,57;
            (num_divides:num->num->bool) (2 EXP 3) (8 * (n_448:num)) /\
            ~(?(h:int#int->bool).
                  (h:int#int->bool) subgroup_of
                  (edwards448_group:(int#int)group) /\
                  (CARD:(int#int->bool)->num) (h:int#int->bool) =
                  2 EXP 3) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [n_448]),6,10,12,14,58;
            ((FINITE:(int#int->bool)->bool)
             ((group_carrier:(int#int)group->int#int->bool)
             (edwards448_group:(int#int)group)) /\
             (prime:num->bool) 2 /\
             (num_divides:num->num->bool) (2 EXP 3)
             ((CARD:(int#int->bool)->num)
             ((group_carrier:(int#int)group->int#int->bool)
             (edwards448_group:(int#int)group)))
             ==> (?(h:int#int->bool).
                      (h:int#int->bool) subgroup_of
                      (edwards448_group:(int#int)group) /\
                      (CARD:(int#int->bool)->num) (h:int#int->bool) =
                      2 EXP 3))
            ==> (F:bool) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_GROUP_CARRIER_EDWARDS448; PRIME_2; NOT_IMP]),6,10,12,14,59;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "edwards448_group"; parse_term "2"; parse_term "3"]
     SYLOW_THEOREM)),6,10,12,14,60;
          ~((CARD:(int#int->bool)->num)
            ((group_carrier:(int#int)group->int#int->bool)
            (edwards448_group:(int#int)group)) =
            8 * (n_448:num)) [61]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),6,10,12,13;
          (CARD:(int#int->bool)->num)
          ((group_carrier:(int#int)group->int#int->bool)
          (edwards448_group:(int#int)group)) =
          (4 * (n_448:num)) * 2
          ==> (4 * (n_448:num)) * 2 = 4 * (n_448:num) [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "~(s = 8 * n) ==> s = (4 * n) * 2 ==> u:num = v"))),6,10,12,61;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,12,62;
        ~((d:num) = 2)
        ==> (CARD:(int#int->bool)->num)
            ((group_carrier:(int#int)group->int#int->bool)
            (edwards448_group:(int#int)group)) =
            (4 * (n_448:num)) * (d:num)
        ==> (4 * (n_448:num)) * (d:num) = 4 * (n_448:num) [63]
        proof
          assume ~((d:num) = 2) [64];
          (4 *
           181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779) *
          3 <=
          (4 *
           181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779) *
          (d:num) [65]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),6,10,64;
          ((0 <= 1 /\
            1 <
            726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439) /\
           0 <=
           726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358 /\
           726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358 <
           726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439
           ==> (CARD:(int#int->bool)->num)
               ((edwards_curve:(int)ring#int#int->int#int->bool)
               ((integer_mod_ring:num->(int)ring)
                726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439,
                (int_of_num:num->int)1,
                (int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358)) <=
               2 *
               726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439)
          ==> (CARD:(int#int->bool)->num)
              ((edwards_curve:(int)ring#int#int->int#int->bool)
              ((integer_mod_ring:num->(int)ring)
               726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439,
               (int_of_num:num->int)1,
               (int_of_num:num->int)726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358)) <
              3 *
              4 *
              181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779 [66]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),6,10,64;
          ((FINITE:(int->bool)->bool)
           ((ring_carrier:(int)ring->int->bool)
           ((integer_mod_ring:num->(int)ring) (p_448:num))) /\
           (int_of_num:num->int)(e_448:num) IN
           (ring_carrier:(int)ring->int->bool)
           ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
           (int_of_num:num->int)(d_448:num) IN
           (ring_carrier:(int)ring->int->bool)
           ((integer_mod_ring:num->(int)ring) (p_448:num))
           ==> (CARD:(int#int->bool)->num)
               ((edwards_curve:(int)ring#int#int->int#int->bool)
               ((integer_mod_ring:num->(int)ring) (p_448:num),
                (int_of_num:num->int)(e_448:num),
                (int_of_num:num->int)(d_448:num))) <=
               2 *
               (CARD:(int->bool)->num)
               ((ring_carrier:(int)ring->int->bool)
               ((integer_mod_ring:num->(int)ring) (p_448:num))))
          ==> (CARD:(int#int->bool)->num)
              ((edwards_curve:(int)ring#int#int->int#int->bool)
              ((integer_mod_ring:num->(int)ring) (p_448:num),
               (int_of_num:num->int)(e_448:num),
               (int_of_num:num->int)(d_448:num))) <
              3 * 4 * (n_448:num) [67] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC
  [FINITE_INTEGER_MOD_RING;
  CARD_INTEGER_MOD_RING;
  IN_INTEGER_MOD_RING_CARRIER;
  n_448;
  p_448;
  d_448;
  INTEGER_MOD_RING;
  e_448;
  INT_OF_NUM_CLAUSES;
  ARITH_EQ]),6,10,64,66;
          ((field:(int)ring->bool)
           ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
           (FINITE:(int->bool)->bool)
           ((ring_carrier:(int)ring->int->bool)
           ((integer_mod_ring:num->(int)ring) (p_448:num))) /\
           (int_of_num:num->int)(e_448:num) IN
           (ring_carrier:(int)ring->int->bool)
           ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
           (int_of_num:num->int)(d_448:num) IN
           (ring_carrier:(int)ring->int->bool)
           ((integer_mod_ring:num->(int)ring) (p_448:num))
           ==> (CARD:(int#int->bool)->num)
               ((edwards_curve:(int)ring#int#int->int#int->bool)
               ((integer_mod_ring:num->(int)ring) (p_448:num),
                (int_of_num:num->int)(e_448:num),
                (int_of_num:num->int)(d_448:num))) <=
               2 *
               (CARD:(int->bool)->num)
               ((ring_carrier:(int)ring->int->bool)
               ((integer_mod_ring:num->(int)ring) (p_448:num))))
          ==> (CARD:(int#int->bool)->num)
              ((edwards_curve:(int)ring#int#int->int#int->bool)
              ((integer_mod_ring:num->(int)ring) (p_448:num),
               (int_of_num:num->int)(e_448:num),
               (int_of_num:num->int)(d_448:num))) <
              3 * 4 * (n_448:num) [68]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FIELD_INTEGER_MOD_RING; PRIME_P448]),6,10,64,67;
          ((field:(int)ring->bool)
           ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
           (FINITE:(int->bool)->bool)
           ((ring_carrier:(int)ring->int->bool)
           ((integer_mod_ring:num->(int)ring) (p_448:num))) /\
           (int_of_num:num->int)(e_448:num) IN
           (ring_carrier:(int)ring->int->bool)
           ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
           (int_of_num:num->int)(d_448:num) IN
           (ring_carrier:(int)ring->int->bool)
           ((integer_mod_ring:num->(int)ring) (p_448:num)) /\
           (edwards_nonsingular:(int)ring#int#int->bool)
           ((integer_mod_ring:num->(int)ring) (p_448:num),
            (int_of_num:num->int)(e_448:num),
            (int_of_num:num->int)(d_448:num))
           ==> (CARD:(int#int->bool)->num)
               ((edwards_curve:(int)ring#int#int->int#int->bool)
               ((integer_mod_ring:num->(int)ring) (p_448:num),
                (int_of_num:num->int)(e_448:num),
                (int_of_num:num->int)(d_448:num))) <=
               2 *
               (CARD:(int->bool)->num)
               ((ring_carrier:(int)ring->int->bool)
               ((integer_mod_ring:num->(int)ring) (p_448:num))))
          ==> (CARD:(int#int->bool)->num)
              ((edwards_curve:(int)ring#int#int->int#int->bool)
              ((integer_mod_ring:num->(int)ring) (p_448:num),
               (int_of_num:num->int)(e_448:num),
               (int_of_num:num->int)(d_448:num))) <
              3 * 4 * (n_448:num) [69]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EDWARDS_NONSINGULAR_448]),6,10,64,68;
          (CARD:(int#int->bool)->num)
          ((edwards_curve:(int)ring#int#int->int#int->bool)
          ((integer_mod_ring:num->(int)ring) (p_448:num),
           (int_of_num:num->int)(e_448:num),
           (int_of_num:num->int)(d_448:num))) <
          3 * 4 * (n_448:num) [70] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (W
  ((o)
     ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) CARD_BOUND_EDWARDS_CURVE))
        lhand) snd)),6,10,64,69;
          (CARD:(int#int->bool)->num)
          ((group_carrier:(int#int)group->int#int->bool)
          (edwards448_group:(int#int)group)) <
          3 *
          4 *
          181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779 [71]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM n_448; EDWARDS448_GROUP]),6,10,64,70;
          (4 *
           181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779) *
          3 <=
          (4 *
           181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779) *
          (d:num) /\
          (CARD:(int#int->bool)->num)
          ((group_carrier:(int#int)group->int#int->bool)
          (edwards448_group:(int#int)group)) <
          3 *
          4 *
          181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779 [72]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,10,64,65,71;
          (4 * (n_448:num)) * 3 <= (4 * (n_448:num)) * (d:num) /\
          (CARD:(int#int->bool)->num)
          ((group_carrier:(int#int)group->int#int->bool)
          (edwards448_group:(int#int)group)) <
          3 * 4 * (n_448:num) [73]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [n_448]),6,10,64,72;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term "n * 3 <= n * d /\\ s < 3 * n ==> s = n * d ==> u:num = v"))),6,10,64,73;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "d = 2")),6,10,11,63;
      (CARD:(int#int->bool)->num)
      ((group_carrier:(int#int)group->int#int->bool)
      (edwards448_group:(int#int)group)) =
      (4 * (n_448:num)) * (d:num)
      ==> (4 * (n_448:num)) * (d:num) = 4 * (n_448:num) [74]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "d = 1")),6,7,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [CARD_EQ_0;
  MULT_CLAUSES;
  GROUP_CARRIER_NONEMPTY;
  FINITE_GROUP_CARRIER_EDWARDS448]),6,74;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "d = 0")),3,5;
  !(x:num).
      (CARD:(int#int->bool)->num)
      ((group_carrier:(int#int)group->int#int->bool)
      (edwards448_group:(int#int)group)) =
      (4 * (n_448:num)) * (x:num)
      ==> (CARD:(int#int->bool)->num)
          ((group_carrier:(int#int)group->int#int->bool)
          (edwards448_group:(int#int)group)) =
          4 * (n_448:num) [75]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "d:num")),2;
  (num_divides:num->num->bool)
  ((group_element_order:(int#int)group->int#int->num)
   (edwards448_group:(int#int)group)
  (EE_448:int#int))
  ((CARD:(int#int->bool)->num)
  ((group_carrier:(int#int)group->int#int->bool)
  (edwards448_group:(int#int)group)))
  ==> (CARD:(int#int->bool)->num)
      ((group_carrier:(int#int)group->int#int->bool)
      (edwards448_group:(int#int)group)) =
      4 * (n_448:num) [76]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [divides; LEFT_IMP_EXISTS_THM; GROUP_ELEMENT_ORDER_EDWARDS448_EE448]),75;
  ((EE_448:int#int) IN
   (group_carrier:(int#int)group->int#int->bool)
   (edwards448_group:(int#int)group) /\
   (FINITE:(int#int->bool)->bool)
   ((group_carrier:(int#int)group->int#int->bool)
   (edwards448_group:(int#int)group))
   ==> (num_divides:num->num->bool)
       ((group_element_order:(int#int)group->int#int->num)
        (edwards448_group:(int#int)group)
       (EE_448:int#int))
       ((CARD:(int#int->bool)->num)
       ((group_carrier:(int#int)group->int#int->bool)
       (edwards448_group:(int#int)group))))
  ==> (CARD:(int#int->bool)->num)
      ((group_carrier:(int#int)group->int#int->bool)
      (edwards448_group:(int#int)group)) =
      4 * (n_448:num) [77] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [FINITE_GROUP_CARRIER_EDWARDS448;
  FULLGENERATOR_IN_GROUP_CARRIER_EDWARDS448]),76;
  (CARD:(int#int->bool)->num)
  ((group_carrier:(int#int)group->int#int->bool)
  (edwards448_group:(int#int)group)) =
  4 * (n_448:num) [78] by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPECL [parse_term "edwards448_group"; parse_term "EE_448"]
     GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER)),77;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE; FINITE_GROUP_CARRIER_EDWARDS448]),78;
|miz}));;

let GENERATED_EDWARDS448_GROUP = Miz3_inline.prove
 (`subgroup_generated edwards448_group {EE_448} = edwards448_group`,
  ("@binding:EC/edwards448.ml:369:4:GENERATED_EDWARDS448_GROUP:0", {miz|subgroup_generated edwards448_group {EE_448} = edwards448_group
proof
  group_element_order edwards448_group EE_448 =
  CARD (group_carrier edwards448_group) [sufficient] by REWRITE_TAC
    [GROUP_ELEMENT_ORDER_EDWARDS448_EE448;
    REWRITE_RULE [HAS_SIZE] SIZE_EDWARDS448_GROUP];
qed by SIMP_TAC
  [SUBGROUP_GENERATED_ELEMENT_ORDER;
  FULLGENERATOR_IN_GROUP_CARRIER_EDWARDS448;
  FINITE_GROUP_CARRIER_EDWARDS448], sufficient;
|miz}));;

let CYCLIC_EDWARDS448_GROUP = Miz3_inline.prove
 (`cyclic_group edwards448_group`,
  ("@binding:EC/edwards448.ml:377:4:CYCLIC_EDWARDS448_GROUP:0", {miz|cyclic_group edwards448_group by MESON_TAC [CYCLIC_GROUP_ALT; GENERATED_EDWARDS448_GROUP];
|miz}));;

let ABELIAN_EDWARDS448_GROUP = Miz3_inline.prove
 (`abelian_group edwards448_group`,
  ("@binding:EC/edwards448.ml:381:4:ABELIAN_EDWARDS448_GROUP:0", {miz|abelian_group edwards448_group by MESON_TAC [CYCLIC_EDWARDS448_GROUP; CYCLIC_IMP_ABELIAN_GROUP];
|miz}));;

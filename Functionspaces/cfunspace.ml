(* ========================================================================= *)
(*                                                                           *)
(*           Library of complex function vector spaces.                      *)
(*                                                                           *)
(*   (c) Copyright, Mohamed Yousri Mahmoud, Vincent Aravantinos, 2012-2013   *)
(*                  Hardware Verification Group,                             *)
(*                  Concordia University                                     *)
(*                                                                           *)
(*           Contact: <mosolim@ece.concordia.ca>, <vincent@ece.concordia.ca> *)
(*   Last update: April 2016                                                 *)
(* ========================================================================= *)

needs "Functionspaces/utils.ml";;

(* ------------------------------------------------------------------------- *)
(* EMBEDDING OF REALS IN COMPLEX NUMBERS                                     *)
(* ------------------------------------------------------------------------- *)

let real_of_complex = new_definition
  `real_of_complex c = @r. c = Cx r`;;

let REAL_OF_COMPLEX = Miz3_inline.prove
  (`!c. real c ==> Cx(real_of_complex c) = c`,
  ("@binding:Functionspaces/cfunspace.ml:22:4:REAL_OF_COMPLEX:0", {miz|forall c. real c ==> Cx (real_of_complex c) = c by MESON_TAC [REAL; real_of_complex];
|miz}));;

let REAL_OF_COMPLEX_RE = Miz3_inline.prove
  (`!c. real c ==> real_of_complex c = Re c`,
  ("@binding:Functionspaces/cfunspace.ml:26:4:REAL_OF_COMPLEX_RE:0", {miz|forall c. real c ==> real_of_complex c = Re c by MESON_TAC [RE_CX; REAL_OF_COMPLEX];
|miz}));;

let REAL_OF_COMPLEX_CX = Miz3_inline.prove
  (`!r. real_of_complex (Cx r) = r`,
  ("@binding:Functionspaces/cfunspace.ml:30:4:REAL_OF_COMPLEX_CX:0", {miz|forall r. real_of_complex (Cx r) = r by SIMP_TAC [REAL_CX; REAL_OF_COMPLEX_RE; RE_CX];
|miz}));;

let REAL_OF_COMPLEX_NORM = Miz3_inline.prove
  (`!c. real c ==> norm c = abs (real_of_complex c)`,
  ("@binding:Functionspaces/cfunspace.ml:34:4:REAL_OF_COMPLEX_NORM:0", {miz|forall c. real c ==> norm c = abs (real_of_complex c) by IMP_REWRITE_TAC [REAL_NORM; REAL_OF_COMPLEX_RE];
|miz}));;

let REAL_OF_COMPLEX_ADD = Miz3_inline.prove
  (`!x y. real x /\ real y ==>
    real_of_complex (x+y) = real_of_complex x + real_of_complex y`,
  ("@binding:Functionspaces/cfunspace.ml:38:4:REAL_OF_COMPLEX_ADD:0", {miz|forall x y.
    real x /\ real y
    ==> real_of_complex (x + y) = real_of_complex x + real_of_complex y by MESON_TAC [REAL_ADD; REAL_OF_COMPLEX_RE; RE_ADD];
|miz}));;

let REAL_OF_COMPLEX_SUB = Miz3_inline.prove
  (`!x y. real x /\ real y ==>
    real_of_complex (x-y) = real_of_complex x - real_of_complex y`,
  ("@binding:Functionspaces/cfunspace.ml:43:4:REAL_OF_COMPLEX_SUB:0", {miz|forall x y.
    real x /\ real y
    ==> real_of_complex (x - y) = real_of_complex x - real_of_complex y by MESON_TAC [REAL_SUB; REAL_OF_COMPLEX_RE; RE_SUB];
|miz}));;

let REAL_OF_COMPLEX_ZERO = Miz3_inline.prove
  (`!x y. real x ==>
    (real_of_complex x = &0 <=> x = Cx(&0))`,
  ("@binding:Functionspaces/cfunspace.ml:48:4:REAL_OF_COMPLEX_ZERO:0", {miz|!x (y:?1827687). (real x ==> (real_of_complex x = &0 <=> x = Cx (&0))) by MESON_TAC
  [REAL_OF_COMPLEX_RE;
  real;
  SIMPLE_COMPLEX_ARITH
    `Im x = &0 ==> (Re x = &0 <=> x = Cx(&0))`];
|miz}));;

let REAL_MUL = Miz3_inline.prove
  (`!x y. real x /\ real y ==> real (x*y)`,
  ("@binding:Functionspaces/cfunspace.ml:54:4:REAL_MUL:0", {miz|forall x y. real x /\ real y ==> real (x * y) by (REWRITE_TAC [real] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

let REAL_OF_COMPLEX_MUL = Miz3_inline.prove
  (`!x y. real x /\ real y ==>
    real_of_complex (x*y) = real_of_complex x * real_of_complex y`,
  ("@binding:Functionspaces/cfunspace.ml:58:4:REAL_OF_COMPLEX_MUL:0", {miz|forall x y.
    real x /\ real y
    ==> real_of_complex (x * y) = real_of_complex x * real_of_complex y by MESON_TAC [REAL_MUL; REAL_OF_COMPLEX; CX_MUL; REAL_OF_COMPLEX_CX];
|miz}));;

let NORM2_ADD_REAL = Miz3_inline.prove
  (`!x y. real x /\ real y ==>
    norm (x + ii * y) pow 2 = norm x pow 2 + norm y pow 2`,
  ("@binding:Functionspaces/cfunspace.ml:63:4:NORM2_ADD_REAL:0", {miz|forall x y.
    real x /\ real y
    ==> norm (x + ii * y) pow 2 = norm x pow 2 + norm y pow 2 by SIMP_TAC
  [real;
  complex_norm;
  RE_ADD;
  IM_ADD;
  RE_MUL_II;
  IM_MUL_II;
  REAL_NEG_0;
  REAL_ADD_LID;
  REAL_ADD_RID;
  REAL_POW_ZERO;
  ARITH_RULE `~(2=0)`;
  REAL_LE_POW_2;
  SQRT_POW_2;
  REAL_LE_ADD];
|miz}));;

let real_thms = ref [];;
let add_real_thm thm = real_thms := GIMP_IMP thm :: !real_thms;;
let add_real_thms = List.iter add_real_thm;;

let REAL_TAC ?(alternatives=[]) g =
  let is_meta_variable v = try (fst (dest_var v)).[0] = '_' with _ -> false in
  let contain_meta_variable = can (find_term is_meta_variable) in
  let MATCH_MP_TAC x =
    (fun g -> MATCH_MP_TAC x g) THEN (fun (_,concl as g) ->
      if contain_meta_variable concl then NO_TAC g else ALL_TAC g) in
  let TRY_REAL_THM = ASM (MAP_FIRST (fun x ->
    MATCH_ACCEPT_TAC x ORELSE MATCH_MP_TAC x)) !real_thms in
  let LOOP = TRY_REAL_THM ORELSE (ASM_SIMP_TAC[] THEN NO_TAC)
    ORELSE (CHANGED_TAC (ASM_SIMP_TAC[real]) THEN CONV_TAC COMPLEX_FIELD)
    ORELSE FIRST alternatives in
  (REPEAT STRIP_TAC
  THEN (fun (_,concl as g) ->
    if not (repeat rator concl = `real :complex -> bool`)
    then FAIL_TAC "bad goal" g
    else CHANGED_TAC (REPEAT (LOOP THEN REPEAT CONJ_TAC)) g)) g;;

add_real_thm REAL_MUL;;


(* ------------------------------------------------------------------------- *)
(* MAP OVER FUNCTIONS                                                        *)
(* ------------------------------------------------------------------------- *)

let fun_map2 = new_definition
  `fun_map2 (f:B->C->D) (g1:A->B) (g2:A->C) = \x. f (g1 x) (g2 x)`;;

let FUN_MAP2_THM = Miz3_inline.prove
  (`!f g1 g2 x. fun_map2 f g1 g2 x = f (g1 x) (g2 x)`,
  ("@binding:Functionspaces/cfunspace.ml:101:4:FUN_MAP2_THM:0", {miz|!(f:?1827846->?1827845->?1827834) (g1:?1827848->?1827846) g2 x. (fun_map2 f g1 g2 x = f (g1 x) (g2 x)) by REWRITE_TAC [fun_map2];
|miz}));;

let K_DEF = new_definition
  `K (x:A) = \y:B. x`;;

let K_THM = Miz3_inline.prove
  (`!x y. K x y = x`,
  ("@binding:Functionspaces/cfunspace.ml:108:4:K_THM:0", {miz|!(x:?1827865) (y:?1827868). (K x y = x) by REWRITE_TAC [K_DEF];
|miz}));;

let fun_map_defs = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:112:4:fun_map_defs:0" {miz|(!(x:A). (K:A->B->A) (x:A) = (\(y:B). (x:A))) /\
(!(f:B->C) (g:A->B).
     (f:B->C) o (g:A->B) = (\(x:A). (f:B->C) ((g:A->B) (x:A)))) /\
(!(f:B->C->D) (g1:A->B) (g2:A->C).
     (fun_map2:(B->C->D)->(A->B)->(A->C)->A->D) (f:B->C->D) (g1:A->B)
     (g2:A->C) =
     (\(x:A). (f:B->C->D) ((g1:A->B) (x:A)) ((g2:A->C) (x:A)))) [1] by ACCEPT_TAC (CONJS [K_DEF; o_DEF; fun_map2]);
|miz});;

let FUN_MAP_THMS = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:114:4:FUN_MAP_THMS:0" {miz|(!(x :?1827865). (!(y :?1827868). K x y = x)) /\
(!(f :B->C). (!(g :A->B). !x. (f o g) x = f (g x))) /\
(!(f :?1827846->?1827845->?1827834).
 (!(g1 :?1827848->?1827846).
  !g2 x. fun_map2 f g1 g2 x = f (g1 x) (g2 x))) [1] by MIZ3_HOL_RULE (CONJS [K_THM; o_THM; FUN_MAP2_THM]);
|miz});;


(* --------------------------------------------------------------------------- *)
(* COMPLEX VALUED FUNCTIONS                                                    *)
(* --------------------------------------------------------------------------- *)

new_type_abbrev("cfun",`:A->complex`);;
new_type_abbrev("cfunB",`:B->complex`);;
new_type_abbrev("cfunC",`:C->complex`);;

let cfun_add = new_definition
  `cfun_add:cfun->cfun->cfun = fun_map2 (+)`;;

let cfun_smul = new_definition
  `cfun_smul (a:complex) :cfun->cfun = (o) (( * ) a)`;;

let cfun_neg = new_definition
  `cfun_neg:cfun->cfun = (o) (--)`;;

let cfun_sub = new_definition
  `cfun_sub:cfun->cfun->cfun = fun_map2 (-)`;;

let cfun_zero = new_definition
  `cfun_zero:cfun = K (Cx(&0))`;;

let cfun_cnj = new_definition
  `cfun_cnj:cfun->cfun = (o) cnj`;;

let cfun_defs = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:143:4:cfun_defs:0" {miz|(cfun_add :(A->real^2)->(A->real^2)->A->real^2) = fun_map2 vector_add /\
(cfun_sub :(A->real^2)->(A->real^2)->A->real^2) = fun_map2 vector_sub /\
(!a. (cfun_smul a :(A->real^2)->A->real^2) = (o) (complex_mul a)) /\
(cfun_neg :(A->real^2)->A->real^2) = (o) vector_neg /\
cfun_cnj = ((o) cnj :(A->real^2)->A->real^2) /\
cfun_zero = (K :real^2->A->real^2) (Cx (real_of_num 0)) [1] by ACCEPT_TAC (CONJS [cfun_add; cfun_sub; cfun_smul; cfun_neg; cfun_cnj; cfun_zero]);
|miz});;

make_overloadable "%" `:A->B->B`;;
parse_as_infix("%",(25,"left"));;

let prioritize_cfun () =
  overload_interface("+",`cfun_add:cfun->cfun->cfun`);
  overload_interface("%",`cfun_smul:complex->cfun->cfun`);
  overload_interface("--",`cfun_neg : cfun->cfun`);
  overload_interface("-",`cfun_sub:cfun->cfun->cfun`);;

prioritize_cfun ();;

(* Intended restriction of FUN_EQ_THM to the type :cfun *)
let CFUN_EQ = Miz3_inline.prove
  (`!f g:cfun. f = g <=> !x. f x = g x`,
  ("@binding:Functionspaces/cfunspace.ml:157:4:CFUN_EQ:0", {miz|!(f:A->real^2) g. (f = g <=> (forall x. f x = g x)) by REWRITE_TAC [FUN_EQ_THM];
|miz}));;

let CFUN_TO_COMPLEX = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:161:4:CFUN_TO_COMPLEX:0" {miz|((!(x:?1827865) (y:?1827868).
      (K:?1827865->?1827868->?1827865) (x:?1827865) (y:?1827868) =
      (x:?1827865)) /\
 (!(f:B->C) (g:A->B) (x:A).
      ((f:B->C) o (g:A->B)) (x:A) = (f:B->C) ((g:A->B) (x:A))) /\
 (!(f:?1827846->?1827845->?1827834) (g1:?1827848->?1827846) (g2:?1827848->?1827845) 
      (x:?1827848).
      (fun_map2:(?1827846->?1827845->?1827834)->(?1827848->?1827846)->(?1827848->?1827845)->?1827848->?1827834)
      (f:?1827846->?1827845->?1827834)
      (g1:?1827848->?1827846)
      (g2:?1827848->?1827845)
      (x:?1827848) =
      (f:?1827846->?1827845->?1827834)
      ((g1:?1827848->?1827846) (x:?1827848))
      ((g2:?1827848->?1827845) (x:?1827848)))) /\
((cfun_add:(A->real^2)->(A->real^2)->A->real^2) =
 (fun_map2:(real^2->real^2->real^2)->(A->real^2)->(A->real^2)->A->real^2)
 (vector_add:real^2->real^2->real^2) /\
 (cfun_sub:(A->real^2)->(A->real^2)->A->real^2) =
 (fun_map2:(real^2->real^2->real^2)->(A->real^2)->(A->real^2)->A->real^2)
 (vector_sub:real^2->real^2->real^2) /\
 (!(a:real^2).
      (cfun_smul:real^2->(A->real^2)->A->real^2) (a:real^2) =
      ((o):(real^2->real^2)->(A->real^2)->A->real^2)
      ((complex_mul:real^2->real^2->real^2) (a:real^2))) /\
 (cfun_neg:(A->real^2)->A->real^2) =
 ((o):(real^2->real^2)->(A->real^2)->A->real^2)
 (vector_neg:real^2->real^2) /\
 (cfun_cnj:(A->real^2)->A->real^2) =
 ((o):(real^2->real^2)->(A->real^2)->A->real^2) (cnj:real^2->real^2) /\
 (cfun_zero:A->real^2) =
 (K:real^2->A->real^2) ((Cx:real->real^2) ((real_of_num:num->real) 0))) /\
(!(f:A->real^2) (g:A->real^2).
     ((f:A->real^2) = (g:A->real^2)) =
     (!(x:A). (f:A->real^2) (x:A) = (g:A->real^2) (x:A))) [1] by MIZ3_HOL_RULE (CONJS [FUN_MAP_THMS; cfun_defs; CFUN_EQ]);
|miz});;


(* General tactic *)

let CFUN_ARITH_TAC =
  let lemma = MESON[] `(!x. P x <=> Q x) ==> (!x. P x) = (!x. Q x)` in
  REWRITE_TAC[CFUN_TO_COMPLEX]
  THEN (CONV_TAC COMPLEX_FIELD
     ORELSE SIMPLE_COMPLEX_ARITH_TAC
    ORELSE (REPEAT STRIP_TAC THEN CONV_TAC PRENEX_CONV
      THEN MATCH_MP_TAC lemma THEN CONV_TAC COMPLEX_FIELD));;

let CFUN_ARITH t = prove(t,CFUN_ARITH_TAC);;


(* Properties *)



let CFUN_SUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:181:4:CFUN_SUB:0" {miz|!(f:?1828007->real^2) g. (f - g = (\x. f x - g x)) by CFUN_ARITH;
|miz});;

let CFUN_SUB_THM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:183:4:CFUN_SUB_THM:0" {miz|parameter x be ?1828032;
forall f g. (f - g) x = f x - g x by CFUN_ARITH;
|miz});;

let CFUN_ADD = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:185:4:CFUN_ADD:0" {miz|!(f:?1828058->real^2) g. (f + g = (\x. f x + g x)) by CFUN_ARITH;
|miz});;

let CFUN_ADD_THM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:187:4:CFUN_ADD_THM:0" {miz|parameter x be ?1828083;
forall f g. (f + g) x = f x + g x by CFUN_ARITH;
|miz});;

let CFUN_SMUL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:189:4:CFUN_SMUL:0" {miz|!a (f:?1828107->real^2). (a % f = (\x. a * f x)) by CFUN_ARITH;
|miz});;

let CFUN_NEG_LAMBDA = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:191:4:CFUN_NEG_LAMBDA:0" {miz|!(f:?1828125->real^2). (--f = (\x. --f x)) by CFUN_ARITH;
|miz});;

let CFUN_SMUL_LNEG = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:193:4:CFUN_SMUL_LNEG:0" {miz|!a (f:?1828153->real^2). (--a % f = --(a % f)) by CFUN_ARITH;
|miz});;

let CFUN_SMUL_RNEG = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:195:4:CFUN_SMUL_RNEG:0" {miz|!a (f:?1828183->real^2). (a % --f = --(a % f)) by CFUN_ARITH;
|miz});;

let CFUN_ADD_SYM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:197:4:CFUN_ADD_SYM:0" {miz|!(x:?1828208->real^2) y. (x + y = y + x) by CFUN_ARITH;
|miz});;

let CFUN_ADD_ASSOC = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:199:4:CFUN_ADD_ASSOC:0" {miz|!(x:?1828242->real^2) y z. ((x + y) + z = x + y + z) by CFUN_ARITH;
|miz});;

let CFUN_SUB_NEG = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:201:4:CFUN_SUB_NEG:0" {miz|!(x:?1828269->real^2) y. (x - y = x + --y) by CFUN_ARITH;
|miz});;

let CFUN_SMUL_LZERO = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:203:4:CFUN_SMUL_LZERO:0" {miz|!(x:?1828287->real^2). (Cx (&0) % x = cfun_zero) by CFUN_ARITH;
|miz});;

let CFUN_ADD_LID = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:205:4:CFUN_ADD_LID:0" {miz|!(x:?1828302->real^2). (cfun_zero + x = x) by CFUN_ARITH;
|miz});;

let CFUN_ADD_RID = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:207:4:CFUN_ADD_RID:0" {miz|!(x:?1828316->real^2). (x + cfun_zero = x) by CFUN_ARITH;
|miz});;

let CFUN_SUB_RID = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:209:4:CFUN_SUB_RID:0" {miz|!(x:?1828330->real^2). (x - cfun_zero = x) by CFUN_ARITH;
|miz});;

let CFUN_SMUL_RZERO = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:211:4:CFUN_SMUL_RZERO:0" {miz|!a. (a % (cfun_zero :?1828344->real^2) = (cfun_zero :?1828344->real^2)) by CFUN_ARITH;
|miz});;

let CFUN_SUB_REFL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:213:4:CFUN_SUB_REFL:0" {miz|!(x:?1828359->real^2). (x - x = cfun_zero) by CFUN_ARITH;
|miz});;

let CFUN_ZERO_CLAUSES =
  (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:215:4:CFUN_ZERO_CLAUSES:0" {miz|(!(x :?1828359->real^2). cfun_sub x x = cfun_zero) /\
(!(x :?1828316->real^2). cfun_add x cfun_zero = x) /\
(!(x :?1828287->real^2). cfun_smul (Cx (real_of_num 0)) x = cfun_zero) /\
(!a.
     cfun_smul a (cfun_zero :?1828344->real^2) =
     (cfun_zero :?1828344->real^2)) [1] by MIZ3_HOL_RULE (CONJS [CFUN_SUB_REFL; CFUN_ADD_RID; CFUN_SMUL_LZERO; CFUN_SMUL_RZERO]);
|miz});;

let CFUN_SMUL_SYM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:218:4:CFUN_SMUL_SYM:0" {miz|!a b (x:?1828388->real^2). (a % (b % x) = b % (a % x)) by CFUN_ARITH;
|miz});;

let CFUN_SMUL_DIS = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:220:4:CFUN_SMUL_DIS:0" {miz|!a (x:?1828430->real^2) y. (a % (x + y) = a % x + a % y) by CFUN_ARITH;
|miz});;

let CFUN_SMUL_ASSOC = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:222:4:CFUN_SMUL_ASSOC:0" {miz|!a b (x:?1828462->real^2). (a % (b % x) = (a * b) % x) by CFUN_ARITH;
|miz});;

let CFUN_ADD_RDISTRIB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:224:4:CFUN_ADD_RDISTRIB:0" {miz|!a b (x:?1828505->real^2). ((a + b) % x = a % x + b % x) by CFUN_ARITH;
|miz});;

let CFUN_SUB_RDISTRIB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:226:4:CFUN_SUB_RDISTRIB:0" {miz|!a b (x:?1828546->real^2). ((a - b) % x = a % x - b % x) by CFUN_ARITH;
|miz});;

let CFUN_SUB_RADD = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:228:4:CFUN_SUB_RADD:0" {miz|!(x:?1828585->real^2) y z. (x - (y + z) = x - y - z) by CFUN_ARITH;
|miz});;

let CFUN_ADD_RSUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:230:4:CFUN_ADD_RSUB:0" {miz|!(x:?1828621->real^2) y z. (x + y - z = (x + y) - z) by CFUN_ARITH;
|miz});;

let CFUN_SUB_ADD = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:232:4:CFUN_SUB_ADD:0" {miz|!(x:?1828657->real^2) y z. (x - y + z = (x + z) - y) by CFUN_ARITH;
|miz});;

let CFUN_SUB_SUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:234:4:CFUN_SUB_SUB:0" {miz|!(x:?1828693->real^2) y z. (x - (y - z) = x - y + z) by CFUN_ARITH;
|miz});;

let CFUN_EQ_LSUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:236:4:CFUN_EQ_LSUB:0" {miz|!(x:?1828726->real^2) y z. (x - y = z <=> x = z + y) by CFUN_ARITH;
|miz});;

let CFUN_EQ_RSUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:238:4:CFUN_EQ_RSUB:0" {miz|!(x:?1828757->real^2) y z. (x = y - z <=> x + z = y) by CFUN_ARITH;
|miz});;

let CFUN_ZERO_ADD = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:240:4:CFUN_ZERO_ADD:0" {miz|!(x:?1828781->real^2) y. (y + x = x <=> y = cfun_zero) by CFUN_ARITH;
|miz});;

let CFUN_SUB_LDISTRIB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:242:4:CFUN_SUB_LDISTRIB:0" {miz|!a (x:?1828816->real^2) y. (a % (x - y) = a % x - a % y) by CFUN_ARITH;
|miz});;

let CFUN_ADD_LDISTRIB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:244:4:CFUN_ADD_LDISTRIB:0" {miz|!a (x:?1828857->real^2) y. (a % (x + y) = a % x + a % y) by CFUN_ARITH;
|miz});;

let CFUN_SMUL_DISTRIB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:246:4:CFUN_SMUL_DISTRIB:0" {miz|!a b (f:?1828889->real^2). (a % (b % f) = (a * b) % f) by CFUN_ARITH;
|miz});;

let CFUN_SMUL_LID = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:248:4:CFUN_SMUL_LID:0" {miz|!(v:?1828909->real^2). (Cx (&1) % v = v) by CFUN_ARITH;
|miz});;

let CFUN_SMUL_LID_NEG = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:250:4:CFUN_SMUL_LID_NEG:0" {miz|!(v:?1828935->real^2). (--Cx (&1) % v = --v) by CFUN_ARITH;
|miz});;

let CFUN_EQ_NEG2 = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:252:4:CFUN_EQ_NEG2:0" {miz|!(x:?1828961->real^2) y. (--x = --y <=> x = y) by CFUN_ARITH;
|miz});;

let CFUN_EQ_ADD_LCANCEL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:254:4:CFUN_EQ_ADD_LCANCEL:0" {miz|!(x:?1828992->real^2) y z. (x + y = x + z <=> y = z) by CFUN_ARITH;
|miz});;

let CFUN_EQ_ADD_RCANCEL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:256:4:CFUN_EQ_ADD_RCANCEL:0" {miz|!(x:?1829023->real^2) y z. (x + z = y + z <=> x = y) by CFUN_ARITH;
|miz});;

let CFUN_EQ_SUB_LCANCEL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:258:4:CFUN_EQ_SUB_LCANCEL:0" {miz|!(x:?1829054->real^2) y z. (x - y = x - z <=> y = z) by CFUN_ARITH;
|miz});;

let CFUN_EQ_SUB_RADD = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:260:4:CFUN_EQ_SUB_RADD:0" {miz|!(x:?1829085->real^2) y z. (x - y = z <=> x = z + y) by CFUN_ARITH;
|miz});;

let CFUN_SUB_ADD2 = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:262:4:CFUN_SUB_ADD2:0" {miz|!(x:?1829107->real^2) y. (y + x - y = x) by CFUN_ARITH;
|miz});;

let CFUN_SUB_0 = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:264:4:CFUN_SUB_0:0" {miz|!(x:?1829131->real^2) y. (x - y = cfun_zero <=> x = y) by CFUN_ARITH;
|miz});;

let CFUN_ENTIRE = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:266:4:CFUN_ENTIRE:0" {miz|!a (x:?1829162->real^2). (a % x = cfun_zero <=> a = Cx (&0) \/ x = cfun_zero) by CFUN_ARITH;
|miz});;

let CFUN_EQ_SMUL_LCANCEL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:269:4:CFUN_EQ_SMUL_LCANCEL:0" {miz|!(x:?1829188->real^2) y a. (a % x = a % y <=> a = Cx (&0) \/ x = y) by CFUN_ARITH;
|miz});;

let CFUN_EQ_SMUL_LCANCEL2 = Miz3_inline.prove
  (`!a x y. ~(a=Cx(&0)) ==> (a % x = y <=> x = inv a % y)`,
  ("@binding:Functionspaces/cfunspace.ml:272:4:CFUN_EQ_SMUL_LCANCEL2:0", {miz|!a (x:?1829263->real^2) y. (~(a = Cx (&0)) ==> (a % x = y <=> x = inv a % y))
proof
  forall a (x :?1829263->real^2) y.
      ~(a = Cx (&0))
      ==> ((forall x'. a * (x :?1829263->real^2) x' = y x') <=>
           (forall x'. (x :?1829263->real^2) x' = inv a * y x')) [sufficient]
  proof
    let a be real^2;
    let x y be ?1829263->real^2;
    assume ~(a = Cx (&0)) [hyp];
    now [sufficient3]
      let x' be ?1829263;
      thus a * x x' = y x' <=> x x' = inv a * y x'
      proof
        ~(a = Cx (&0)) ==> (a * x x' = y x' <=> x x' = inv a * y x') [sufficient4] by CONV_TAC COMPLEX_FIELD;
      qed by MATCH_MP_TAC, sufficient4, hyp;
    end;
    forall x'. a * x x' = y x' <=> x x' = inv a * y x' [sufficient2] by GEN_TAC, hyp, sufficient3;
  qed by MATCH_MP_TAC
    (MESON [] `(!x. P x <=> Q x) ==> (!x. P x) = (!x. Q x)`), sufficient2;
qed by REWRITE_TAC [CFUN_TO_COMPLEX], sufficient;
|miz}));;

(* Sub-space *)
let is_cfun_subspace = new_definition
  `is_cfun_subspace (spc:cfun->bool) <=>
    cfun_zero IN spc /\
    !x. x IN spc ==> (!a. a % x IN spc) /\ !y. y IN spc ==> x+y IN spc`;;

let CFUN_SUBSPACE_ZERO = Miz3_inline.prove
  (`!s. is_cfun_subspace s ==> cfun_zero IN s`,
  ("@binding:Functionspaces/cfunspace.ml:284:4:CFUN_SUBSPACE_ZERO:0", {miz|!(s:(?1829328->real^2)->bool). (is_cfun_subspace s ==> cfun_zero IN s) by SIMP_TAC [is_cfun_subspace];
|miz}));;

let CFUN_SUBSPACE_SMUL = Miz3_inline.prove
  (`!s a x. is_cfun_subspace s /\ x IN s ==> a%x IN s`,
  ("@binding:Functionspaces/cfunspace.ml:288:4:CFUN_SUBSPACE_SMUL:0", {miz|!(s:(?1829351->real^2)->bool) a x. (is_cfun_subspace s /\ x IN s ==> a % x IN s) by SIMP_TAC [is_cfun_subspace];
|miz}));;

let CFUN_SUBSPACE_ADD = Miz3_inline.prove
  (`!s x y. is_cfun_subspace s /\ x IN s /\ y IN s ==> x+y IN s`,
  ("@binding:Functionspaces/cfunspace.ml:292:4:CFUN_SUBSPACE_ADD:0", {miz|!(s:(?1829396->real^2)->bool) x y. (is_cfun_subspace s /\ x IN s /\ y IN s ==> x + y IN s) by SIMP_TAC [is_cfun_subspace];
|miz}));;

let CFUN_SUBSPACE_NEG = Miz3_inline.prove
  (`!s x. is_cfun_subspace s /\ x IN s ==> --x IN s`,
  ("@binding:Functionspaces/cfunspace.ml:296:4:CFUN_SUBSPACE_NEG:0", {miz|!(s:(?1829421->real^2)->bool) x. (is_cfun_subspace s /\ x IN s ==> --x IN s) by SIMP_TAC [GSYM CFUN_SMUL_LID_NEG; CFUN_SUBSPACE_SMUL];
|miz}));;

let CFUN_SUBSPACE_SUB = Miz3_inline.prove
  (`!s x y. is_cfun_subspace s /\ x IN s /\ y IN s ==> x-y IN s`,
  ("@binding:Functionspaces/cfunspace.ml:300:4:CFUN_SUBSPACE_SUB:0", {miz|!(s:(?1829456->real^2)->bool) x y. (is_cfun_subspace s /\ x IN s /\ y IN s ==> x - y IN s) by SIMP_TAC [CFUN_SUB_NEG; CFUN_SUBSPACE_NEG; CFUN_SUBSPACE_ADD];
|miz}));;

let CFUN_SUBSPACE_SING_CFUNZERO = Miz3_inline.prove
  (`is_cfun_subspace {cfun_zero}`,
  ("@binding:Functionspaces/cfunspace.ml:304:4:CFUN_SUBSPACE_SING_CFUNZERO:0", {miz|(is_cfun_subspace :((?1829464->real^2)->bool)->bool) {cfun_zero} by SIMP_TAC [is_cfun_subspace; IN_SING; CFUN_SMUL_RZERO; CFUN_ADD_RID];
|miz}));;


(* ------------------------------------------------------------------------- *)
(* EMBEDDING COMPLEX NUMBERS IN CFUNS                                        *)
(* ------------------------------------------------------------------------- *)

let SING_IND,SING_REC = define_type "singleton = SING_ELT";;

let SING_EQ = Miz3_inline.prove
  (`!x. x = SING_ELT`,
  ("@binding:Functionspaces/cfunspace.ml:315:4:SING_EQ:0", {miz|forall x. x = SING_ELT
proof
  SING_ELT = SING_ELT [sufficient] by REFL_TAC;
qed by MATCH_MP_TAC SING_IND, sufficient;
|miz}));;

let cfun_of_complex = new_definition
  `cfun_of_complex = K :complex->singleton->complex`;;

let CFUN_OF_COMPLEX_ADD = Miz3_inline.prove
  (`!x y. cfun_of_complex (x+y) = cfun_of_complex x + cfun_of_complex y`,
  ("@binding:Functionspaces/cfunspace.ml:322:4:CFUN_OF_COMPLEX_ADD:0", {miz|forall x y.
    cfun_of_complex (x + y) = cfun_of_complex x + cfun_of_complex y by (REWRITE_TAC [cfun_of_complex] THEN CFUN_ARITH_TAC);
|miz}));;

let CFUN_OF_COMPLEX_SUB = Miz3_inline.prove
  (`!x y. cfun_of_complex (x-y) = cfun_of_complex x - cfun_of_complex y`,
  ("@binding:Functionspaces/cfunspace.ml:326:4:CFUN_OF_COMPLEX_SUB:0", {miz|forall x y.
    cfun_of_complex (x - y) = cfun_of_complex x - cfun_of_complex y by (REWRITE_TAC [cfun_of_complex] THEN CFUN_ARITH_TAC);
|miz}));;

let CFUN_OF_COMPLEX_NEG = Miz3_inline.prove
  (`!x. cfun_of_complex (--x) = -- cfun_of_complex x`,
  ("@binding:Functionspaces/cfunspace.ml:330:4:CFUN_OF_COMPLEX_NEG:0", {miz|forall x. cfun_of_complex (--x) = --cfun_of_complex x by (REWRITE_TAC [cfun_of_complex] THEN CFUN_ARITH_TAC);
|miz}));;

let CFUN_OF_COMPLEX_SMUL = Miz3_inline.prove
  (`!a x. cfun_of_complex (a*x) = a % cfun_of_complex x`,
  ("@binding:Functionspaces/cfunspace.ml:334:4:CFUN_OF_COMPLEX_SMUL:0", {miz|forall a x. cfun_of_complex (a * x) = a % cfun_of_complex x by (REWRITE_TAC [cfun_of_complex] THEN CFUN_ARITH_TAC);
|miz}));;

let CFUN_OF_COMPLEX_CNJ = Miz3_inline.prove
  (`!x. cfun_of_complex (cnj x) = cfun_cnj (cfun_of_complex x)`,
  ("@binding:Functionspaces/cfunspace.ml:338:4:CFUN_OF_COMPLEX_CNJ:0", {miz|forall x. cfun_of_complex (cnj x) = cfun_cnj (cfun_of_complex x) by (REWRITE_TAC [cfun_of_complex] THEN CFUN_ARITH_TAC);
|miz}));;

let CFUN_OF_COMPLEX_ZERO = Miz3_inline.prove
  (`cfun_of_complex (Cx(&0)) = cfun_zero`,
  ("@binding:Functionspaces/cfunspace.ml:342:4:CFUN_OF_COMPLEX_ZERO:0", {miz|cfun_of_complex (Cx (&0)) = cfun_zero by (REWRITE_TAC [cfun_of_complex] THEN CFUN_ARITH_TAC);
|miz}));;

let complex_of_cfun = new_definition
  `complex_of_cfun f :complex = f SING_ELT`;;

let COMPLEX_OF_CFUN_ADD = Miz3_inline.prove
  (`!x y. complex_of_cfun (x + y) = complex_of_cfun x + complex_of_cfun y`,
  ("@binding:Functionspaces/cfunspace.ml:349:4:COMPLEX_OF_CFUN_ADD:0", {miz|forall x y.
    complex_of_cfun (x + y) = complex_of_cfun x + complex_of_cfun y by (REWRITE_TAC [complex_of_cfun] THEN CFUN_ARITH_TAC);
|miz}));;

let COMPLEX_OF_CFUN_SUB = Miz3_inline.prove
  (`!x y. complex_of_cfun (x - y) = complex_of_cfun x - complex_of_cfun y`,
  ("@binding:Functionspaces/cfunspace.ml:353:4:COMPLEX_OF_CFUN_SUB:0", {miz|forall x y.
    complex_of_cfun (x - y) = complex_of_cfun x - complex_of_cfun y by (REWRITE_TAC [complex_of_cfun] THEN CFUN_ARITH_TAC);
|miz}));;

let COMPLEX_OF_CFUN_NEG = Miz3_inline.prove
  (`!x. complex_of_cfun (--x) = -- complex_of_cfun x`,
  ("@binding:Functionspaces/cfunspace.ml:357:4:COMPLEX_OF_CFUN_NEG:0", {miz|forall x. complex_of_cfun (--x) = --complex_of_cfun x by (REWRITE_TAC [complex_of_cfun] THEN CFUN_ARITH_TAC);
|miz}));;

let COMPLEX_OF_CFUN_SMUL = Miz3_inline.prove
  (`!a x. complex_of_cfun (a % x) = a * complex_of_cfun x`,
  ("@binding:Functionspaces/cfunspace.ml:361:4:COMPLEX_OF_CFUN_SMUL:0", {miz|forall a x. complex_of_cfun (a % x) = a * complex_of_cfun x by (REWRITE_TAC [complex_of_cfun] THEN CFUN_ARITH_TAC);
|miz}));;

let COMPLEX_OF_CFUN_OF_COMPLEX = Miz3_inline.prove
  (`complex_of_cfun o cfun_of_complex = I`,
  ("@binding:Functionspaces/cfunspace.ml:365:4:COMPLEX_OF_CFUN_OF_COMPLEX:0", {miz|complex_of_cfun o cfun_of_complex = I by REWRITE_TAC [complex_of_cfun; cfun_of_complex; o_DEF; K_THM; I_DEF];
|miz}));;

let CFUN_OF_COMPLEX_OF_CFUN = Miz3_inline.prove
  (`cfun_of_complex o complex_of_cfun = I`,
  ("@binding:Functionspaces/cfunspace.ml:369:4:CFUN_OF_COMPLEX_OF_CFUN:0", {miz|cfun_of_complex o complex_of_cfun = I
proof
  (((!) :((singleton->real^2)->bool)->bool)
   (\(x :singleton->real^2).
    (((!) :(singleton->bool)->bool)
     (\(x' :singleton).
      ((((=) :real^2->real^2->bool)
        ((x :singleton->real^2) (SING_ELT :singleton)))
       ((x :singleton->real^2) (x' :singleton))))))) [sufficient] by (ONCE_REWRITE_TAC [SING_EQ] THEN REWRITE_TAC []);
qed by REWRITE_TAC
  [complex_of_cfun; cfun_of_complex; o_DEF; K_DEF; FUN_EQ_THM; I_THM], sufficient;
|miz}));;


(* ------------------------------------------------------------------------- *)
(* INNER PRODUCT                                                             *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("inprod",`:cfun->cfun->complex`);;

parse_as_infix("equv",(24,"left"));;

let are_equv = new_definition
        ` ((f:cfun) equv (g:cfun)) inprod <=> inprod (f-g) (f-g) = Cx(&0)`;;

new_type_abbrev("inner_space",`:(cfun->bool)#inprod`);;

let is_inner_space = new_definition
  `is_inner_space ((s,inprod):inner_space) <=>
    is_cfun_subspace s /\
    !x. x IN s ==>
      real (inprod x x) /\ &0 <= real_of_complex (inprod x x)
      /\ !y. y IN s ==>
             (inprod x x = Cx(&0) ==> inprod y x = Cx(&0))
        /\ cnj (inprod y x) = inprod x y /\
        (!a. inprod x (a%y) = a * (inprod x y))
        /\ !z. z IN s ==> inprod (x+y) z = inprod x z + inprod y z`;;

(* EVERY THEOREM proved using "inner_space_prove" implicitly has the assumption
 * "!s inprod. is_inner_space (s,inprod) ==>"
 *)
let inner_space_parse s =
  parse_term (`!s inprod. is_inner_space (s,inprod) ==> :` ^ s);;

let inner_space_prove (s,p) = prove(gimp_imp (inner_space_parse s),p);;
let inner_space_g s = g (gimp_imp (inner_space_parse s));;

let full_inner_space_parse s = parse_term (`!is. is_inner_space is ==> :` ^ s);;
let full_inner_space_prove (s,p) =
  prove(gimp_imp (full_inner_space_parse s),p);;
let full_inner_space_g s = g (gimp_imp (full_inner_space_parse s));;

let FORALL_INNER_SPACE_THM = Miz3_inline.prove
  (`!P. (!is:inner_space. P is) <=> !s inprod. P (s,inprod)`,
  ("@binding:Functionspaces/cfunspace.ml:413:4:FORALL_INNER_SPACE_THM:0", {miz|!(P:((A->real^2)->bool)#((A->real^2)->(A->real^2)->real^2)->bool). ((forall is. P is) <=> (forall s inprod. P (s,inprod))) by REWRITE_TAC [FORALL_PAIR_THM];
|miz}));;


let INNER_SPACE_IS_SUBSPACE = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:418:4:INNER_SPACE_IS_SUBSPACE:0" {miz|!(s:(?1829893->real^2)->bool) inprod. (is_inner_space (s,inprod) ==> is_cfun_subspace s) by SIMP_TAC [is_inner_space];
|miz});;

  let INNER_SPACE_ZERO = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:422:6:INNER_SPACE_ZERO:0" {miz|!(s:(?1829912->real^2)->bool) inprod. (is_inner_space (s,inprod) ==> cfun_zero IN s) by MESON_TAC [INNER_SPACE_IS_SUBSPACE; CFUN_SUBSPACE_ZERO];
|miz});;

let INNER_SPACE_SMUL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:426:4:INNER_SPACE_SMUL:0" {miz|!(s:(?1829933->real^2)->bool) inprod x a. (is_inner_space (s,inprod) /\ x IN s ==> a % x IN s) by MESON_TAC [INNER_SPACE_IS_SUBSPACE; CFUN_SUBSPACE_SMUL];
|miz});;

let INNER_SPACE_ADD = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:430:4:INNER_SPACE_ADD:0" {miz|!(s:(?1830000->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s ==> x + y IN s) by MESON_TAC [INNER_SPACE_IS_SUBSPACE; CFUN_SUBSPACE_ADD];
|miz});;

let INNER_SPACE_NEG = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:434:4:INNER_SPACE_NEG:0" {miz|!(s:(?1830033->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s ==> --x IN s) by MESON_TAC [INNER_SPACE_IS_SUBSPACE; CFUN_SUBSPACE_NEG];
|miz});;

let INNER_SPACE_SUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:438:4:INNER_SPACE_SUB:0" {miz|!(s:(?1830076->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s ==> x - y IN s) by MESON_TAC [INNER_SPACE_IS_SUBSPACE; CFUN_SUBSPACE_SUB];
|miz});;

let INPROD_CNJ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:442:4:INPROD_CNJ:0" {miz|!(s:(?1830090->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> cnj (inprod y x) = inprod x y) by SIMP_TAC [is_inner_space];
|miz});;

let INPROD_SELF_REAL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:446:4:INPROD_SELF_REAL:0" {miz|!(s:(?1830133->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s ==> real (inprod x x)) by SIMP_TAC [is_inner_space];
|miz});;

let INPROD_SELF_POS = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:450:4:INPROD_SELF_POS:0" {miz|!(s:(?1830162->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s
==> &0 <= real_of_complex (inprod x x)) by SIMP_TAC [is_inner_space];
|miz});;

let INPROD_RSMUL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:454:4:INPROD_RSMUL:0" {miz|!(s:(?1830230->real^2)->bool) inprod x y a. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> inprod x (a % y) = a * inprod x y) by SIMP_TAC [is_inner_space];
|miz});;

let INPROD_ADD_RDIST = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:458:4:INPROD_ADD_RDIST:0" {miz|!(s:(?1830297->real^2)->bool) inprod x y z. (is_inner_space (s,inprod) /\ x IN s /\ y IN s /\ z IN s
==> inprod (x + y) z = inprod x z + inprod y z) by SIMP_TAC [is_inner_space];
|miz});;

let INPROD_ZERO_EQ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:463:4:INPROD_ZERO_EQ:0" {miz|!(s:(?1830313->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ (x IN s /\ y IN s) /\ inprod x x = Cx (&0)
==> inprod y x = Cx (&0)) by SIMP_TAC [is_inner_space];
|miz});;

let INPROD_LZERO_EQ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:467:4:INPROD_LZERO_EQ:0" {miz|!(s:(?1830366->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ (x IN s /\ y IN s) /\ inprod x x = Cx (&0)
==> inprod x y = Cx (&0)) by MESON_TAC [INPROD_ZERO_EQ; INPROD_CNJ];
|miz});;

let INPROD_NORM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:471:4:INPROD_NORM:0" {miz|!(s:(?1830419->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s
==> real (inprod x x) /\ &0 <= real_of_complex (inprod x x)) by SIMP_TAC [is_inner_space];
|miz});;

add_real_thm (MESON[INPROD_SELF_REAL]
  `!s inprod x. is_inner_space (s,inprod) /\ x IN s ==> real(inprod x x)`);;

(* More involved properties *)

let INPROD_LSMUL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:480:4:INPROD_LSMUL:0" {miz|!(s:(?1830521->real^2)->bool) inprod x y a. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> inprod (a % x) y = cnj a * inprod x y) by MESON_TAC [is_inner_space; is_cfun_subspace; CNJ_MUL];
|miz});;

let INPROD_LNEG = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:484:4:INPROD_LNEG:0" {miz|!(s:(?1830576->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> inprod (--x) y = --inprod x y) by MESON_TAC
  [GSYM CFUN_SMUL_LID_NEG; INPROD_LSMUL; CNJ_NEG; CNJ_CX; COMPLEX_NEG_MINUS1];
|miz});;

let INPROD_SUB_RDIST = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:489:4:INPROD_SUB_RDIST:0" {miz|!(s:(?1830639->real^2)->bool) inprod x y z. (is_inner_space (s,inprod) /\ x IN s /\ y IN s /\ z IN s
==> inprod (x - y) z = inprod x z - inprod y z) by IMP_REWRITE_TAC
  [CFUN_SUB_NEG;
  complex_sub;
  INPROD_ADD_RDIST;
  INPROD_LNEG;
  CFUN_SUBSPACE_NEG;
  INNER_SPACE_IS_SUBSPACE];
|miz});;

let INPROD_RNEG = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:495:4:INPROD_RNEG:0" {miz|!(s:(?1830689->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> inprod x (--y) = --inprod x y) by MESON_TAC [GSYM CFUN_SMUL_LID_NEG; INPROD_RSMUL; COMPLEX_NEG_MINUS1];
|miz});;

let INPROD_ADD_LDIST = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:499:4:INPROD_ADD_LDIST:0" {miz|!(s:(?1830752->real^2)->bool) inprod x y z. (is_inner_space (s,inprod) /\ x IN s /\ y IN s /\ z IN s
==> inprod z (x + y) = inprod z x + inprod z y) by MESON_TAC
  [INPROD_CNJ;
  INNER_SPACE_IS_SUBSPACE;
  CFUN_SUBSPACE_ADD;
  INPROD_ADD_RDIST;
  CNJ_ADD];
|miz});;

let INPROD_SUB_LDIST = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:505:4:INPROD_SUB_LDIST:0" {miz|!(s:(?1830815->real^2)->bool) inprod x y z. (is_inner_space (s,inprod) /\ x IN s /\ y IN s /\ z IN s
==> inprod z (x - y) = inprod z x - inprod z y) by IMP_REWRITE_TAC
  [CFUN_SUB_NEG;
  complex_sub;
  INPROD_ADD_LDIST;
  INPROD_RNEG;
  CFUN_SUBSPACE_NEG;
  INNER_SPACE_IS_SUBSPACE];
|miz});;

let INPROD_RZERO = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:511:4:INPROD_RZERO:0" {miz|!(s:(?1830850->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s ==> inprod x cfun_zero = Cx (&0)) by IMP_REWRITE_TAC [GSYM CFUN_SMUL_LZERO; INPROD_RSMUL; COMPLEX_MUL_LZERO];
|miz});;

let INPROD_LZERO = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:515:4:INPROD_LZERO:0" {miz|!(s:(?1830885->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s ==> inprod cfun_zero x = Cx (&0)) by IMP_REWRITE_TAC
  [GSYM CFUN_SMUL_LZERO; INPROD_LSMUL; CNJ_CX; COMPLEX_MUL_LZERO];
|miz});;

let INPROD_ZERO = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:519:4:INPROD_ZERO:0" {miz|!(s:(?1830912->real^2)->bool) inprod. (is_inner_space (s,inprod) ==> inprod cfun_zero cfun_zero = Cx (&0)) by MESON_TAC [INPROD_LZERO; INNER_SPACE_ZERO];
|miz});;

let INPROD_SELF_CNJ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:523:4:INPROD_SELF_CNJ:0" {miz|!(s:(?1830928->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s ==> cnj (inprod x x) = inprod x x) by SIMP_TAC [GSYM REAL_CNJ; is_inner_space];
|miz});;

let INPROD_ADD_CNJ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:527:4:INPROD_ADD_CNJ:0" {miz|!(s:(?1830962->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> inprod x y + inprod y x = Cx (&2 * Re (inprod x y))) by IMP_REWRITE_TAC [GSYM COMPLEX_ADD_CNJ; INPROD_CNJ];
|miz});;

let INPROD_SELF_NORM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:532:4:INPROD_SELF_NORM:0" {miz|!(s:(?1831018->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s
==> norm (inprod x x) = real_of_complex (inprod x x)) by MESON_TAC [is_inner_space; REAL_OF_COMPLEX; COMPLEX_NORM_CX; REAL_ABS_REFL];
|miz});;

let INPROD_SELF_RE = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:536:4:INPROD_SELF_RE:0" {miz|!(s:(?1831056->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s
==> real_of_complex (inprod x x) = Re (inprod x x)) by MESON_TAC [is_inner_space; REAL_OF_COMPLEX_RE];
|miz});;



let INPROD_NEG = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:542:4:INPROD_NEG:0" {miz|!(s:(?1831126->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> inprod (--x) (--y) = inprod x y) by IMP_REWRITE_TAC
  [CFUN_SUBSPACE_NEG;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_RNEG;
  INPROD_LNEG;
  COMPLEX_NEG_NEG];
|miz});;
(* TODO RIESZ *)


let EQUV_ZERO = Miz3_inline.prove
        (`!x inprod. inprod x x = Cx(&0) <=> (x equv cfun_zero) inprod`,
        ("@binding:Functionspaces/cfunspace.ml:549:4:EQUV_ZERO:0", {miz|!(x:?1831152->real^2) inprod. (inprod x x = Cx (&0) <=> (x equv cfun_zero) inprod) by REWRITE_TAC [are_equv; CFUN_SUB_RID];
|miz}));;

let INPROD_NOT_ZERO = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:553:4:INPROD_NOT_ZERO:0" {miz|!(s:(?1831191->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s /\ ~(x equv cfun_zero) inprod
==> ~(x = cfun_zero)) by MESON_TAC [are_equv; INPROD_ZERO; CFUN_SUB_RID];
|miz});;

let EQUV_SUB_ZERO = Miz3_inline.prove
   (`!x inprod.   (x equv y) inprod  <=> ((x - y) equv cfun_zero) inprod`,
        ("@binding:Functionspaces/cfunspace.ml:557:4:EQUV_SUB_ZERO:0", {miz|parameter y be ?1831215->real^2;
forall x inprod. (x equv y) inprod <=> ((x - y) equv cfun_zero) inprod by REWRITE_TAC [are_equv; CFUN_SUB_RID];
|miz}));;

let INPROD_ZERO_EQUV = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:561:4:INPROD_ZERO_EQUV:0" {miz|!(s:(?1831258->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\
(x IN s /\ y IN s) /\
(x equv cfun_zero) inprod
==> inprod y x = Cx (&0)) by MESON_TAC [EQUV_ZERO; INPROD_ZERO_EQ];
|miz});;

let INPROD_EQUV_SYM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:565:4:INPROD_EQUV_SYM:0" {miz|!(s:(?1831305->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> ((x equv y) inprod <=> (y equv x) inprod)) by exec_tactic "REPEAT STRIP_TAC THEN EQ_TAC THEN REWRITE_TAC[are_equv] THEN DISCH_TAC\n        THEN TARGET_REWRITE_TAC[CFUN_ARITH `! x y. x-y = --(y-x)`]INPROD_NEG\n        THEN ASM_MESON_TAC[INNER_SPACE_SUB]";
|miz});;


let INPROD_EQUV_RREPLACE =      Miz3_inline.prove
        (`!s inprod x y z.
         (x equv y) inprod ==>
                 is_inner_space (s,inprod) /\
         x IN s /\
         y IN s /\
         z IN s
         ==> inprod z x = inprod z y`,
       ("@binding:Functionspaces/cfunspace.ml:572:4:INPROD_EQUV_RREPLACE:0", {miz|!(s:(?1831373->real^2)->bool) inprod x y z. ((x equv y) inprod
==> is_inner_space (s,inprod) /\ x IN s /\ y IN s /\ z IN s
==> inprod z x = inprod z y)
proof
  forall s inprod (x :?1831373->real^2) y z.
      (((x :?1831373->real^2) - y) equv cfun_zero) inprod
      ==> is_inner_space (s,inprod) /\
          (x :?1831373->real^2) IN s /\
          y IN s /\
          z IN s
      ==> inprod z (x :?1831373->real^2) - inprod z y = Cx (&0) [sufficient]
  proof
    let s be (?1831373->real^2)->bool;
    let inprod be (?1831373->real^2)->(?1831373->real^2)->real^2;
    let x y z be ?1831373->real^2;
  qed by MESON_TAC
    [INNER_SPACE_SUB;
    Pa.SPECL ["s"; "inprod"; "x-y"; "z"] (GSYM INPROD_ZERO_EQUV);
    INPROD_SUB_LDIST];
qed by ONCE_REWRITE_TAC [GSYM COMPLEX_SUB_0; EQUV_SUB_ZERO], sufficient;
|miz}));;

let INPROD_EQUV_LREPLACE =      Miz3_inline.prove
        (`!s inprod x y z.
         (x equv y) inprod ==>
                 is_inner_space (s,inprod) /\
         x IN s /\
         y IN s /\
         z IN s
         ==> inprod x z = inprod y z`,
       ("@binding:Functionspaces/cfunspace.ml:585:4:INPROD_EQUV_LREPLACE:0", {miz|!(s:(?1831430->real^2)->bool) inprod x y z. ((x equv y) inprod
==> is_inner_space (s,inprod) /\ x IN s /\ y IN s /\ z IN s
==> inprod x z = inprod y z) by MESON_TAC [GSYM INPROD_CNJ; INPROD_EQUV_RREPLACE];
|miz}));;

let INPROD_INJ_ALT = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:595:4:INPROD_INJ_ALT:0" {miz|!(s:(?1831473->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> ((x equv y) inprod <=>
     (forall z. z IN s ==> inprod x z = inprod y z)))
proof
  let s be (?1831473->real^2)->bool;
  let inprod be (?1831473->real^2)->(?1831473->real^2)->real^2;
  let x y be ?1831473->real^2;
  assume is_inner_space (s,inprod) /\ x IN s /\ y IN s [hyp];
  (x equv y) inprod ==> (forall z. z IN s ==> inprod x z = inprod y z) [forward] by ASM_MESON_TAC [INPROD_EQUV_LREPLACE], hyp;
  (forall z. z IN s ==> inprod x z = inprod y z) ==> (x equv y) inprod [backward]
  proof
    (forall z.
         z IN s
         ==> y IN s /\ x IN s /\ is_inner_space (s,inprod)
         ==> inprod (x - y) z = Cx (&0))
    ==> (x equv y) inprod [sufficient] by ASM_MESON_TAC
      [are_equv; COMPLEX_SUB_0; CFUN_SUBSPACE_SUB; INNER_SPACE_IS_SUBSPACE], hyp;
  qed by TARGET_REWRITE_TAC [GSYM COMPLEX_SUB_0] (GSYM INPROD_SUB_RDIST), hyp, sufficient;
qed by EQ_TAC, forward, backward;
|miz});;

let INPROD_EQUV_TAC ths = ASSUM_LIST(fun thl-> let mthl =  map  (fun th->
        try CONJ (MATCH_MP INPROD_EQUV_RREPLACE th)  (MATCH_MP INPROD_EQUV_LREPLACE th) with
                                |Failure explanation -> th
                                ) thl in  IMP_REWRITE_TAC (mthl@ths));;

let INPROD_EQUV_TRANSTIVE = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:608:4:INPROD_EQUV_TRANSTIVE:0" {miz|!(s:(?1831530->real^2)->bool) inprod x y z. (is_inner_space (s,inprod) /\
(x IN s /\ y IN s /\ z IN s) /\
(x equv y) inprod /\
(y equv z) inprod
==> (x equv z) inprod)
proof
  let s be (?1831530->real^2)->bool;
  let inprod be (?1831530->real^2)->(?1831530->real^2)->real^2;
  let x y z be ?1831530->real^2;
  assume is_inner_space (s,inprod) /\
  (x IN s /\ y IN s /\ z IN s) /\
  (x equv y) inprod /\
  (y equv z) inprod [hyp];
  is_inner_space (s,inprod) [part] by MESON_TAC, hyp;
  x IN s [part2] by MESON_TAC, hyp;
  y IN s [part3] by MESON_TAC, hyp;
  z IN s [part4] by MESON_TAC, hyp;
  (x equv y) inprod [part5] by MESON_TAC, hyp;
  (y equv z) inprod [part6] by MESON_TAC, hyp;
qed by INPROD_EQUV_TAC
  [are_equv;
  INPROD_SUB_RDIST;
  INPROD_SUB_LDIST;
  INNER_SPACE_SUB;
  COMPLEX_SUB_REFL], part, part2, part3, part4, part5, part6;
|miz});;

(* ------------------------------------------------------------------------- *)
(* ORTHOGONALITY                                                             *)
(* ------------------------------------------------------------------------- *)

let are_orthogonal = new_definition
  `are_orthogonal1 ((s,inprod):inner_space) u v <=>
    is_inner_space (s,inprod) /\ u IN s /\ v IN s ==> inprod u v = Cx(&0)`;;

let ARE_ORTHOGONAL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:623:4:ARE_ORTHOGONAL:0" {miz|!(s:(?1831626->real^2)->bool) inprod u v. (is_inner_space (s,inprod) /\ u IN s /\ v IN s
==> (are_orthogonal1 (s,inprod) u v <=> inprod u v = Cx (&0))) by MESON_TAC [are_orthogonal];
|miz});;

let ARE_ORTHOGONAL_SYM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:628:4:ARE_ORTHOGONAL_SYM:0" {miz|!(s:(?1831679->real^2)->bool) inprod u v. (is_inner_space (s,inprod) /\ u IN s /\ v IN s
==> (are_orthogonal1 (s,inprod) u v <=> are_orthogonal1 (s,inprod) v u))
proof
  now [first]
    let s be (?1831679->real^2)->bool;
    let inprod be (?1831679->real^2)->(?1831679->real^2)->real^2;
    let v u be ?1831679->real^2;
    assume is_inner_space (s,inprod) [hyp];
    assume u IN s [hyp2];
    assume v IN s [hyp3];
    assume inprod u v = Cx (&0) [hyp4];
    thus inprod v u = Cx (&0) by (ONCE_REWRITE_TAC [GSYM CNJ_INJ] THEN ASM_MESON_TAC [CNJ_CX; INPROD_CNJ]), hyp, hyp2, hyp3, hyp4;
  end;
  now [second]
    let s be (?1831679->real^2)->bool;
    let inprod be (?1831679->real^2)->(?1831679->real^2)->real^2;
    let u v be ?1831679->real^2;
    assume is_inner_space (s,inprod) [hyp5];
    assume u IN s [hyp6];
    assume v IN s [hyp7];
    assume inprod v u = Cx (&0) [hyp8];
    thus inprod u v = Cx (&0) by (ONCE_REWRITE_TAC [GSYM CNJ_INJ] THEN ASM_MESON_TAC [CNJ_CX; INPROD_CNJ]), hyp5, hyp6, hyp7, hyp8;
  end;
  (!(s :(?1831679->real^2)->bool).
   forall inprod u v.
       is_inner_space (s,inprod) /\ u IN s /\ v IN s
       ==> (inprod u v = Cx (&0) <=> inprod v u = Cx (&0))) [sufficient] by REPEAT (orelse_ STRIP_TAC EQ_TAC), first, second;
qed by SIMP_TAC [ARE_ORTHOGONAL], sufficient;
|miz});;

let ARE_ORTHOGONAL_LSCALAR = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:634:4:ARE_ORTHOGONAL_LSCALAR:0" {miz|!(s:(?1831779->real^2)->bool) inprod u v a. (is_inner_space (s,inprod) /\
u IN s /\
v IN s /\
are_orthogonal1 (s,inprod) u v
==> are_orthogonal1 (s,inprod) (a % u) v) by IMP_REWRITE_TAC [are_orthogonal; INPROD_LSMUL; COMPLEX_MUL_RZERO];
|miz});;

let ORTHOGONAL_SUM_NORM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:639:4:ORTHOGONAL_SUM_NORM:0" {miz|!(s:(?1831846->real^2)->bool) inprod u v. (is_inner_space (s,inprod) /\
u IN s /\
v IN s /\
are_orthogonal1 (s,inprod) u v
==> inprod (u + v) (u + v) = inprod u u + inprod v v)
proof
  (!(s :(?1831846->real^2)->bool).
   forall inprod u v.
       is_inner_space (s,inprod) /\
       u IN s /\
       v IN s /\
       inprod u v - Cx (&0) = Cx (&0)
       ==> ((inprod u u + Cx (&0)) + inprod v u + inprod v v) -
           (inprod u u + inprod v v) =
           Cx (&0)) [sufficient2] by ((o) ((o) CONV_TAC DEPTH_CONV) CHANGED_CONV COMPLEX_POLY_CONV THEN MESON_TAC [INPROD_CNJ; CNJ_CX]);
  (!(s :(?1831846->real^2)->bool).
   forall inprod u v.
       is_inner_space (s,inprod) /\
       u IN s /\
       v IN s /\
       inprod u v = Cx (&0)
       ==> (inprod u u + Cx (&0)) + inprod v u + inprod v v =
           inprod u u + inprod v v) [sufficient] by ONCE_REWRITE_TAC [GSYM COMPLEX_SUB_0], sufficient2;
qed by IMP_REWRITE_TAC
  [are_orthogonal;
  INPROD_ADD_LDIST;
  INPROD_ADD_RDIST;
  CFUN_SUBSPACE_ADD;
  INNER_SPACE_IS_SUBSPACE], sufficient;
|miz});;

let ORTHOGONAL_DECOMPOS_WRT_CFUN = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:648:4:ORTHOGONAL_DECOMPOS_WRT_CFUN:0" {miz|(!(s :(?1831936->real^2)->bool).
 !inprod u v.
     is_inner_space (s,inprod) /\ u IN s /\ v IN s
     ==> (let proj_v = complex_div (inprod v u) (inprod v v) in
          let orthogonal_component = cfun_sub u (cfun_smul proj_v v) in
          u = cfun_add (cfun_smul proj_v v) orthogonal_component /\
          are_orthogonal1 (s,inprod) v orthogonal_component)) [1]
proof
  !s (u :?1831936->real^2) v inprod.
      cfun_sub (u :?1831936->real^2)
      (cfun_smul
       (complex_div (inprod v (u :?1831936->real^2)) (inprod v v))
      v) IN
      s
      ==> v IN s
      ==> (u :?1831936->real^2) IN s
      ==> is_inner_space (s,inprod)
      ==> vector_sub (inprod v (u :?1831936->real^2))
          (complex_mul
           (complex_div (inprod v (u :?1831936->real^2)) (inprod v v))
          (inprod v v)) =
          Cx (real_of_num 0) [2]
  proof
    let s be (?1831936->real^2)->bool;
    let u v be ?1831936->real^2;
    let inprod be (?1831936->real^2)->(?1831936->real^2)->real^2;
    assume cfun_sub u
           (cfun_smul (complex_div (inprod v u) (inprod v v)) v) IN
           s [3];
    assume v IN s [4];
    assume u IN s [5];
    assume is_inner_space (s,inprod) [6];
    (v equv cfun_zero) inprod
    ==> vector_sub (inprod v u)
    (complex_mul (complex_div (inprod v u) (inprod v v)) (inprod v v)) =
    Cx (real_of_num 0) [7]
    proof
      assume (v equv cfun_zero) inprod [8];
      vector_sub (Cx (real_of_num 0))
      (complex_mul
       (complex_div (Cx (real_of_num 0)) (Cx (real_of_num 0)))
      (Cx (real_of_num 0))) =
      Cx (real_of_num 0) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),6,5,4,3,8;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (INPROD_EQUV_TAC
  [CFUN_SMUL_RZERO;
  INPROD_LZERO;
  CFUN_SUBSPACE_ZERO;
  INNER_SPACE_IS_SUBSPACE]),6,5,4,3,8,9;
    ~(v equv cfun_zero) inprod
    ==> vector_sub (inprod v u)
    (complex_mul (complex_div (inprod v u) (inprod v v)) (inprod v v)) =
    Cx (real_of_num 0) [10]
    proof
      assume ~(v equv cfun_zero) inprod [11];
      vector_sub (inprod v u) (inprod v u) = Cx (real_of_num 0) [12]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),6,5,4,3,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (IMP_REWRITE_TAC [COMPLEX_DIV_RMUL; INPROD_NOT_ZERO; EQUV_ZERO]),6,5,4,3,11,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (Pa.ASM_CASES_TAC "(v equv cfun_zero) inprod"),6,5,4,3,7,10;
  (!(s :(?1831936->real^2)->bool).
   !inprod u v.
       is_inner_space (s,inprod) /\ u IN s /\ v IN s
       ==> cfun_sub u
           (cfun_smul (complex_div (inprod v u) (inprod v v)) v) IN
           s
       ==> vector_sub (inprod v u)
           (complex_mul (complex_div (inprod v u) (inprod v v))
           (inprod v v)) =
           Cx (real_of_num 0)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (!(s :(?1831936->real^2)->bool).
   !inprod u v.
       is_inner_space (s,inprod) /\ u IN s /\ v IN s
       ==> is_inner_space (s,inprod) /\
           v IN s /\
           cfun_sub u
           (cfun_smul (complex_div (inprod v u) (inprod v v)) v) IN
           s
       ==> inprod v
           (cfun_sub u
           (cfun_smul (complex_div (inprod v u) (inprod v v)) v)) =
           Cx (real_of_num 0)) [14] by MIZ3_HOL_BRANCHES [] 1 (IMP_REWRITE_TAC
  [INPROD_SUB_LDIST;
  INPROD_RSMUL;
  CFUN_SUBSPACE_SMUL;
  INNER_SPACE_IS_SUBSPACE]),13;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LET_DEFS; CFUN_SUB_ADD2; are_orthogonal]),14;
|miz});;

let ORTHOGONAL_DECOMPOS_WRT_CFUN_DECOMPOSITION = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:663:4:ORTHOGONAL_DECOMPOS_WRT_CFUN_DECOMPOSITION:0" {miz|!(s:(?1832023->real^2)->bool) inprod u v. (is_inner_space (s,inprod) /\ u IN s /\ v IN s
==> (let proj_v = inprod v u / inprod v v in
     let orthogonal_component = u - proj_v % v in
     u = proj_v % v + orthogonal_component)) by (REWRITE_TAC [LET_DEFS] THEN MESON_TAC [REWRITE_RULE [LET_DEFS] ORTHOGONAL_DECOMPOS_WRT_CFUN]);
|miz});;

let ORTHOGONAL_DECOMPOS_WRT_CFUN_ORTHOGONAL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:671:4:ORTHOGONAL_DECOMPOS_WRT_CFUN_ORTHOGONAL:0" {miz|!(s:(?1832085->real^2)->bool) inprod u v. (is_inner_space (s,inprod) /\ u IN s /\ v IN s
==> are_orthogonal1 (s,inprod) v (u - (inprod v u / inprod v v) % v)) by MESON_TAC [REWRITE_RULE [LET_DEFS] ORTHOGONAL_DECOMPOS_WRT_CFUN];
|miz});;

let SCHWARZ_INEQUALITY = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:677:4:SCHWARZ_INEQUALITY:0" {miz|(!(s :(?1832158->real^2)->bool).
 !inprod x y.
     is_inner_space (s,inprod) /\ x IN s /\ y IN s
     ==> real_le (real_pow (vector_norm (inprod x y)) 2)
         (real_mul (real_of_complex (inprod x x))
         (real_of_complex (inprod y y)))) [1]
proof
  (!(s :(?1832158->real^2)->bool).
   !x y inprod.
       are_orthogonal1 (s,inprod) y
       (cfun_sub x
       (cfun_smul (complex_div (inprod y x) (inprod y y)) y))
       ==> x =
           cfun_add
           (cfun_smul (complex_div (inprod y x) (inprod y y)) y)
           (cfun_sub x
           (cfun_smul (complex_div (inprod y x) (inprod y y)) y))
       ==> y IN s
       ==> x IN s
       ==> is_inner_space (s,inprod)
       ==> real_le (real_pow (vector_norm (inprod x y)) 2)
           (real_mul (Re (inprod x x)) (vector_norm (inprod y y)))) [2]
  proof
    let s be (?1832158->real^2)->bool;
    let x y be ?1832158->real^2;
    let inprod be (?1832158->real^2)->(?1832158->real^2)->real^2;
    assume are_orthogonal1 (s,inprod) y
           (cfun_sub x
           (cfun_smul (complex_div (inprod y x) (inprod y y)) y)) [3];
    assume x =
           cfun_add
           (cfun_smul (complex_div (inprod y x) (inprod y y)) y)
           (cfun_sub x
           (cfun_smul (complex_div (inprod y x) (inprod y y)) y)) [4];
    assume y IN s [5];
    assume x IN s [6];
    assume is_inner_space (s,inprod) [7];
    ~(inprod y y = Cx (real_of_num 0))
    ==> real_le (real_pow (vector_norm (inprod x y)) 2)
    (Re
    (vector_add
    (complex_mul (complex_pow (Cx (vector_norm (cnj (inprod y x)))) 2)
    (complex_mul (Cx (real_of_num 1)) (Cx (real_of_num 1))))
    (complex_mul
    (inprod
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y))
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y)))
    (inprod y y)))) [8]
    proof
      assume ~(inprod y y = Cx (real_of_num 0)) [9];
      cfun_sub x
      (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y)))
      y) IN
      s [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (IMP_REWRITE_TAC
  [CFUN_SUBSPACE_SUB; CFUN_SUBSPACE_SMUL; INNER_SPACE_IS_SUBSPACE]),7,6,5,3,9;
      ?s.
          is_inner_space (s,inprod) /\
          cfun_sub x
          (cfun_smul
           (complex_mul (inprod y x) (complex_inv (inprod y y)))
          y) IN
          s [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (HINT_EXISTS_TAC),7,6,5,3,9,10;
      ?s. is_inner_space (s,inprod) /\ y IN s [12]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (HINT_EXISTS_TAC),7,6,5,3,9;
      (real
       (inprod
        (cfun_sub x
        (cfun_smul
         (complex_mul (inprod y x) (complex_inv (inprod y y)))
        y))
       (cfun_sub x
       (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y)))
       y))) /\
       real (inprod y y)) /\
      real
      (complex_mul
       (inprod
        (cfun_sub x
        (cfun_smul
         (complex_mul (inprod y x) (complex_inv (inprod y y)))
        y))
       (cfun_sub x
       (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y)))
       y)))
      (inprod y y)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 4 (REAL_TAC),7,6,5,3,9,11,12,11,12;
      real_le (real_of_num 0)
      (Re
      (complex_mul
       (inprod
        (cfun_sub x
        (cfun_smul
         (complex_mul (inprod y x) (complex_inv (inprod y y)))
        y))
       (cfun_sub x
       (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y)))
       y)))
      (inprod y y))) [14] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (IMP_REWRITE_TAC
  [GSYM REAL_OF_COMPLEX_RE;
  REAL_OF_COMPLEX_MUL;
  REAL_LE_MUL;
  INPROD_SELF_POS;
  INPROD_SELF_POS;
  CFUN_SUBSPACE_SUB;
  CFUN_SUBSPACE_SMUL;
  INNER_SPACE_IS_SUBSPACE]),7,6,5,3,9,13;
      real_le (real_pow (vector_norm (inprod x y)) 2)
      (Re
      (vector_add
       (complex_mul (complex_pow (Cx (vector_norm (inprod x y))) 2)
       (complex_mul (Cx (real_of_num 1)) (Cx (real_of_num 1))))
      (complex_mul
       (inprod
        (cfun_sub x
        (cfun_smul
         (complex_mul (inprod y x) (complex_inv (inprod y y)))
        y))
       (cfun_sub x
       (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y)))
       y)))
      (inprod y y)))) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RE_ADD; RE_CX; COMPLEX_MUL_RID; GSYM CX_POW; REAL_LE_ADDR]),7,6,5,3,9,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (IMP_REWRITE_TAC [INPROD_CNJ]),7,6,5,3,9,15;
    inprod y y = Cx (real_of_num 0)
    ==> real_le (real_pow (vector_norm (inprod x y)) 2)
    (Re
    (vector_add
    (complex_mul (complex_pow (Cx (vector_norm (cnj (inprod y x)))) 2)
    (complex_mul (complex_mul (inprod y y) (complex_inv (inprod y y)))
    (complex_mul (inprod y y) (complex_inv (inprod y y)))))
    (complex_mul
    (inprod
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y))
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y)))
    (inprod y y)))) [16]
    proof
      assume inprod y y = Cx (real_of_num 0) [17];
      real_le (real_pow (real_of_num 0) 2) (real_of_num 0) [18]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),7,6,5,3,17;
      real_le (real_pow (vector_norm (Cx (real_of_num 0))) 2)
      (Re (Cx (real_of_num 0))) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_0; RE_CX]),7,6,5,3,17,18;
      real_le (real_pow (vector_norm (inprod x y)) 2)
      (Re (Cx (real_of_num 0))) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (IMP_REWRITE_TAC [INPROD_ZERO_EQ]),7,6,5,3,17,19;
      real_le (real_pow (vector_norm (inprod x y)) 2)
      (Re
      (vector_add
       (complex_mul
        (complex_pow (Cx (vector_norm (cnj (inprod y x)))) 2)
       (complex_mul
        (complex_mul (Cx (real_of_num 0))
        (complex_inv (Cx (real_of_num 0))))
       (complex_mul (Cx (real_of_num 0))
       (complex_inv (Cx (real_of_num 0))))))
      (complex_mul
       (inprod
        (cfun_sub x
        (cfun_smul
         (complex_mul (inprod y x) (complex_inv (Cx (real_of_num 0))))
        y))
       (cfun_sub x
       (cfun_smul
        (complex_mul (inprod y x) (complex_inv (Cx (real_of_num 0))))
       y)))
      (Cx (real_of_num 0))))) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GCONV_TAC COMPLEX_POLY_CONV),7,6,5,3,17,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,3,17,21;
    real_le (real_pow (vector_norm (inprod x y)) 2)
    (Re
    (vector_add
    (complex_mul (complex_pow (Cx (vector_norm (cnj (inprod y x)))) 2)
    (complex_mul (complex_mul (inprod y y) (complex_inv (inprod y y)))
    (complex_mul (inprod y y) (complex_inv (inprod y y)))))
    (complex_mul
    (inprod
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y))
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y)))
    (inprod y y)))) [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CASES_REWRITE_TAC COMPLEX_MUL_RINV),7,6,5,3,8,16;
    real_le (real_pow (vector_norm (inprod x y)) 2)
    (Re
    (complex_mul
    (vector_add
    (complex_mul (complex_mul (cnj (inprod y x)) (complex_inv (inprod y y)))
    (complex_mul (complex_mul (inprod y x) (complex_inv (inprod y y)))
    (inprod y y)))
    (inprod
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y))
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y))))
    (inprod y y))) [23] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [COMPLEX_ADD_RDISTRIB;
  Pa.COMPLEX_FIELD "((x*y)*(z*t)*u)*v = (x*z)*(u*t)*(v*y)";
  ONCE_REWRITE_RULE [GSYM COMPLEX_NORM_CNJ] COMPLEX_MUL_CNJ]),7,6,5,3,22;
    real_le (real_pow (vector_norm (inprod x y)) 2)
    (Re
    (complex_mul
    (vector_add
    (complex_mul
    (complex_mul (cnj (inprod y x)) (complex_inv (cnj (inprod y y))))
    (complex_mul (complex_mul (inprod y x) (complex_inv (inprod y y)))
    (inprod y y)))
    (inprod
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y))
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y))))
    (inprod y y))) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (IMP_REWRITE_TAC [INPROD_SELF_CNJ]),7,6,5,3,23;
    real_le (real_pow (vector_norm (inprod x y)) 2)
    (Re
    (complex_mul
    (vector_add
    (complex_mul
    (complex_mul (cnj (inprod y x)) (complex_inv (cnj (inprod y y))))
    (complex_mul (complex_mul (inprod y x) (complex_inv (inprod y y)))
    (inprod y y)))
    (inprod
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y))
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y))))
    (Cx (real_of_complex (inprod y y))))) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (IMP_REWRITE_TAC [REAL_OF_COMPLEX; INPROD_SELF_REAL]),7,6,5,3,24;
    real_le (real_pow (vector_norm (inprod x y)) 2)
    (real_mul
    (Re
    (vector_add
    (complex_mul
    (complex_mul (cnj (inprod y x)) (complex_inv (cnj (inprod y y))))
    (complex_mul (complex_mul (inprod y x) (complex_inv (inprod y y)))
    (inprod y y)))
    (inprod
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y))
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y)))))
    (real_of_complex (inprod y y))) [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM RE_MUL_CX]),7,6,5,3,25;
    real_le (real_pow (vector_norm (inprod x y)) 2)
    (real_mul
    (Re
    (vector_add
    (complex_mul
    (complex_mul (cnj (inprod y x)) (complex_inv (cnj (inprod y y))))
    (complex_mul (complex_mul (inprod y x) (complex_inv (inprod y y)))
    (inprod y y)))
    (inprod
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y))
    (cfun_sub x
    (cfun_smul (complex_mul (inprod y x) (complex_inv (inprod y y))) y)))))
    (vector_norm (inprod y y))) [27]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (IMP_REWRITE_TAC [INPROD_SELF_NORM]),7,6,5,3,26;
    real_le (real_pow (vector_norm (inprod x y)) 2)
    (real_mul
    (Re
    (vector_add
    (complex_mul (cnj (complex_div (inprod y x) (inprod y y)))
    (complex_mul (complex_div (inprod y x) (inprod y y)) (inprod y y)))
    (inprod (cfun_sub x (cfun_smul (complex_div (inprod y x) (inprod y y)) y))
    (cfun_sub x (cfun_smul (complex_div (inprod y x) (inprod y y)) y)))))
    (vector_norm (inprod y y))) [28]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [complex_div; CNJ_MUL; CNJ_INV]),7,6,5,3,27;
    real_le (real_pow (vector_norm (inprod x y)) 2)
    (real_mul
    (Re
    (inprod
    (cfun_add (cfun_smul (complex_div (inprod y x) (inprod y y)) y)
    (cfun_sub x (cfun_smul (complex_div (inprod y x) (inprod y y)) y)))
    (cfun_add (cfun_smul (complex_div (inprod y x) (inprod y y)) y)
    (cfun_sub x (cfun_smul (complex_div (inprod y x) (inprod y y)) y)))))
    (vector_norm (inprod y y))) [29] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (IMP_REWRITE_TAC
  [ORTHOGONAL_SUM_NORM;
  ARE_ORTHOGONAL_LSCALAR;
  CFUN_SUBSPACE_SUB;
  INPROD_RSMUL;
  CFUN_SUBSPACE_SMUL;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_LSMUL]),7,6,5,3,28;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (wrap
     ((o) CHANGED_TAC
        (GEN_REWRITE_TAC ((o) (PATH_CONV "rl") ONCE_DEPTH_CONV))))),7,6,5,4,3,29;
  (!(s :(?1832158->real^2)->bool).
   !inprod x y.
       (is_inner_space (s,inprod) /\ x IN s /\ y IN s) /\
       x =
       cfun_add (cfun_smul (complex_div (inprod y x) (inprod y y)) y)
       (cfun_sub x
       (cfun_smul (complex_div (inprod y x) (inprod y y)) y)) /\
       are_orthogonal1 (s,inprod) y
       (cfun_sub x
       (cfun_smul (complex_div (inprod y x) (inprod y y)) y))
       ==> real_le (real_pow (vector_norm (inprod x y)) 2)
           (real_mul (Re (inprod x x)) (vector_norm (inprod y y)))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (!(s :(?1832158->real^2)->bool).
   !inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> real_le (real_pow (vector_norm (inprod x y)) 2)
           (real_mul (Re (inprod x x)) (vector_norm (inprod y y)))) [31]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [MATCH_MP
     (TAUT (parse_term "(A ==> B) ==> ((A ==> C) <=> (A /\\ B ==>\n    C))"))
     (SPEC_ALL (REWRITE_RULE [LET_DEFS] ORTHOGONAL_DECOMPOS_WRT_CFUN))]),30;
qed
  by MIZ3_HOL_BRANCHES [] 1 (IMP_REWRITE_TAC [GSYM INPROD_SELF_NORM; INPROD_SELF_RE]),31;
|miz});;

let SCHWARZ_INEQUALITY2 = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:714:4:SCHWARZ_INEQUALITY2:0" {miz|!(s:(?1832226->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> norm (inprod x y) <=
    sqrt (real_of_complex (inprod x x)) *
    sqrt (real_of_complex (inprod y y)))
proof
  (!(s :(?1832226->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> norm (inprod x y) pow 2 <=
           real_of_complex (inprod x x) * real_of_complex (inprod y y) /\
           &0 <= norm (inprod x y)) [sufficient] by IMP_REWRITE_TAC
    [SCHWARZ_INEQUALITY;
    INPROD_SELF_POS;
    NORM_POS_LE;
    REAL_LE_MUL;
    REAL_LE_POW_2];
qed by TARGET_REWRITE_TAC
  [GSYM (GEN_ALL (Pa.SPEC "norm z" POW_2_SQRT)); GSYM SQRT_MUL]
  SQRT_MONO_LE_EQ, sufficient;
|miz});;

let SCHWARZ_INEQUALITY_ENHANCED = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:724:4:SCHWARZ_INEQUALITY_ENHANCED:0" {miz|!(s:(?1832376->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> real_of_complex ((inprod x y - inprod y x) / (Cx (&2) * ii)) pow 2 <=
    real_of_complex (inprod x x) * real_of_complex (inprod y y))
proof
  (!(s :(?1832376->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> real (--ii * (inprod x y - inprod y x) / Cx (&2))) [sufficient7] by MESON_TAC [INPROD_CNJ; CX_IM_CNJ; REAL_CX];
  (!(s :(?1832376->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> (inprod x y - inprod y x) * inv (Cx (&2)) * inv ii =
           inv ii * (inprod x y - inprod y x) * inv (Cx (&2)) /\
           real (inv ii * (inprod x y - inprod y x) * inv (Cx (&2)))) [sufficient6] by REWRITE_TAC
    [SIMPLE_COMPLEX_ARITH `x*y*inv ii=inv ii*(x*y)`;
    COMPLEX_INV_II;
    GSYM complex_div], sufficient7;
  (!(s :(?1832376->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> Cx
           (real_of_complex
           ((inprod x y - inprod y x) * inv (Cx (&2)) * inv ii)) =
           inv ii * (inprod x y - cnj (inprod x y)) * inv (Cx (&2))) [sufficient5] by IMP_REWRITE_TAC [INPROD_CNJ; REAL_OF_COMPLEX], sufficient6;
  (!(s :(?1832376->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> Cx
           (real_of_complex ((inprod x y - inprod y x) / (Cx (&2) * ii))) =
           Cx (Im (inprod x y))) [sufficient4] by REWRITE_TAC [CX_IM_CNJ; GSYM COMPLEX_INV_II; complex_div; COMPLEX_INV_MUL], sufficient5;
  (!(s :(?1832376->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> real_of_complex ((inprod x y - inprod y x) / (Cx (&2) * ii)) =
           Im (inprod x y)) [sufficient3] by ONCE_REWRITE_TAC [GSYM CX_INJ], sufficient4;
  (!(s :(?1832376->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> real_of_complex ((inprod x y - inprod y x) / (Cx (&2) * ii)) pow
           2 =
           Im (inprod x y) pow 2) [sufficient2] by IMP_REWRITE_TAC [MESON [] `(x:real) = y ==> x pow 2 = y pow 2`], sufficient3;
  (!(s :(?1832376->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> &0 <= Re (inprod x y) pow 2 /\
           real_of_complex ((inprod x y - inprod y x) / (Cx (&2) * ii)) pow
           2 =
           Im (inprod x y) pow 2) [sufficient] by REWRITE_TAC [REAL_LE_POW_2], sufficient2;
qed by IMP_REWRITE_TAC
  [MATCH_MP
     (MESON [REAL_LE_TRANS]
        `!f g. (P ==> f x y <= g x y) ==> P /\ z <= f x y ==> z <= g x y`)
     (SPEC_ALL SCHWARZ_INEQUALITY);
  MATCH_MP (REAL_ARITH `x=y+z ==> &0<=y /\ t=z ==> t<=x`)
    COMPLEX_SQNORM], sufficient;
|miz});;


(* ------------------------------------------------------------------------- *)
(* OPERATORS                                                                 *)
(* ------------------------------------------------------------------------- *)

(* "cop" stands for "Complex-valued function OPerator" *)

new_type_abbrev ("cop",`:cfunB->cfun`);;
new_type_abbrev ("copB",`:cfunC->cfunB`);;
new_type_abbrev ("cops",`:cfun->cfun`);;

let cop_add = new_definition
  `cop_add:cop->cop->cop = fun_map2 (+)`;;

let cop_sub = new_definition
  `cop_sub:cop->cop->cop = fun_map2 (-)`;;

let cop_neg = new_definition
  `cop_neg:cop->cop = (o) (--)`;;

let cop_mul = new_definition
  `cop_mul:cop->copB->(cfunC->cfun) = (o)`;;

let cop_smul = new_definition
  `cop_smul:complex->cop->cop = (o) o (%)`;;

let cop_zero = new_definition
  `cop_zero:cop = K cfun_zero`;;

let cop_pow = define
  `cop_pow (op:cfun->cfun) 0 = I /\
  cop_pow op (SUC n) = cop_mul op (cop_pow op n)`;;

let cop_cnj = new_definition
  `cop_cnj:cop->cop = (o) cfun_cnj`;;

let cop_defs = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:777:4:cop_defs:0" {miz|parameter op be (A->real^2)->A->real^2;
parameter n be num;
(cop_add:((B->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2) =
(fun_map2:((A->real^2)->(A->real^2)->A->real^2)->((B->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2)
(cfun_add:(A->real^2)->(A->real^2)->A->real^2) /\
(cop_sub:((B->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2) =
(fun_map2:((A->real^2)->(A->real^2)->A->real^2)->((B->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2)
(cfun_sub:(A->real^2)->(A->real^2)->A->real^2) /\
(cop_neg:((B->real^2)->A->real^2)->(B->real^2)->A->real^2) =
((o):((A->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2)
(cfun_neg:(A->real^2)->A->real^2) /\
(cop_mul:((B->real^2)->A->real^2)->((C->real^2)->B->real^2)->(C->real^2)->A->real^2) =
((o):((B->real^2)->A->real^2)->((C->real^2)->B->real^2)->(C->real^2)->A->real^2) /\
(cop_smul:real^2->((B->real^2)->A->real^2)->(B->real^2)->A->real^2) =
((o):((A->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2) o
(cfun_smul:real^2->(A->real^2)->A->real^2) /\
(cop_zero:(B->real^2)->A->real^2) =
(K:(A->real^2)->(B->real^2)->A->real^2) (cfun_zero:A->real^2) /\
(!(x:A). (I:A->A) (x:A) = (x:A)) /\
((cop_pow:((A->real^2)->A->real^2)->num->(A->real^2)->A->real^2)
 (op:(A->real^2)->A->real^2)
 0 =
 (I:(A->real^2)->A->real^2) /\
 (cop_pow:((A->real^2)->A->real^2)->num->(A->real^2)->A->real^2)
 (op:(A->real^2)->A->real^2)
 ((SUC:num->num) (n:num)) =
 (cop_mul:((A->real^2)->A->real^2)->((A->real^2)->A->real^2)->(A->real^2)->A->real^2)
 (op:(A->real^2)->A->real^2)
 ((cop_pow:((A->real^2)->A->real^2)->num->(A->real^2)->A->real^2)
  (op:(A->real^2)->A->real^2)
 (n:num))) /\
(cop_cnj:((B->real^2)->A->real^2)->(B->real^2)->A->real^2) =
((o):((A->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2)
(cfun_cnj:(A->real^2)->A->real^2) [1] by ACCEPT_TAC (CONJS
  [cop_add;
  cop_sub;
  cop_neg;
  cop_mul;
  cop_smul;
  cop_zero;
  I_THM;
  cop_pow;
  cop_cnj]);
|miz});;

let prioritize_cop () =
  overload_interface("+",`cop_add:cop->cop->cop`);
  overload_interface("-",`cop_sub:cop->cop->cop`);
  overload_interface("--",`cop_neg:cop->cop`);
  overload_interface("**",`cop_mul:cop->copB->(cfunC->cfun)`);
  overload_interface("pow",`cop_pow:(cfun->cfun)->num->(cfun->cfun)`);
  overload_interface("%",`cop_smul:complex->cop->cop`);;

prioritize_cop ();;

(* Intended restriction of FUN_EQ_THM to the type :cop *)
let COP_EQ = Miz3_inline.prove
  (`!f g:cop. f = g <=> (!x. f x = g x)`,
  ("@binding:Functionspaces/cfunspace.ml:791:4:COP_EQ:0", {miz|!(f:(B->real^2)->A->real^2) g. (f = g <=> (forall x. f x = g x)) by REWRITE_TAC [FUN_EQ_THM];
|miz}));;

let COP_TO_CFUN = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:795:4:COP_TO_CFUN:0" {miz|parameter op be (A->real^2)->A->real^2;
parameter n be num;
((!(x:?1827865) (y:?1827868).
      (K:?1827865->?1827868->?1827865) (x:?1827865) (y:?1827868) =
      (x:?1827865)) /\
 (!(f:B->C) (g:A->B) (x:A).
      ((f:B->C) o (g:A->B)) (x:A) = (f:B->C) ((g:A->B) (x:A))) /\
 (!(f:?1827846->?1827845->?1827834) (g1:?1827848->?1827846) (g2:?1827848->?1827845) 
      (x:?1827848).
      (fun_map2:(?1827846->?1827845->?1827834)->(?1827848->?1827846)->(?1827848->?1827845)->?1827848->?1827834)
      (f:?1827846->?1827845->?1827834)
      (g1:?1827848->?1827846)
      (g2:?1827848->?1827845)
      (x:?1827848) =
      (f:?1827846->?1827845->?1827834)
      ((g1:?1827848->?1827846) (x:?1827848))
      ((g2:?1827848->?1827845) (x:?1827848)))) /\
(!(f:B->C) (g:A->B) (x:A).
     ((f:B->C) o (g:A->B)) (x:A) = (f:B->C) ((g:A->B) (x:A))) /\
((cop_add:((B->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2) =
 (fun_map2:((A->real^2)->(A->real^2)->A->real^2)->((B->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2)
 (cfun_add:(A->real^2)->(A->real^2)->A->real^2) /\
 (cop_sub:((B->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2) =
 (fun_map2:((A->real^2)->(A->real^2)->A->real^2)->((B->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2)
 (cfun_sub:(A->real^2)->(A->real^2)->A->real^2) /\
 (cop_neg:((B->real^2)->A->real^2)->(B->real^2)->A->real^2) =
 ((o):((A->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2)
 (cfun_neg:(A->real^2)->A->real^2) /\
 (cop_mul:((B->real^2)->A->real^2)->((C->real^2)->B->real^2)->(C->real^2)->A->real^2) =
 ((o):((B->real^2)->A->real^2)->((C->real^2)->B->real^2)->(C->real^2)->A->real^2) /\
 (cop_smul:real^2->((B->real^2)->A->real^2)->(B->real^2)->A->real^2) =
 ((o):((A->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2) o
 (cfun_smul:real^2->(A->real^2)->A->real^2) /\
 (cop_zero:(B->real^2)->A->real^2) =
 (K:(A->real^2)->(B->real^2)->A->real^2) (cfun_zero:A->real^2) /\
 (!(x:A). (I:A->A) (x:A) = (x:A)) /\
 ((cop_pow:((A->real^2)->A->real^2)->num->(A->real^2)->A->real^2)
  (op:(A->real^2)->A->real^2)
  0 =
  (I:(A->real^2)->A->real^2) /\
  (cop_pow:((A->real^2)->A->real^2)->num->(A->real^2)->A->real^2)
  (op:(A->real^2)->A->real^2)
  ((SUC:num->num) (n:num)) =
  (cop_mul:((A->real^2)->A->real^2)->((A->real^2)->A->real^2)->(A->real^2)->A->real^2)
  (op:(A->real^2)->A->real^2)
  ((cop_pow:((A->real^2)->A->real^2)->num->(A->real^2)->A->real^2)
   (op:(A->real^2)->A->real^2)
  (n:num))) /\
 (cop_cnj:((B->real^2)->A->real^2)->(B->real^2)->A->real^2) =
 ((o):((A->real^2)->A->real^2)->((B->real^2)->A->real^2)->(B->real^2)->A->real^2)
 (cfun_cnj:(A->real^2)->A->real^2)) /\
(!(f:(B->real^2)->A->real^2) (g:(B->real^2)->A->real^2).
     ((f:(B->real^2)->A->real^2) = (g:(B->real^2)->A->real^2)) =
     (!(x:B->real^2).
          (f:(B->real^2)->A->real^2) (x:B->real^2) =
          (g:(B->real^2)->A->real^2) (x:B->real^2))) [1] by MIZ3_HOL_RULE (CONJS [FUN_MAP_THMS; o_THM; cop_defs; COP_EQ]);
|miz});;

let COP_POW_CONV =
  let th = REWRITE_CONV[cop_pow;cop_mul;I_O_ID] `cop_pow t (SUC 0)` in
  fun t ->
    let (h,_) = strip_comb t in
    if name_of h = "cop_pow"
    then (CHANGED_CONV (RAND_CONV (REDEPTH_CONV num_CONV)
      THENC REWRITE_CONV[cop_pow;th])) t
    else failwith "COP_POW_CONV";;

let COP_ARITH_TAC =
  let lemma = MESON[] `(!x. P x <=> Q x) ==> (!x. P x) = (!x. Q x)` in
  CONV_TAC (TOP_DEPTH_CONV COP_POW_CONV)
  THEN REWRITE_TAC[COP_TO_CFUN]
  THEN (CFUN_ARITH_TAC
    ORELSE (REPEAT STRIP_TAC THEN CONV_TAC PRENEX_CONV
      THEN MATCH_MP_TAC lemma THEN CFUN_ARITH_TAC));;

let COP_ARITH t = prove(t,COP_ARITH_TAC);;

(* Properties *)
let COP_ZERO = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:817:4:COP_ZERO:0" {miz|!x. ((cop_zero :(?1832650->real^2)->?1832652->real^2) x = cfun_zero) by COP_ARITH;
|miz});;

let COP_SMUL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:819:4:COP_SMUL:0" {miz|!a (op:?1832677->real^2). (a % op = (\x. a * op x)) by COP_ARITH;
|miz});;

let COP_SMUL_THM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:821:4:COP_SMUL_THM:0" {miz|!a (op:(?1832707->real^2)->?1832711->real^2) x. ((a % op) x = a % op x) by COP_ARITH;
|miz});;

let COP_SMUL_ALT = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:823:4:COP_SMUL_ALT:0" {miz|!a (op:?1832741->real^2). (a % op = (\x. a * op x)) by COP_ARITH;
|miz});;

let COP_MUL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:825:4:COP_MUL:0" {miz|!(op1:(?1832766->real^2)->?1832768->real^2) (op2:(?1832767->real^2)->?1832766->real^2). (op1 ** op2 = (\x. op1 (op2 x))) by COP_ARITH;
|miz});;

let COP_ADD = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:827:4:COP_ADD:0" {miz|!(op1:(?1832794->real^2)->?1832798->real^2) op2. (op1 + op2 = (\x. op1 x + op2 x)) by COP_ARITH;
|miz});;

let COP_SUB_ABS = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:829:4:COP_SUB_ABS:0" {miz|!(op1:(?1832826->real^2)->?1832830->real^2) op2. (op1 - op2 = (\x. op1 x - op2 x)) by COP_ARITH;
|miz});;

let COP_ADD_THM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:831:4:COP_ADD_THM:0" {miz|!(op1:(?1832861->real^2)->?1832865->real^2) op2 x. ((op1 + op2) x = op1 x + op2 x) by COP_ARITH;
|miz});;

let COP_SUB_THM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:833:4:COP_SUB_THM:0" {miz|!(op1:(?1832896->real^2)->?1832900->real^2) op2 x. ((op1 - op2) x = op1 x - op2 x) by COP_ARITH;
|miz});;

let COP_ZERO_THM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:835:4:COP_ZERO_THM:0" {miz|parameter x be ?1832911->real^2;
(cop_zero :(?1832911->real^2)->?1832913->real^2) x = cfun_zero by COP_ARITH;
|miz});;

let COP_MUL_LID = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:837:4:COP_MUL_LID:0" {miz|!(op:(?1832929->real^2)->?1832930->real^2). (I ** op = op) by COP_ARITH;
|miz});;

let COP_MUL_RID = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:839:4:COP_MUL_RID:0" {miz|!(op:(?1832948->real^2)->?1832950->real^2). (op ** I = op) by COP_ARITH;
|miz});;

let COP_I_ID = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:841:4:COP_I_ID:0" {miz|(forall (op :(?1832929->real^2)->?1832930->real^2).
     I ** (op :(?1832929->real^2)->?1832930->real^2) =
     (op :(?1832929->real^2)->?1832930->real^2)) /\
(forall (op :(?1832948->real^2)->?1832950->real^2).
     (op :(?1832948->real^2)->?1832950->real^2) ** I =
     (op :(?1832948->real^2)->?1832950->real^2)) by CONJ COP_MUL_LID COP_MUL_RID;
|miz});;

let COP_ENTIRE = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:843:4:COP_ENTIRE:0" {miz|!a (x:(?1832987->real^2)->?1832988->real^2). (a % x = cop_zero <=> a = Cx (&0) \/ x = cop_zero) by COP_ARITH;
|miz});;

let COP_ZERO_NEQ_ID = Miz3_inline.prove
  (`~(I = cop_zero)`,
  ("@binding:Functionspaces/cfunspace.ml:846:4:COP_ZERO_NEQ_ID:0", {miz|~((I :(?1832998->real^2)->?1832998->real^2) = cop_zero)
proof
  exists (x :?1832998->real^2) x'. ~((x :?1832998->real^2) x' = Cx (&0)) [sufficient]
  proof
    take \(x:?1832998). Cx (&1);
  qed by CONV_TAC COMPLEX_FIELD;
qed by REWRITE_TAC [COP_TO_CFUN; CFUN_TO_COMPLEX; NOT_FORALL_THM], sufficient;
|miz}));;

let COP_SMUL_I_ZERO = Miz3_inline.prove
  (`!a. a % I = cop_zero <=> a = Cx(&0)`,
  ("@binding:Functionspaces/cfunspace.ml:851:4:COP_SMUL_I_ZERO:0", {miz|!a. (a % (I :(?1833029->real^2)->?1833029->real^2) = cop_zero <=>
a = Cx (&0)) by REWRITE_TAC [COP_ENTIRE; COP_ZERO_NEQ_ID];
|miz}));;

let COP_SMUL_I_ONE = Miz3_inline.prove
  (`!a. a % I = I <=> a = Cx(&1)`,
  ("@binding:Functionspaces/cfunspace.ml:855:4:COP_SMUL_I_ONE:0", {miz|!a. (a % (I :(?1833055->real^2)->?1833055->real^2) =
(I :(?1833055->real^2)->?1833055->real^2) <=>
a = Cx (&1))
proof
  forall a.
      (forall (x :?1833055->real^2) x'.
           a * (x :?1833055->real^2) x' = (x :?1833055->real^2) x') <=>
      a = Cx (&1) [sufficient]
  proof
    let a be real^2;
    (forall (x :?1833055->real^2) x'.
         a * (x :?1833055->real^2) x' = (x :?1833055->real^2) x')
    ==> a = Cx (&1) [forward] by (DISCH_THEN ((o) MP_TAC (Pa.SPEC "\\x.Cx(&1)")) THEN CONV_TAC COMPLEX_FIELD);
    a = Cx (&1)
    ==> (forall (x :?1833055->real^2) x'.
             a * (x :?1833055->real^2) x' = (x :?1833055->real^2) x') [backward] by CONV_TAC COMPLEX_FIELD;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [COP_TO_CFUN; CFUN_TO_COMPLEX], sufficient;
|miz}));;

let COP_MUL_I_SYM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:861:4:COP_MUL_I_SYM:0" {miz|!(op:(?1833088->real^2)->?1833089->real^2). (op ** I = I ** op) by COP_ARITH;
|miz});;

let COP_ADD_I_SYM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:863:4:COP_ADD_I_SYM:0" {miz|!(op:(?1833115->real^2)->?1833115->real^2). (op + I = I + op) by COP_ARITH;
|miz});;

let COP_I_SCALAR = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:865:4:COP_I_SCALAR:0" {miz|parameter a be real^2;
(\(x :?1833142->real^2). a % (x :?1833142->real^2)) = a % I by COP_ARITH;
|miz});;

let COP_MUL_THM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:867:4:COP_MUL_THM:0" {miz|!(x:?1833173->real^2) (op1:(?1833172->real^2)->?1833174->real^2) op2. ((op1 ** op2) x = op1 (op2 x)) by COP_ARITH;
|miz});;

let COP_SMUL_LNEG = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:869:4:COP_SMUL_LNEG:0" {miz|!a (op:(?1833209->real^2)->?1833210->real^2). (--a % op = --(a % op)) by COP_ARITH;
|miz});;

let COP_SMUL_RNEG = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:871:4:COP_SMUL_RNEG:0" {miz|!a (op:(?1833250->real^2)->?1833251->real^2). (a % --op = --(a % op)) by COP_ARITH;
|miz});;

let COP_SUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:873:4:COP_SUB:0" {miz|!(op1:(?1833284->real^2)->?1833285->real^2) op2. (op1 - op2 = op1 + --op2) by COP_ARITH;
|miz});;

let COP_SUB_NEG = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:875:4:COP_SUB_NEG:0" {miz|!(op1:(?1833316->real^2)->?1833317->real^2) op2. (op1 - op2 = op1 + --op2) by COP_ARITH;
|miz});;

let COP_NEG_NEG = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:877:4:COP_NEG_NEG:0" {miz|!(op:(?1833338->real^2)->?1833339->real^2). (-- --op = op) by COP_ARITH;
|miz});;

let COP_NEG_ADD = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:879:4:COP_NEG_ADD:0" {miz|!(op1:(?1833376->real^2)->?1833377->real^2) op2. (--(op1 + op2) = --op1 + --op2) by COP_ARITH;
|miz});;

let COP_NEG_SUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:881:4:COP_NEG_SUB:0" {miz|!(op1:(?1833416->real^2)->?1833417->real^2) op2. (--(op1 - op2) = --op1 + op2) by COP_ARITH;
|miz});;

let COP_NEG_CLAUSES = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:883:4:COP_NEG_CLAUSES:0" {miz|(!(op :(?1833338->real^2)->?1833339->real^2).
 cop_neg (cop_neg op) = op) /\
(!(op1 :(?1833376->real^2)->?1833377->real^2).
 !op2. cop_neg (cop_add op1 op2) = cop_add (cop_neg op1) (cop_neg op2)) /\
(!(op1 :(?1833416->real^2)->?1833417->real^2).
 !op2. cop_neg (cop_sub op1 op2) = cop_add (cop_neg op1) op2) /\
(!(op1 :(?1833284->real^2)->?1833285->real^2).
 !op2. cop_sub op1 op2 = cop_add op1 (cop_neg op2)) /\
(!(op1 :(?1833316->real^2)->?1833317->real^2).
 !op2. cop_sub op1 op2 = cop_add op1 (cop_neg op2)) [1] by MIZ3_HOL_RULE (CONJS [COP_NEG_NEG; COP_NEG_ADD; COP_NEG_SUB; COP_SUB; COP_SUB_NEG]);
|miz});;

let COP_SMUL_ASSOC = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:886:4:COP_SMUL_ASSOC:0" {miz|!a b (op:(?1833461->real^2)->?1833462->real^2). (a % (b % op) = (a * b) % op) by COP_ARITH;
|miz});;

let COP_SMUL_SYM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:888:4:COP_SMUL_SYM:0" {miz|!a b (op:(?1833507->real^2)->?1833508->real^2). (a % (b % op) = b % (a % op)) by COP_ARITH;
|miz});;

let COP_MUL_LSMUL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:890:4:COP_MUL_LSMUL:0" {miz|parameter a be real^2;
!(op1:(?1833554->real^2)->?1833556->real^2) (op2:(?1833555->real^2)->?1833554->real^2). (a % op1 ** op2 = a % (op1 ** op2)) by COP_ARITH;
|miz});;

let COP_ADD_LDISTRIB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:892:4:COP_ADD_LDISTRIB:0" {miz|!a (op1:(?1833609->real^2)->?1833610->real^2) op2. (a % (op1 + op2) = a % op1 + a % op2) by COP_ARITH;
|miz});;

let COP_ADD_RDISTRIB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:895:4:COP_ADD_RDISTRIB:0" {miz|!a b (op:(?1833664->real^2)->?1833665->real^2). ((a + b) % op = a % op + b % op) by COP_ARITH;
|miz});;

let COP_SMUL_INV_ID = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:897:4:COP_SMUL_INV_ID:0" {miz|!a (op:(?1833710->real^2)->?1833711->real^2). (~(a = Cx (&0)) ==> a % (inv a % op) = op) by COP_ARITH;
|miz});;

let COP_SUB_LDISTRIB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:900:4:COP_SUB_LDISTRIB:0" {miz|!a (x:(?1833758->real^2)->?1833759->real^2) y. (a % (x - y) = a % x - a % y) by COP_ARITH;
|miz});;

let COP_SUB_RADD = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:902:4:COP_SUB_RADD:0" {miz|!(x:(?1833804->real^2)->?1833805->real^2) y z. (x - (y + z) = x - y - z) by COP_ARITH;
|miz});;

let COP_ADD_RSUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:904:4:COP_ADD_RSUB:0" {miz|!(x:(?1833848->real^2)->?1833849->real^2) y z. (x + y - z = (x + y) - z) by COP_ARITH;
|miz});;

let COP_SUB_SUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:906:4:COP_SUB_SUB:0" {miz|!(x:(?1833892->real^2)->?1833893->real^2) y z. (x - (y - z) = x - y + z) by COP_ARITH;
|miz});;

let COP_ADD_SYM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:908:4:COP_ADD_SYM:0" {miz|!(op1:(?1833922->real^2)->?1833923->real^2) op2. (op1 + op2 = op2 + op1) by COP_ARITH;
|miz});;

let COP_ADD_ASSOC = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:910:4:COP_ADD_ASSOC:0" {miz|!(x:(?1833962->real^2)->?1833963->real^2) y z. ((x + y) + z = x + y + z) by COP_ARITH;
|miz});;

let COP_ADD_AC = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:912:4:COP_ADD_AC:0" {miz|!(m:(?1834046->real^2)->?1834047->real^2) n p. (m + n = n + m /\ (m + n) + p = m + n + p /\ m + n + p = n + m + p) by COP_ARITH;
|miz});;

let COP_MUL_ASSOC = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:915:4:COP_MUL_ASSOC:0" {miz|!(x:(?1834115->real^2)->?1834112->real^2) y (z:(?1834114->real^2)->?1834113->real^2). ((x ** y) ** z = x ** y ** z) by COP_ARITH;
|miz});;

let COP_SUB_ADD = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:917:4:COP_SUB_ADD:0" {miz|!(x:(?1834162->real^2)->?1834163->real^2) y z. (x - y + z = (x + z) - y) by COP_ARITH;
|miz});;

let COP_NEG_INJ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:919:4:COP_NEG_INJ:0" {miz|!(x:(?1834195->real^2)->?1834196->real^2) y. (--x = --y <=> x = y) by COP_ARITH;
|miz});;

let COP_EQ_ADD_LCANCEL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:921:4:COP_EQ_ADD_LCANCEL:0" {miz|!(x:(?1834230->real^2)->?1834231->real^2) y z. (x + y = x + z <=> y = z) by COP_ARITH;
|miz});;

let COP_EQ_ADD_RCANCEL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:923:4:COP_EQ_ADD_RCANCEL:0" {miz|!(x:(?1834265->real^2)->?1834266->real^2) y z. (x + z = y + z <=> x = y) by COP_ARITH;
|miz});;

let COP_EQ_SUB_LCANCEL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:925:4:COP_EQ_SUB_LCANCEL:0" {miz|!(x:(?1834300->real^2)->?1834301->real^2) y z. (x - y = x - z <=> y = z) by COP_ARITH;
|miz});;

let COP_EQ_LSUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:927:4:COP_EQ_LSUB:0" {miz|!(x:(?1834335->real^2)->?1834336->real^2) y z. (x - y = z <=> x = z + y) by COP_ARITH;
|miz});;

let COP_EQ_RSUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:929:4:COP_EQ_RSUB:0" {miz|!(x:(?1834370->real^2)->?1834371->real^2) y z. (x = y - z <=> x + z = y) by COP_ARITH;
|miz});;

let COP_MUL_LZERO = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:931:4:COP_MUL_LZERO:0" {miz|!(op:(?1834394->real^2)->?1834393->real^2). ((cop_zero :(?1834393->real^2)->?1834395->real^2) ** op = cop_zero) by COP_ARITH;
|miz});;

let COP_SUB_REFL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:933:4:COP_SUB_REFL:0" {miz|!(op:(?1834412->real^2)->?1834413->real^2). (op - op = cop_zero) by COP_ARITH;
|miz});;

let COP_SMUL_LID_NEG = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:935:4:COP_SMUL_LID_NEG:0" {miz|!(x:(?1834440->real^2)->?1834441->real^2). (--Cx (&1) % x = --x) by COP_ARITH;
|miz});;

let COP_ADD_RID = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:937:4:COP_ADD_RID:0" {miz|!(op:(?1834462->real^2)->?1834463->real^2). (op + cop_zero = op) by COP_ARITH;
|miz});;

let COP_ADD_LID = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:939:4:COP_ADD_LID:0" {miz|!(op:(?1834479->real^2)->?1834480->real^2). (cop_zero + op = op) by COP_ARITH;
|miz});;

let COP_SMUL_LID = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:941:4:COP_SMUL_LID:0" {miz|!(op:(?1834498->real^2)->?1834499->real^2). (Cx (&1) % op = op) by COP_ARITH;
|miz});;

let COP_SMUL_RZERO = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:943:4:COP_SMUL_RZERO:0" {miz|parameter a be real^2;
!(op:?1834506). (a % (cop_zero :(?1834518->real^2)->?1834519->real^2) =
(cop_zero :(?1834518->real^2)->?1834519->real^2)) by COP_ARITH;
|miz});;

let COP_SUB_LZERO = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:945:4:COP_SUB_LZERO:0" {miz|!(op:(?1834539->real^2)->?1834540->real^2). (cop_zero - op = --op) by COP_ARITH;
|miz});;

let COP_SUB_RZERO = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:947:4:COP_SUB_RZERO:0" {miz|!(op:(?1834558->real^2)->?1834559->real^2). (op - cop_zero = op) by COP_ARITH;
|miz});;

let COP_SMUL_LZERO = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:949:4:COP_SMUL_LZERO:0" {miz|!(x:(?1834579->real^2)->?1834580->real^2). (Cx (&0) % x = cop_zero) by COP_ARITH;
|miz});;

let COP_ZERO_CLAUSES = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:951:4:COP_ZERO_CLAUSES:0" {miz|parameter a be real^2;
(!(op:(?1834394->real^2)->?1834393->real^2).
     (cop_mul:((?1834393->real^2)->?1834395->real^2)->((?1834394->real^2)->?1834393->real^2)->(?1834394->real^2)->?1834395->real^2)
     (cop_zero:(?1834393->real^2)->?1834395->real^2)
     (op:(?1834394->real^2)->?1834393->real^2) =
     (cop_zero:(?1834394->real^2)->?1834395->real^2)) /\
(!(op:(?1834412->real^2)->?1834413->real^2).
     (cop_sub:((?1834412->real^2)->?1834413->real^2)->((?1834412->real^2)->?1834413->real^2)->(?1834412->real^2)->?1834413->real^2)
     (op:(?1834412->real^2)->?1834413->real^2)
     (op:(?1834412->real^2)->?1834413->real^2) =
     (cop_zero:(?1834412->real^2)->?1834413->real^2)) /\
(!(op:(?1834462->real^2)->?1834463->real^2).
     (cop_add:((?1834462->real^2)->?1834463->real^2)->((?1834462->real^2)->?1834463->real^2)->(?1834462->real^2)->?1834463->real^2)
     (op:(?1834462->real^2)->?1834463->real^2)
     (cop_zero:(?1834462->real^2)->?1834463->real^2) =
     (op:(?1834462->real^2)->?1834463->real^2)) /\
(!(op:(?1834479->real^2)->?1834480->real^2).
     (cop_add:((?1834479->real^2)->?1834480->real^2)->((?1834479->real^2)->?1834480->real^2)->(?1834479->real^2)->?1834480->real^2)
     (cop_zero:(?1834479->real^2)->?1834480->real^2)
     (op:(?1834479->real^2)->?1834480->real^2) =
     (op:(?1834479->real^2)->?1834480->real^2)) /\
(!(op:?1834506).
     (cop_smul:real^2->((?1834518->real^2)->?1834519->real^2)->(?1834518->real^2)->?1834519->real^2)
     (a:real^2)
     (cop_zero:(?1834518->real^2)->?1834519->real^2) =
     (cop_zero:(?1834518->real^2)->?1834519->real^2)) [1] by MIZ3_HOL_RULE (CONJS [COP_MUL_LZERO; COP_SUB_REFL; COP_ADD_RID; COP_ADD_LID; COP_SMUL_RZERO]);
|miz});;

let COP_ADD_MUL_RDISTRIB =
  (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:954:4:COP_ADD_MUL_RDISTRIB:0" {miz|!(op1:(?1834630->real^2)->?1834632->real^2) op2 (op3:(?1834631->real^2)->?1834630->real^2). ((op1 + op2) ** op3 = op1 ** op3 + op2 ** op3) by COP_ARITH;
|miz});;

let COP_SUB_MUL_RDISTRIB =
  (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:957:4:COP_SUB_MUL_RDISTRIB:0" {miz|!(op1:(?1834693->real^2)->?1834695->real^2) op2 (op3:(?1834694->real^2)->?1834693->real^2). ((op1 - op2) ** op3 = op1 ** op3 - op2 ** op3) by COP_ARITH;
|miz});;

let COP_EQ_LSUB_LSUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:960:4:COP_EQ_LSUB_LSUB:0" {miz|!(x:(?1834738->real^2)->?1834739->real^2) y z. (x - y = z <=> x - z = y) by COP_ARITH;
|miz});;

let COP_EQ_LSMUL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:962:4:COP_EQ_LSMUL:0" {miz|!a (x:(?1834783->real^2)->?1834784->real^2) y. (a % x = a % y <=> x = y \/ a = Cx (&0)) by COP_ARITH;
|miz});;

let COP_EQ_MUL_LCANCEL2 = Miz3_inline.prove
  (`!x y z t:cop. ~(x=Cx(&0)) ==> (x % y = z % t <=> y = (z / x) % t)`,
  ("@binding:Functionspaces/cfunspace.ml:964:4:COP_EQ_MUL_LCANCEL2:0", {miz|!x (y:(B->real^2)->A->real^2) z t. (~(x = Cx (&0)) ==> (x % y = z % t <=> y = (z / x) % t))
proof
  forall x (y :(B->real^2)->A->real^2) z t.
      ~(x = Cx (&0))
      ==> ((forall x' x''.
                x * (y :(B->real^2)->A->real^2) x' x'' = z * t x' x'') <=>
           (forall x' x''.
                (y :(B->real^2)->A->real^2) x' x'' = z / x * t x' x'')) [sufficient]
  proof
    let x be real^2;
    let y be (B->real^2)->A->real^2;
    let z be real^2;
    let t be (B->real^2)->A->real^2;
    assume ~(x = Cx (&0)) [hyp];
    now [sufficient3]
      let x' be B->real^2;
      let x'' be A;
      thus x * y x' x'' = z * t x' x'' <=> y x' x'' = z / x * t x' x''
      proof
        ~(x = Cx (&0))
        ==> (x * y x' x'' = z * t x' x'' <=> y x' x'' = z / x * t x' x'') [sufficient4] by CONV_TAC COMPLEX_FIELD;
      qed by MATCH_MP_TAC, sufficient4, hyp;
    end;
    forall x' x''.
        x * y x' x'' = z * t x' x'' <=> y x' x'' = z / x * t x' x'' [sufficient2] by REPEAT GEN_TAC, hyp, sufficient3;
  qed by MATCH_MP_TAC
    (MESON []
       `(!x y. P x y <=> Q x y) ==> (!x y. P x y) = !x y. Q x y`), sufficient2;
qed by REWRITE_TAC [COP_TO_CFUN; CFUN_TO_COMPLEX], sufficient;
|miz}));;

let COP_POW_2 = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:971:4:COP_POW_2:0" {miz|!(op:(?1834908->real^2)->?1834908->real^2). (op pow 2 = op ** op) by COP_ARITH;
|miz});;

let COP_POW_I = Miz3_inline.prove
(`!n. I pow n = I`, ("@binding:Functionspaces/cfunspace.ml:973:4:COP_POW_I:0", {miz|!n. ((I :(?1834927->real^2)->?1834927->real^2) pow n =
(I :(?1834927->real^2)->?1834927->real^2))
proof
  (I :(?1834927->real^2)->?1834927->real^2) pow 0 =
  (I :(?1834927->real^2)->?1834927->real^2) [base] by ASM_SIMP_TAC [cop_pow; COP_MUL_LID];
  now [step]
    let n be num;
    assume (I :(?1834927->real^2)->?1834927->real^2) pow n =
    (I :(?1834927->real^2)->?1834927->real^2) [hyp];
    thus (I :(?1834927->real^2)->?1834927->real^2) pow SUC n =
    (I :(?1834927->real^2)->?1834927->real^2) by ASM_SIMP_TAC [cop_pow; COP_MUL_LID], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let COP_POW_ZERO = Miz3_inline.prove(
 `!n. cop_zero pow  (n+1) = cop_zero`, ("@binding:Functionspaces/cfunspace.ml:976:4:COP_POW_ZERO:0", {miz|!n. ((cop_zero :(?1834947->real^2)->?1834947->real^2) pow (n + 1) =
(cop_zero :(?1834947->real^2)->?1834947->real^2))
proof
  (cop_zero :(?1834947->real^2)->?1834947->real^2) pow (0 + 1) =
  (cop_zero :(?1834947->real^2)->?1834947->real^2) [base] by ASM_MESON_TAC [cop_pow; ADD_CLAUSES; ADD1; COP_MUL_LZERO; COP_MUL_RID];
  now [step]
    let n be num;
    assume (cop_zero :(?1834947->real^2)->?1834947->real^2) pow (n + 1) =
    (cop_zero :(?1834947->real^2)->?1834947->real^2) [hyp];
    thus (cop_zero :(?1834947->real^2)->?1834947->real^2) pow (SUC n + 1) =
    (cop_zero :(?1834947->real^2)->?1834947->real^2) by ASM_MESON_TAC [cop_pow; ADD_CLAUSES; ADD1; COP_MUL_LZERO; COP_MUL_RID], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let COP_POW_COMMUTE_N = Miz3_inline.prove
 (`!op1 op2. op1 ** op2 = op2 ** op1 ==>
    !n. op1 ** op2 pow n = op2 pow n ** op1`,
        ("@binding:Functionspaces/cfunspace.ml:980:4:COP_POW_COMMUTE_N:0", {miz|!(op1:(?1835021->real^2)->?1835021->real^2) op2. (op1 ** op2 = op2 ** op1
==> (forall n. op1 ** op2 pow n = op2 pow n ** op1))
proof
  let op1 op2 be (?1835021->real^2)->?1835021->real^2;
  assume op1 ** op2 = op2 ** op1 [hyp];
  op1 ** op2 pow 0 = op2 pow 0 ** op1 [base] by ASM_REWRITE_TAC [cop_pow; GSYM COP_MUL_ASSOC; COP_MUL_LID; COP_MUL_RID];
  now [step]
    let n be num;
    assume op1 ** op2 pow n = op2 pow n ** op1 [hyp2];
    thus op1 ** op2 pow SUC n = op2 pow SUC n ** op1 by (ASM_REWRITE_TAC [cop_pow; GSYM COP_MUL_ASSOC; COP_MUL_LID; COP_MUL_RID] THEN ASM_REWRITE_TAC [GSYM cop_pow; COP_MUL_ASSOC]), hyp, hyp2;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let COP_ADD_2 = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:987:4:COP_ADD_2:0" {miz|!(op:(?1835056->real^2)->?1835057->real^2). (Cx (&2) % op = op + op) by COP_ARITH;
|miz});;

(* ------------------------------------------------------------------------- *)
(* Bounded OPERATORS                                                          *)
(* ------------------------------------------------------------------------- *)


(* ------------------------------------------------------------------------- *)
(* LINEAR OPERATORS                                                          *)
(* ------------------------------------------------------------------------- *)

let is_linear_cop = new_definition
  `is_linear_cop (op:cop) <=>
    !x y. op (x + y) = op x + op y /\ !a. op (a % x) = a % (op x)`;;

let LINCOP_ADD = Miz3_inline.prove
  (`!x y op. is_linear_cop op ==> op (x + y) = op x + op y`,
  ("@binding:Functionspaces/cfunspace.ml:1002:4:LINCOP_ADD:0", {miz|!x y (op:(?1835161->real^2)->?1835164->real^2). (is_linear_cop op ==> op (x + y) = op x + op y) by SIMP_TAC [is_linear_cop];
|miz}));;

let LINCOP_SMUL = Miz3_inline.prove
  (`!a x op. is_linear_cop op ==> op (a % x) = a % op x`,
  ("@binding:Functionspaces/cfunspace.ml:1006:4:LINCOP_SMUL:0", {miz|!a x (op:(?1835204->real^2)->?1835207->real^2). (is_linear_cop op ==> op (a % x) = a % op x) by SIMP_TAC [is_linear_cop];
|miz}));;

let LINCOP_SUB = Miz3_inline.prove
  (`!x y op. is_linear_cop op ==> op (x - y) = op x - op y`,
  ("@binding:Functionspaces/cfunspace.ml:1010:4:LINCOP_SUB:0", {miz|!x y (op:(?1835246->real^2)->?1835249->real^2). (is_linear_cop op ==> op (x - y) = op x - op y) by SIMP_TAC [is_linear_cop; CFUN_SUB_NEG; GSYM CFUN_SMUL_LID_NEG];
|miz}));;

let LINCOP_MUL_RSMUL = Miz3_inline.prove
  (`!a op1 op2. is_linear_cop op2 ==> op2 ** (a % op1) = a % (op2 ** op1)`,
  ("@binding:Functionspaces/cfunspace.ml:1014:4:LINCOP_MUL_RSMUL:0", {miz|!a (op1:(?1835303->real^2)->?1835302->real^2) (op2:(?1835302->real^2)->?1835304->real^2). (is_linear_cop op2 ==> op2 ** a % op1 = a % (op2 ** op1)) by SIMP_TAC [is_linear_cop; COP_TO_CFUN];
|miz}));;

let LINCOP_SMUL_CLAUSES = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1018:4:LINCOP_SMUL_CLAUSES:0" {miz|parameter a be real^2;
(!a (op1 :(?1835303->real^2)->?1835302->real^2) (op2 :(?1835302->real^2)->?1835304->real^2).
     is_linear_cop (op2 :(?1835302->real^2)->?1835304->real^2)
     ==> cop_mul (op2 :(?1835302->real^2)->?1835304->real^2)
         (cop_smul a (op1 :(?1835303->real^2)->?1835302->real^2)) =
         cop_smul a
         (cop_mul (op2 :(?1835302->real^2)->?1835304->real^2)
         (op1 :(?1835303->real^2)->?1835302->real^2))) /\
(!a (op1 :(?1833609->real^2)->?1833610->real^2) op2.
     cop_smul a
     (cop_add (op1 :(?1833609->real^2)->?1833610->real^2) op2) =
     cop_add (cop_smul a (op1 :(?1833609->real^2)->?1833610->real^2))
     (cop_smul a op2)) /\
(!a (x :(?1833758->real^2)->?1833759->real^2) y.
     cop_smul a (cop_sub (x :(?1833758->real^2)->?1833759->real^2) y) =
     cop_sub (cop_smul a (x :(?1833758->real^2)->?1833759->real^2))
     (cop_smul a y)) /\
(!(op1 :(?1833554->real^2)->?1833556->real^2).
 (!(op2 :(?1833555->real^2)->?1833554->real^2).
  cop_mul (cop_smul a op1) op2 = cop_smul a (cop_mul op1 op2))) /\
(!(x :(?1834115->real^2)->?1834112->real^2).
 !y (z :(?1834114->real^2)->?1834113->real^2).
     cop_mul (cop_mul x y) (z :(?1834114->real^2)->?1834113->real^2) =
     cop_mul x (cop_mul y (z :(?1834114->real^2)->?1834113->real^2))) /\
(!(op :(?1832929->real^2)->?1832930->real^2). cop_mul I op = op) [1] by MIZ3_HOL_RULE (CONJS
  [LINCOP_MUL_RSMUL;
  COP_ADD_LDISTRIB;
  COP_SUB_LDISTRIB;
  COP_MUL_LSMUL;
  COP_MUL_ASSOC;
  COP_MUL_LID]);
|miz});;

let LINCOP_MUL_RMUL = Miz3_inline.prove
  (`!op1 op2. is_linear_cop op2 ==> op2 ** (a % op1) = a % (op2 ** op1)`,
  ("@binding:Functionspaces/cfunspace.ml:1021:4:LINCOP_MUL_RMUL:0", {miz|parameter a be real^2;
!(op1:(?1835358->real^2)->?1835357->real^2) (op2:(?1835357->real^2)->?1835359->real^2). (is_linear_cop op2 ==> op2 ** a % op1 = a % (op2 ** op1)) by SIMP_TAC [is_linear_cop; COP_TO_CFUN];
|miz}));;

let LINCOP_ADD_MUL_LDISTRIB = Miz3_inline.prove
  (`!op1 op2 op3. is_linear_cop op3 ==>
      op3 ** (op1 + op2) = op3 ** op1 + op3 ** op2`,
  ("@binding:Functionspaces/cfunspace.ml:1025:4:LINCOP_ADD_MUL_LDISTRIB:0", {miz|!(op1:(?1835423->real^2)->?1835422->real^2) op2 (op3:(?1835422->real^2)->?1835424->real^2). (is_linear_cop op3 ==> op3 ** (op1 + op2) = op3 ** op1 + op3 ** op2) by SIMP_TAC [is_linear_cop; COP_TO_CFUN];
|miz}));;

let LINCOP_SUB_MUL_LDISTRIB = Miz3_inline.prove
  (`!op1 op2 op3. is_linear_cop op3 ==>
      op3 ** (op1 - op2) = op3 ** op1 - op3 ** op2`,
  ("@binding:Functionspaces/cfunspace.ml:1030:4:LINCOP_SUB_MUL_LDISTRIB:0", {miz|!(op1:(?1835491->real^2)->?1835490->real^2) op2 (op3:(?1835490->real^2)->?1835492->real^2). (is_linear_cop op3 ==> op3 ** (op1 - op2) = op3 ** op1 - op3 ** op2) by SIMP_TAC [is_linear_cop; COP_TO_CFUN; LINCOP_SUB];
|miz}));;

let LINCOP_MUL_DISTRIB_CLAUSES =
  (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1035:4:LINCOP_MUL_DISTRIB_CLAUSES:0" {miz|(!(op1 :(?1834630->real^2)->?1834632->real^2).
 !op2 (op3 :(?1834631->real^2)->?1834630->real^2).
     cop_mul (cop_add op1 op2)
     (op3 :(?1834631->real^2)->?1834630->real^2) =
     cop_add (cop_mul op1 (op3 :(?1834631->real^2)->?1834630->real^2))
     (cop_mul op2 (op3 :(?1834631->real^2)->?1834630->real^2))) /\
(!(op1 :(?1834693->real^2)->?1834695->real^2).
 !op2 (op3 :(?1834694->real^2)->?1834693->real^2).
     cop_mul (cop_sub op1 op2)
     (op3 :(?1834694->real^2)->?1834693->real^2) =
     cop_sub (cop_mul op1 (op3 :(?1834694->real^2)->?1834693->real^2))
     (cop_mul op2 (op3 :(?1834694->real^2)->?1834693->real^2))) /\
(!(op1 :(?1835423->real^2)->?1835422->real^2).
 !op2 (op3 :(?1835422->real^2)->?1835424->real^2).
     is_linear_cop (op3 :(?1835422->real^2)->?1835424->real^2)
     ==> cop_mul (op3 :(?1835422->real^2)->?1835424->real^2)
         (cop_add op1 op2) =
         cop_add
         (cop_mul (op3 :(?1835422->real^2)->?1835424->real^2) op1)
         (cop_mul (op3 :(?1835422->real^2)->?1835424->real^2) op2)) /\
(!(op1 :(?1835491->real^2)->?1835490->real^2).
 !op2 (op3 :(?1835490->real^2)->?1835492->real^2).
     is_linear_cop (op3 :(?1835490->real^2)->?1835492->real^2)
     ==> cop_mul (op3 :(?1835490->real^2)->?1835492->real^2)
         (cop_sub op1 op2) =
         cop_sub
         (cop_mul (op3 :(?1835490->real^2)->?1835492->real^2) op1)
         (cop_mul (op3 :(?1835490->real^2)->?1835492->real^2) op2)) [1] by MIZ3_HOL_RULE (CONJS
  [COP_ADD_MUL_RDISTRIB;
  COP_SUB_MUL_RDISTRIB;
  LINCOP_ADD_MUL_LDISTRIB;
  LINCOP_SUB_MUL_LDISTRIB]);
|miz});;

let LINCOP_CFUN_ZERO = Miz3_inline.prove
  (`!op. is_linear_cop op ==> op cfun_zero = cfun_zero`,
  ("@binding:Functionspaces/cfunspace.ml:1039:4:LINCOP_CFUN_ZERO:0", {miz|!(op:(?1835520->real^2)->?1835521->real^2). (is_linear_cop op ==> op cfun_zero = cfun_zero) by MESON_TAC [is_linear_cop; CFUN_SMUL_LZERO];
|miz}));;

let COP_POW_SMUL = Miz3_inline.prove
  (`!op. is_linear_cop op ==> !n a. (a % op) pow n = (a pow n) % (op pow n)`,
  ("@binding:Functionspaces/cfunspace.ml:1043:4:COP_POW_SMUL:0", {miz|!(op:(?1835566->real^2)->?1835566->real^2). (is_linear_cop op
==> (forall n a. a % op pow n = (a pow n) % (op pow n)))
proof
  now [first]
    let a be real^2;
    let op be (?1835566->real^2)->?1835566->real^2;
    assume forall x y.
        op (x + y) = op x + op y /\ (forall a. op (a % x) = a % op x) [hyp];
    thus a % op pow 0 = (a pow 0) % (op pow 0)
    proof
      forall (x :?1835566->real^2).
          (x :?1835566->real^2) = Cx (&1) % (x :?1835566->real^2) [sufficient2] by CFUN_ARITH_TAC, hyp;
    qed by ASM_REWRITE_TAC [COP_TO_CFUN; complex_pow], hyp, sufficient2;
  end;
  now [second]
    let a be real^2;
    let op be (?1835566->real^2)->?1835566->real^2;
    let n be num;
    assume forall x y.
        op (x + y) = op x + op y /\ (forall a. op (a % x) = a % op x) [hyp2];
    assume forall a. a % op pow n = (a pow n) % (op pow n) [hyp3];
    thus a % op pow SUC n = (a pow SUC n) % (op pow SUC n) by (ASM_REWRITE_TAC [COP_TO_CFUN; complex_pow] THEN CFUN_ARITH_TAC), hyp2, hyp3;
  end;
  forall (op :(?1835566->real^2)->?1835566->real^2).
      (forall x y.
           (op :(?1835566->real^2)->?1835566->real^2) (x + y) =
           (op :(?1835566->real^2)->?1835566->real^2) x +
           (op :(?1835566->real^2)->?1835566->real^2) y /\
           (forall a.
                (op :(?1835566->real^2)->?1835566->real^2) (a % x) =
                a % (op :(?1835566->real^2)->?1835566->real^2) x))
      ==> (forall n a.
               a % (op :(?1835566->real^2)->?1835566->real^2) pow n =
               (a pow n) %
               ((op :(?1835566->real^2)->?1835566->real^2) pow n)) [sufficient] by REPEAT (orelse_ INDUCT_TAC STRIP_TAC), first, second;
qed by REWRITE_TAC [is_linear_cop], sufficient;
|miz}));;

let COP_POW_SMUL2 = Miz3_inline.prove
  (`!op n a. is_linear_cop op ==>  (a % op) pow n = (a pow n) % (op pow n)`,
  ("@binding:Functionspaces/cfunspace.ml:1048:4:COP_POW_SMUL2:0", {miz|!(op:(?1835618->real^2)->?1835618->real^2) n a. (is_linear_cop op ==> a % op pow n = (a pow n) % (op pow n)) by MESON_TAC [COP_POW_SMUL];
|miz}));;


(* Congruence properties *)

let ADD_LINCOP = Miz3_inline.prove
  (`!op1 op2.
    is_linear_cop op1 /\ is_linear_cop op2 ==> is_linear_cop (op1 + op2)`,
  ("@binding:Functionspaces/cfunspace.ml:1055:4:ADD_LINCOP:0", {miz|!(op1:(?1835651->real^2)->?1835652->real^2) op2. (is_linear_cop op1 /\ is_linear_cop op2 ==> is_linear_cop (op1 + op2))
proof
  now [first]
    let x y be ?1835651->real^2;
    let op1 op2 be (?1835651->real^2)->?1835652->real^2;
    assume forall x y.
        op1 (x + y) = op1 x + op1 y /\ (forall a. op1 (a % x) = a % op1 x) [hyp];
    assume forall x y.
        op2 (x + y) = op2 x + op2 y /\ (forall a. op2 (a % x) = a % op2 x) [hyp2];
    thus (op1 x + op1 y) + op2 x + op2 y = (op1 x + op2 x) + op1 y + op2 y by COP_ARITH_TAC, hyp, hyp2;
  end;
  now [second]
    let a be real^2;
    let op1 op2 be (?1835651->real^2)->?1835652->real^2;
    let x be ?1835651->real^2;
    assume forall x y.
        op1 (x + y) = op1 x + op1 y /\ (forall a. op1 (a % x) = a % op1 x) [hyp3];
    assume forall x y.
        op2 (x + y) = op2 x + op2 y /\ (forall a. op2 (a % x) = a % op2 x) [hyp4];
    thus a % op1 x + a % op2 x = a % (op1 x + op2 x) by COP_ARITH_TAC, hyp3, hyp4;
  end;
  forall (op1 :(?1835651->real^2)->?1835652->real^2) op2.
      (forall x y.
           (op1 :(?1835651->real^2)->?1835652->real^2) (x + y) =
           (op1 :(?1835651->real^2)->?1835652->real^2) x +
           (op1 :(?1835651->real^2)->?1835652->real^2) y /\
           (forall a.
                (op1 :(?1835651->real^2)->?1835652->real^2) (a % x) =
                a % (op1 :(?1835651->real^2)->?1835652->real^2) x)) /\
      (forall x y.
           op2 (x + y) = op2 x + op2 y /\
           (forall a. op2 (a % x) = a % op2 x))
      ==> (forall x y.
               ((op1 :(?1835651->real^2)->?1835652->real^2) x +
                (op1 :(?1835651->real^2)->?1835652->real^2) y) +
               op2 x +
               op2 y =
               ((op1 :(?1835651->real^2)->?1835652->real^2) x + op2 x) +
               (op1 :(?1835651->real^2)->?1835652->real^2) y +
               op2 y /\
               (forall a.
                    a % (op1 :(?1835651->real^2)->?1835652->real^2) x +
                    a % op2 x =
                    a %
                    ((op1 :(?1835651->real^2)->?1835652->real^2) x +
                     op2 x))) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by SIMP_TAC [is_linear_cop; COP_TO_CFUN], sufficient;
|miz}));;

let SUB_LINCOP = Miz3_inline.prove
  (`!op1 op2.
    is_linear_cop op1 /\ is_linear_cop op2 ==> is_linear_cop (op1 - op2)`,
  ("@binding:Functionspaces/cfunspace.ml:1061:4:SUB_LINCOP:0", {miz|!(op1:(?1835680->real^2)->?1835681->real^2) op2. (is_linear_cop op1 /\ is_linear_cop op2 ==> is_linear_cop (op1 - op2))
proof
  now [first]
    let x y be ?1835680->real^2;
    let op1 op2 be (?1835680->real^2)->?1835681->real^2;
    assume forall x y.
        op1 (x + y) = op1 x + op1 y /\ (forall a. op1 (a % x) = a % op1 x) [hyp];
    assume forall x y.
        op2 (x + y) = op2 x + op2 y /\ (forall a. op2 (a % x) = a % op2 x) [hyp2];
    thus (op1 x + op1 y) - (op2 x + op2 y) = op1 x - op2 x + op1 y - op2 y by COP_ARITH_TAC, hyp, hyp2;
  end;
  now [second]
    let a be real^2;
    let op1 op2 be (?1835680->real^2)->?1835681->real^2;
    let x be ?1835680->real^2;
    assume forall x y.
        op1 (x + y) = op1 x + op1 y /\ (forall a. op1 (a % x) = a % op1 x) [hyp3];
    assume forall x y.
        op2 (x + y) = op2 x + op2 y /\ (forall a. op2 (a % x) = a % op2 x) [hyp4];
    thus a % op1 x - a % op2 x = a % (op1 x - op2 x) by COP_ARITH_TAC, hyp3, hyp4;
  end;
  forall (op1 :(?1835680->real^2)->?1835681->real^2) op2.
      (forall x y.
           (op1 :(?1835680->real^2)->?1835681->real^2) (x + y) =
           (op1 :(?1835680->real^2)->?1835681->real^2) x +
           (op1 :(?1835680->real^2)->?1835681->real^2) y /\
           (forall a.
                (op1 :(?1835680->real^2)->?1835681->real^2) (a % x) =
                a % (op1 :(?1835680->real^2)->?1835681->real^2) x)) /\
      (forall x y.
           op2 (x + y) = op2 x + op2 y /\
           (forall a. op2 (a % x) = a % op2 x))
      ==> (forall x y.
               ((op1 :(?1835680->real^2)->?1835681->real^2) x +
                (op1 :(?1835680->real^2)->?1835681->real^2) y) -
               (op2 x + op2 y) =
               (op1 :(?1835680->real^2)->?1835681->real^2) x - op2 x +
               (op1 :(?1835680->real^2)->?1835681->real^2) y - op2 y /\
               (forall a.
                    a % (op1 :(?1835680->real^2)->?1835681->real^2) x -
                    a % op2 x =
                    a %
                    ((op1 :(?1835680->real^2)->?1835681->real^2) x -
                     op2 x))) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by SIMP_TAC [is_linear_cop; COP_TO_CFUN], sufficient;
|miz}));;

let SMUL_LINCOP = Miz3_inline.prove
  (`!a op. is_linear_cop op ==> is_linear_cop (a % op)`,
  ("@binding:Functionspaces/cfunspace.ml:1067:4:SMUL_LINCOP:0", {miz|!a (op:(?1835705->real^2)->?1835706->real^2). (is_linear_cop op ==> is_linear_cop (a % op))
proof
  now [first]
    let x y be ?1835705->real^2;
    let a be real^2;
    let op be (?1835705->real^2)->?1835706->real^2;
    assume forall x y.
        op (x + y) = op x + op y /\ (forall a. op (a % x) = a % op x) [hyp];
    thus a % (op x + op y) = a % op x + a % op y by COP_ARITH_TAC, hyp;
  end;
  now [second]
    let a' a be real^2;
    let op be (?1835705->real^2)->?1835706->real^2;
    let x be ?1835705->real^2;
    assume forall x y.
        op (x + y) = op x + op y /\ (forall a. op (a % x) = a % op x) [hyp2];
    thus a % (a' % op x) = a' % (a % op x) by COP_ARITH_TAC, hyp2;
  end;
  forall a (op :(?1835705->real^2)->?1835706->real^2).
      (forall x y.
           (op :(?1835705->real^2)->?1835706->real^2) (x + y) =
           (op :(?1835705->real^2)->?1835706->real^2) x +
           (op :(?1835705->real^2)->?1835706->real^2) y /\
           (forall a.
                (op :(?1835705->real^2)->?1835706->real^2) (a % x) =
                a % (op :(?1835705->real^2)->?1835706->real^2) x))
      ==> (forall x y.
               a %
               ((op :(?1835705->real^2)->?1835706->real^2) x +
                (op :(?1835705->real^2)->?1835706->real^2) y) =
               a % (op :(?1835705->real^2)->?1835706->real^2) x +
               a % (op :(?1835705->real^2)->?1835706->real^2) y /\
               (forall a'.
                    a %
                    (a' % (op :(?1835705->real^2)->?1835706->real^2) x) =
                    a' %
                    (a % (op :(?1835705->real^2)->?1835706->real^2) x))) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by SIMP_TAC [is_linear_cop; COP_TO_CFUN], sufficient;
|miz}));;

let MUL_LINCOP = Miz3_inline.prove
  (`!op1 op2.
    is_linear_cop op1 /\ is_linear_cop op2 ==> is_linear_cop (op1 ** op2)`,
  ("@binding:Functionspaces/cfunspace.ml:1072:4:MUL_LINCOP:0", {miz|!(op1:(?1835736->real^2)->?1835738->real^2) (op2:(?1835737->real^2)->?1835736->real^2). (is_linear_cop op1 /\ is_linear_cop op2 ==> is_linear_cop (op1 ** op2)) by SIMP_TAC [is_linear_cop; COP_TO_CFUN];
|miz}));;

let ARITH_LINCOP_CLAUSES = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1078:4:ARITH_LINCOP_CLAUSES:0" {miz|(!(op1 :(?1835651->real^2)->?1835652->real^2).
 !op2.
     is_linear_cop op1 /\ is_linear_cop op2
     ==> is_linear_cop (cop_add op1 op2)) /\
(!(op1 :(?1835680->real^2)->?1835681->real^2).
 !op2.
     is_linear_cop op1 /\ is_linear_cop op2
     ==> is_linear_cop (cop_sub op1 op2)) /\
(!a (op :(?1835705->real^2)->?1835706->real^2).
     is_linear_cop (op :(?1835705->real^2)->?1835706->real^2)
     ==> is_linear_cop
         (cop_smul a (op :(?1835705->real^2)->?1835706->real^2))) /\
(!(op1 :(?1835736->real^2)->?1835738->real^2).
 (!(op2 :(?1835737->real^2)->?1835736->real^2).
  is_linear_cop op1 /\ is_linear_cop op2
  ==> is_linear_cop (cop_mul op1 op2))) [1] by MIZ3_HOL_RULE (CONJS [ADD_LINCOP; SUB_LINCOP; SMUL_LINCOP; MUL_LINCOP]);
|miz});;

let linearity_thms = ref [];;
let add_linearity_thm thm =
  let thm = GIMP_IMP thm in
  linearity_thms := thm :: !linearity_thms;
  let eta_thm = SIMP_RULE[ETA_AX] thm in
  if (not (equals_thm thm eta_thm))
  then linearity_thms := eta_thm :: !linearity_thms;;
let add_linearity_thms = List.iter add_linearity_thm;;

add_linearity_thms [ADD_LINCOP;SUB_LINCOP;SMUL_LINCOP;MUL_LINCOP;
  REWRITE_RULE[cop_smul] SMUL_LINCOP];;

let I_LINCOP = Miz3_inline.prove
  (`is_linear_cop I`,
  ("@binding:Functionspaces/cfunspace.ml:1093:4:I_LINCOP:0", {miz|(is_linear_cop :((?1835745->real^2)->?1835745->real^2)->bool) I by REWRITE_TAC [is_linear_cop; I_DEF];
|miz}));;

let COP_POW_SCALAR = Miz3_inline.prove
(`!a n. (\x. a % x) pow n = (\x. (a pow n) % x)`,
 ("@binding:Functionspaces/cfunspace.ml:1097:4:COP_POW_SCALAR:0", {miz|!a n. ((\(x :?1835811->real^2). a % (x :?1835811->real^2)) pow n =
(\(x :?1835811->real^2). (a pow n) % (x :?1835811->real^2))) by SIMP_TAC
  [COP_ARITH `(\x. a % x)  = a % I`;
  COP_POW_SMUL;
  I_LINCOP;
  COP_POW_I];
|miz}));;

add_linearity_thms [I_LINCOP;REWRITE_RULE[I_DEF] I_LINCOP];;

let ZERO_LINCOP = Miz3_inline.prove
  (`is_linear_cop cop_zero`,
  ("@binding:Functionspaces/cfunspace.ml:1103:4:ZERO_LINCOP:0", {miz|(is_linear_cop :((?1835825->real^2)->?1835826->real^2)->bool) cop_zero by (REWRITE_TAC [is_linear_cop; COP_ZERO_THM] THEN COP_ARITH_TAC);
|miz}));;

add_linearity_thms [ZERO_LINCOP];;

let SCALAR_LINCOP = Miz3_inline.prove
  (`!a. is_linear_cop \x. a % x`,
  ("@binding:Functionspaces/cfunspace.ml:1109:4:SCALAR_LINCOP:0", {miz|!a. (is_linear_cop (\(x :?1835843->real^2). a % (x :?1835843->real^2))) by (REWRITE_TAC [is_linear_cop] THEN CFUN_ARITH_TAC);
|miz}));;

let POW_LINCOP = Miz3_inline.prove
  (`!op. is_linear_cop op ==> !n. is_linear_cop (op pow n)`,
  ("@binding:Functionspaces/cfunspace.ml:1113:4:POW_LINCOP:0", {miz|!(op:(?1835867->real^2)->?1835867->real^2). (is_linear_cop op ==> (forall n. is_linear_cop (op pow n)))
proof
  now [first]
    let op be (?1835867->real^2)->?1835867->real^2;
    thus is_linear_cop (op pow 0) by ASM_SIMP_TAC [cop_pow; I_LINCOP; MUL_LINCOP];
  end;
  now [second]
    let op be (?1835867->real^2)->?1835867->real^2;
    let n be num;
    assume is_linear_cop op [hyp2];
    assume is_linear_cop (op pow n) [hyp3];
    thus is_linear_cop (op pow SUC n) by ASM_SIMP_TAC [cop_pow; I_LINCOP; MUL_LINCOP], hyp2, hyp3;
  end;
qed by REPEAT (orelse_ INDUCT_TAC STRIP_TAC), first, second;
|miz}));;

add_linearity_thms [SCALAR_LINCOP;POW_LINCOP];;

let LINEARITY_TAC g =
  let MATCH_MP_TAC x y = MATCH_MP_TAC x y in
  let TRY_LINEARITY_THM = ASM (MAP_FIRST (fun x ->
    MATCH_ACCEPT_TAC x ORELSE MATCH_MP_TAC x)) !linearity_thms in
  let LOOP = TRY_LINEARITY_THM ORELSE (SIMP_TAC[ETA_AX] THEN TRY_LINEARITY_THM)
    ORELSE (ASM_SIMP_TAC[] THEN NO_TAC) in
  (REPEAT STRIP_TAC THEN CHANGED_TAC (REPEAT (LOOP THEN REPEAT CONJ_TAC))) g;;

let is_set_linear_cop = new_definition
  `is_set_linear_cop s (op:cop) <=>
    !x y. x IN s /\ y IN s ==> op (x + y) = op x + op y /\
                !a. op (a % x) = a % (op x)`;;

let LINCOP_SLINCOP = Miz3_inline.prove
 (`!s op. is_linear_cop op ==> is_set_linear_cop s op`,
  ("@binding:Functionspaces/cfunspace.ml:1133:4:LINCOP_SLINCOP:0", {miz|!s (op:(?1835959->real^2)->?1835960->real^2). (is_linear_cop op ==> is_set_linear_cop s op) by SIMP_TAC [is_linear_cop; is_set_linear_cop];
|miz}));;

let SLINCOP_SMUL = Miz3_inline.prove(`!a x op s. x IN s /\
 is_set_linear_cop s op ==> op (a % x) = a % op x`,
  ("@binding:Functionspaces/cfunspace.ml:1137:4:SLINCOP_SMUL:0", {miz|!a x (op:(?1836008->real^2)->?1836011->real^2) s. (x IN s /\ is_set_linear_cop s op ==> op (a % x) = a % op x) by MESON_TAC [is_set_linear_cop];
|miz}));;

let SLINCOP_ADD = Miz3_inline.prove
  (`!x y op s. is_set_linear_cop s op /\ x IN s /\ y IN s
   ==> op (x + y) = op x + op y`,
  ("@binding:Functionspaces/cfunspace.ml:1141:4:SLINCOP_ADD:0", {miz|!x y (op:(?1836065->real^2)->?1836068->real^2) s. (is_set_linear_cop s op /\ x IN s /\ y IN s ==> op (x + y) = op x + op y) by SIMP_TAC [is_set_linear_cop];
|miz}));;

let SLINCOP_SUB = Miz3_inline.prove
  (`!x y op s.  is_cfun_subspace s /\ is_set_linear_cop s op /\
  x IN s /\ y IN s
   ==> op (x - y) = op x - op y`,
  ("@binding:Functionspaces/cfunspace.ml:1146:4:SLINCOP_SUB:0", {miz|!(x:?1836126->real^2) (y:?1836126->real^2) (op:(?1836126->real^2)->?1836129->real^2) 
    (s:(?1836126->real^2)->bool).
    (is_cfun_subspace:((?1836126->real^2)->bool)->bool)
    (s:(?1836126->real^2)->bool) /\
    (is_set_linear_cop:((?1836126->real^2)->bool)->((?1836126->real^2)->?1836129->real^2)->bool)
    (s:(?1836126->real^2)->bool)
    (op:(?1836126->real^2)->?1836129->real^2) /\
    (x:?1836126->real^2) IN (s:(?1836126->real^2)->bool) /\
    (y:?1836126->real^2) IN (s:(?1836126->real^2)->bool)
    ==> (op:(?1836126->real^2)->?1836129->real^2)
        ((cfun_sub:(?1836126->real^2)->(?1836126->real^2)->?1836126->real^2)
         (x:?1836126->real^2)
        (y:?1836126->real^2)) =
        (cfun_sub:(?1836129->real^2)->(?1836129->real^2)->?1836129->real^2)
        ((op:(?1836126->real^2)->?1836129->real^2)
        (x:?1836126->real^2))
        ((op:(?1836126->real^2)->?1836129->real^2)
        (y:?1836126->real^2)) [1] by MESON_TAC
  [SLINCOP_SMUL;
  CFUN_SUBSPACE_SMUL;
  SLINCOP_ADD;
  CFUN_SUB_NEG;
  GSYM CFUN_SMUL_LID_NEG];
|miz}));;

let SLINCOP_CFUN_ZERO = Miz3_inline.prove
  (`!op s. is_set_linear_cop s op /\ is_cfun_subspace s ==>
    op cfun_zero = cfun_zero`,
  ("@binding:Functionspaces/cfunspace.ml:1153:4:SLINCOP_CFUN_ZERO:0", {miz|!(op:(?1836161->real^2)->?1836162->real^2) s. (is_set_linear_cop s op /\ is_cfun_subspace s
==> op cfun_zero = cfun_zero) by (ONCE_REWRITE_TAC [GSYM (Pa.SPEC "cfun_zero" CFUN_SMUL_LZERO)] THEN MESON_TAC [SLINCOP_SMUL; CFUN_SMUL_LZERO; CFUN_SUBSPACE_ZERO]);
|miz}));;



(* ------------------------------------------------------------------------- *)
(* DUAL SPACE                                                                *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("cfun_dual",`:cfun->complex`);;
new_type_abbrev("cfun_dualB",`:cfunB->complex`);;

(* Note that all the above operations still apply on the dual space since
 * `:cfun_dual` is an instance of `cfun` itself.
 *)

let cfun_dual = new_definition
  `cfun_dual (spc:cfun->bool) =
    { f:cfun->complex | is_linear_cop (cfun_of_complex o f) }`;;

(*
 *let cfun_topological_dual = new_definition
 *  `cfun_topological_dual spc =
 *    { f | f IN cfun_dual spc /\ !x. f continuous (within (:cfun)) }`;;
 *)

let cop_transpose = new_definition
  `cop_transpose (f:cop) :cfun_dual->cfun_dualB = \phi. phi o f`;;


(* ------------------------------------------------------------------------- *)
(* FREQUENTLY USED OPERATORS                                                 *)
(* ------------------------------------------------------------------------- *)

let commutator = new_definition
  `commutator (op1:cfun->cfun) op2 = op1 ** op2 - op2 ** op1`;;

make_overloadable "com" `:A->A->A`;;
parse_as_infix("com",(24,"left"));;
overload_interface("com",`commutator:cops->cops->cops`);;

let COMMUTATOR_NEG = Miz3_inline.prove
  (`!op1 op2. commutator op1 op2 = -- commutator op2 op1`,
  ("@binding:Functionspaces/cfunspace.ml:1197:4:COMMUTATOR_NEG:0", {miz|!(op1:(?1836258->real^2)->?1836258->real^2) op2. (op1 com op2 = --(op2 com op1)) by (REWRITE_TAC [commutator] THEN COP_ARITH_TAC);
|miz}));;


let COMMUTATOR_COMPOSIT = Miz3_inline.prove
 (`!op1 op2 a b c d. is_linear_cop op1 /\ is_linear_cop op2 ==>
  commutator (a%op1+b%op2) (c%op1+d%op2) =
   (a*d)% commutator op1 op2 - (b*c)% commutator op1 op2`,
   ("@binding:Functionspaces/cfunspace.ml:1202:4:COMMUTATOR_COMPOSIT:0", {miz|!(op1:(?1836364->real^2)->?1836364->real^2) op2 a b c d. (is_linear_cop op1 /\ is_linear_cop op2
==> (a % op1 + b % op2) com (c % op1 + d % op2) =
    (a * d) % (op1 com op2) - (b * c) % (op1 com op2)) by (SIMP_TAC
  [commutator;
  LINCOP_MUL_DISTRIB_CLAUSES;
  LINCOP_SMUL_CLAUSES;
  COP_SMUL_ASSOC;
  COP_SUB_RADD] THEN COP_ARITH_TAC);
|miz}));;

let COMMUTATOR_SMUL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1209:4:COMMUTATOR_SMUL:0" {miz|!(a:real^2) (d:real^2) (op1:(?1836364->real^2)->?1836364->real^2) (op2:(?1836364->real^2)->?1836364->real^2).
    (is_linear_cop:((?1836364->real^2)->?1836364->real^2)->bool)
    (op1:(?1836364->real^2)->?1836364->real^2) /\
    (is_linear_cop:((?1836364->real^2)->?1836364->real^2)->bool)
    (op2:(?1836364->real^2)->?1836364->real^2)
    ==> (commutator:((?1836364->real^2)->?1836364->real^2)->((?1836364->real^2)->?1836364->real^2)->(?1836364->real^2)->?1836364->real^2)
        ((cop_smul:real^2->((?1836364->real^2)->?1836364->real^2)->(?1836364->real^2)->?1836364->real^2)
         (a:real^2)
        (op1:(?1836364->real^2)->?1836364->real^2))
        ((cop_smul:real^2->((?1836364->real^2)->?1836364->real^2)->(?1836364->real^2)->?1836364->real^2)
         (d:real^2)
        (op2:(?1836364->real^2)->?1836364->real^2)) =
        (cop_smul:real^2->((?1836364->real^2)->?1836364->real^2)->(?1836364->real^2)->?1836364->real^2)
        ((complex_mul:real^2->real^2->real^2) (a:real^2) (d:real^2))
        ((commutator:((?1836364->real^2)->?1836364->real^2)->((?1836364->real^2)->?1836364->real^2)->(?1836364->real^2)->?1836364->real^2)
         (op1:(?1836364->real^2)->?1836364->real^2)
        (op2:(?1836364->real^2)->?1836364->real^2)) [1] by MIZ3_HOL_RULE (GEN_ALL
  (REWRITE_RULE
     [COP_SMUL_LZERO;
     COMPLEX_MUL_LZERO;
     COP_SUB_RZERO;
     COP_ADD_RID;
     COP_ADD_LID]
     (SPEC_V ("b", "Cx(&0)") (SPEC_V ("c", "Cx(&0)") COMMUTATOR_COMPOSIT))));
|miz});;

let COMMUTATOR_ZERO_SYM = Miz3_inline.prove
  (`!op1 op2. commutator op1 op2 = cop_zero <=> commutator op2 op1 = cop_zero`,
  ("@binding:Functionspaces/cfunspace.ml:1214:4:COMMUTATOR_ZERO_SYM:0", {miz|!(op1:(?1836417->real^2)->?1836417->real^2) op2. (op1 com op2 = cop_zero <=> op2 com op1 = cop_zero) by (REWRITE_TAC [commutator; COP_EQ_LSUB; COP_ADD_LID] THEN MESON_TAC []);
|miz}));;

let COMMUTATOR_SCALAR = Miz3_inline.prove
  (`!op a. is_linear_cop op ==>
  commutator op (\x. a%x) = cop_zero`,
  ("@binding:Functionspaces/cfunspace.ml:1218:4:COMMUTATOR_SCALAR:0", {miz|!(op:(?1836448->real^2)->?1836448->real^2) a. (is_linear_cop op ==> op com (\x. a % x) = cop_zero) by (SIMP_TAC [commutator; COP_SUB_ABS; COP_MUL; LINCOP_SMUL] THEN COP_ARITH_TAC);
|miz}));;

let COMMUTATOR_SCALAR_OP = Miz3_inline.prove
  (`!op a. is_linear_cop op ==>
  commutator op (a%op) = cop_zero`,
  ("@binding:Functionspaces/cfunspace.ml:1223:4:COMMUTATOR_SCALAR_OP:0", {miz|!(op:(?1836479->real^2)->?1836479->real^2) a. (is_linear_cop op ==> op com a % op = cop_zero) by (SIMP_TAC [commutator; LINCOP_MUL_RSMUL] THEN COP_ARITH_TAC);
|miz}));;

let COMMUTATOR_ZERO = Miz3_inline.prove
  (`!op. is_linear_cop op ==>
  commutator op cop_zero = cop_zero`,
  ("@binding:Functionspaces/cfunspace.ml:1228:4:COMMUTATOR_ZERO:0", {miz|!(op:(?1836501->real^2)->?1836501->real^2). (is_linear_cop op ==> op com cop_zero = cop_zero)
proof
  now [sufficient]
    let x be ?1836501->real^2;
    thus forall op.
        is_linear_cop op
        ==> (\x. Cx (&0) % op x - Cx (&0) % x) = (\y. Cx (&0) % x) by COP_ARITH_TAC;
  end;
qed by SIMP_TAC
  [cop_zero;
  K_DEF;
  GSYM CFUN_SMUL_LZERO;
  commutator;
  COP_SUB_ABS;
  COP_MUL;
  LINCOP_SMUL], sufficient;
|miz}));;

let LINCOP_COMMUTATOR = Miz3_inline.prove
  (`!op1 op2. is_linear_cop op1 /\ is_linear_cop op2
    ==> is_linear_cop (commutator op1 op2)`,
  ("@binding:Functionspaces/cfunspace.ml:1234:4:LINCOP_COMMUTATOR:0", {miz|!(op1:(?1836520->real^2)->?1836520->real^2) op2. (is_linear_cop op1 /\ is_linear_cop op2 ==> is_linear_cop (op1 com op2))
proof
  forall (op1 :(?1836520->real^2)->?1836520->real^2) op2.
      is_linear_cop (op1 :(?1836520->real^2)->?1836520->real^2) /\
      is_linear_cop op2
      ==> is_linear_cop
          ((op1 :(?1836520->real^2)->?1836520->real^2) ** op2 -
           op2 ** (op1 :(?1836520->real^2)->?1836520->real^2)) [sufficient]
  proof
    let op1 op2 be (?1836520->real^2)->?1836520->real^2;
    assume is_linear_cop op1 /\ is_linear_cop op2 [hyp];
  qed by LINEARITY_TAC, hyp;
qed by REWRITE_TAC [commutator], sufficient;
|miz}));;

add_linearity_thm LINCOP_COMMUTATOR;;

let expectation = new_definition
  `expectation (inprod:inprod) f op = inprod f (op f)`;;

let deviation = new_definition
  `deviation (inprod:inprod) f op = op - (\x. expectation inprod f op % x)`;;

let DEVIATION_ALT = Miz3_inline.prove
  (`!inprod f op. deviation inprod f op = op - expectation inprod f op % I`,
  ("@binding:Functionspaces/cfunspace.ml:1247:4:DEVIATION_ALT:0", {miz|!(inprod:(?1836602->real^2)->(?1836602->real^2)->real^2) f op. (deviation inprod f op = op - expectation inprod f op % I) by (REWRITE_TAC [deviation] THEN COP_ARITH_TAC);
|miz}));;

let LINCOP_DEVIATION = Miz3_inline.prove
  (`!inprod state op. is_linear_cop op
    ==> is_linear_cop (deviation inprod state op)`,
    ("@binding:Functionspaces/cfunspace.ml:1251:4:LINCOP_DEVIATION:0", {miz|!(inprod:(?1836624->real^2)->(?1836624->real^2)->real^2) state op. (is_linear_cop op ==> is_linear_cop (deviation inprod state op)) by (REWRITE_TAC [deviation; GSYM COP_SMUL] THEN LINEARITY_TAC);
|miz}));;

add_linearity_thm LINCOP_DEVIATION;;

let variance = new_definition
  `variance  (inprod:inprod) f op =
    expectation inprod f (deviation inprod f op ** deviation inprod f op)`;;

let DEVIATION_COMMUTATOR = Miz3_inline.prove
  (`!inprod op1 op2 state. is_linear_cop op1 /\ is_linear_cop op2
    ==> commutator (deviation inprod state op1) (deviation inprod state op2)
      = commutator op1 op2`,
  ("@binding:Functionspaces/cfunspace.ml:1262:4:DEVIATION_COMMUTATOR:0", {miz|!(inprod:(?1836777->real^2)->(?1836777->real^2)->real^2) op1 op2 state. (is_linear_cop op1 /\ is_linear_cop op2
==> deviation inprod state op1 com deviation inprod state op2 =
    op1 com op2)
proof
  now [branch]
    let inprod be (?1836777->real^2)->(?1836777->real^2)->real^2;
    let state be ?1836777->real^2;
    let op2 op1 be (?1836777->real^2)->?1836777->real^2;
    assume is_linear_cop op1 [hyp];
    assume is_linear_cop op2 [hyp2];
    thus (op1 - expectation inprod state op1 % I) ** op2 -
    (op1 - expectation inprod state op1 % I) **
    expectation inprod state op2 % I -
    ((op2 - expectation inprod state op2 % I) ** op1 -
     (op2 - expectation inprod state op2 % I) **
     expectation inprod state op1 % I) =
    op1 ** op2 - op2 ** op1
    proof
      op1 ** op2 -
      expectation inprod state op1 % op2 -
      (expectation inprod state op2 % op1 -
       expectation inprod state op1 % (expectation inprod state op2 % I)) -
      (op2 ** op1 -
       expectation inprod state op2 % op1 -
       (expectation inprod state op1 % op2 -
        expectation inprod state op1 % (expectation inprod state op2 % I))) =
      op1 ** op2 - op2 ** op1 [sufficient3] by COP_ARITH_TAC, hyp, hyp2;
    qed by ASM_SIMP_TAC
      [LINCOP_MUL_DISTRIB_CLAUSES;
      COP_MUL_LSMUL;
      COP_I_ID;
      LINCOP_MUL_RMUL;
      MESON [COP_SMUL_SYM]
        `f (a % (b % op)) (b % (a % op)) = f (a % (b % op)) (a % (b % op))`], hyp, hyp2, sufficient3;
  end;
  now [branch2]
    let op1 op2 be (?1836777->real^2)->?1836777->real^2;
    let inprod be (?1836777->real^2)->(?1836777->real^2)->real^2;
    let state be ?1836777->real^2;
    assume is_linear_cop op1 [hyp3];
    assume is_linear_cop op2 [hyp4];
    thus is_linear_cop (op2 - expectation inprod state op2 % I) by TRY LINEARITY_TAC, hyp3, hyp4;
  end;
  now [branch3]
    let op2 op1 be (?1836777->real^2)->?1836777->real^2;
    let inprod be (?1836777->real^2)->(?1836777->real^2)->real^2;
    let state be ?1836777->real^2;
    assume is_linear_cop op1 [hyp5];
    assume is_linear_cop op2 [hyp6];
    thus is_linear_cop (op1 - expectation inprod state op1 % I) by TRY LINEARITY_TAC, hyp5, hyp6;
  end;
  forall inprod (op1 :(?1836777->real^2)->?1836777->real^2) op2 state.
      is_linear_cop (op1 :(?1836777->real^2)->?1836777->real^2) /\
      is_linear_cop op2
      ==> (((op1 :(?1836777->real^2)->?1836777->real^2) -
            expectation inprod state
            (op1 :(?1836777->real^2)->?1836777->real^2) %
            I) **
           op2 -
           ((op1 :(?1836777->real^2)->?1836777->real^2) -
            expectation inprod state
            (op1 :(?1836777->real^2)->?1836777->real^2) %
            I) **
           expectation inprod state op2 % I -
           ((op2 - expectation inprod state op2 % I) **
            (op1 :(?1836777->real^2)->?1836777->real^2) -
            (op2 - expectation inprod state op2 % I) **
            expectation inprod state
            (op1 :(?1836777->real^2)->?1836777->real^2) %
            I) =
           (op1 :(?1836777->real^2)->?1836777->real^2) ** op2 -
           op2 ** (op1 :(?1836777->real^2)->?1836777->real^2) /\
           is_linear_cop (op2 - expectation inprod state op2 % I)) /\
          is_linear_cop
          ((op1 :(?1836777->real^2)->?1836777->real^2) -
           expectation inprod state
           (op1 :(?1836777->real^2)->?1836777->real^2) %
           I) [sufficient2] by REPEAT STRIP_TAC, branch, branch2, branch3;
  forall inprod (op1 :(?1836777->real^2)->?1836777->real^2) op2 state.
      is_linear_cop (op1 :(?1836777->real^2)->?1836777->real^2) /\
      is_linear_cop op2
      ==> ((op1 :(?1836777->real^2)->?1836777->real^2) -
           expectation inprod state
           (op1 :(?1836777->real^2)->?1836777->real^2) %
           I) **
          (op2 - expectation inprod state op2 % I) -
          (op2 - expectation inprod state op2 % I) **
          ((op1 :(?1836777->real^2)->?1836777->real^2) -
           expectation inprod state
           (op1 :(?1836777->real^2)->?1836777->real^2) %
           I) =
          (op1 :(?1836777->real^2)->?1836777->real^2) ** op2 -
          op2 ** (op1 :(?1836777->real^2)->?1836777->real^2) [sufficient] by IMP_REWRITE_TAC [LINCOP_SUB_MUL_LDISTRIB], sufficient2;
qed by SIMP_TAC [DEVIATION_ALT; commutator], sufficient;
|miz}));;

let EXPEC_ZERO_STATE = Miz3_inline.prove
  (`!s inprod op. is_linear_cop op /\ is_inner_space (s,inprod)
    ==> expectation inprod cfun_zero op = Cx(&0)`,
  ("@binding:Functionspaces/cfunspace.ml:1274:4:EXPEC_ZERO_STATE:0", {miz|!(s:(?1836797->real^2)->bool) inprod op. (is_linear_cop op /\ is_inner_space (s,inprod)
==> expectation inprod cfun_zero op = Cx (&0)) by MESON_TAC [expectation; INPROD_ZERO; LINCOP_CFUN_ZERO];
|miz}));;


(* ------------------------------------------------------------------------- *)
(* CLOSURE                                                                   *)
(* ------------------------------------------------------------------------- *)

let is_closed_by = new_definition
  `is_closed_by s f <=> !x. x IN s ==> f x IN s`;;

let IS_CLOSED_BY_THM = Miz3_inline.prove
 (`!x s f. is_closed_by s f /\ x IN s ==> f x IN s`,("@binding:Functionspaces/cfunspace.ml:1287:4:IS_CLOSED_BY_THM:0", {miz|!(x:?1836857) s f. (is_closed_by s f /\ x IN s ==> f x IN s) by SIMP_TAC [is_closed_by];
|miz}));;

let IS_CLOSED_BY_COMPOSE = Miz3_inline.prove
  (`!s f g. is_closed_by s f /\ is_closed_by s g ==> is_closed_by s (f o g)`,
  ("@binding:Functionspaces/cfunspace.ml:1290:4:IS_CLOSED_BY_COMPOSE:0", {miz|!(s:?1836890->bool) f g. (is_closed_by s f /\ is_closed_by s g ==> is_closed_by s (f o g)) by (REWRITE_TAC [is_closed_by; o_DEF] THEN MESON_TAC []);
|miz}));;

let IS_CLOSED_BY_I = Miz3_inline.prove
  (`!s. is_closed_by s I`,
  ("@binding:Functionspaces/cfunspace.ml:1294:4:IS_CLOSED_BY_I:0", {miz|!(s:?1836899->bool). (is_closed_by s I) by REWRITE_TAC [is_closed_by; I_THM];
|miz}));;

let IS_CLOSED_BY_COP_ADD = Miz3_inline.prove
  (`!s op1 op2.
      is_cfun_subspace s /\ is_closed_by s op1 /\ is_closed_by s op2
        ==> is_closed_by s (op1+op2)`,
  ("@binding:Functionspaces/cfunspace.ml:1298:4:IS_CLOSED_BY_COP_ADD:0", {miz|!(s:(?1836934->real^2)->bool) op1 op2. (is_cfun_subspace s /\ is_closed_by s op1 /\ is_closed_by s op2
==> is_closed_by s (op1 + op2)) by (REWRITE_TAC [is_closed_by; COP_TO_CFUN] THEN MESON_TAC [CFUN_SUBSPACE_ADD]);
|miz}));;

let IS_CLOSED_BY_COP_SUB = Miz3_inline.prove
  (`!s op1 op2.
      is_cfun_subspace s /\ is_closed_by s op1 /\ is_closed_by s op2
        ==> is_closed_by s (op1-op2)`,
  ("@binding:Functionspaces/cfunspace.ml:1304:4:IS_CLOSED_BY_COP_SUB:0", {miz|!(s:(?1836971->real^2)->bool) op1 op2. (is_cfun_subspace s /\ is_closed_by s op1 /\ is_closed_by s op2
==> is_closed_by s (op1 - op2)) by (REWRITE_TAC [is_closed_by; COP_TO_CFUN] THEN MESON_TAC [CFUN_SUBSPACE_SUB]);
|miz}));;

let IS_CLOSED_BY_COP_MUL = Miz3_inline.prove
  (`!s op1 op2.
      is_closed_by s op1 /\ is_closed_by s op2 ==> is_closed_by s (op1**op2)`,
  ("@binding:Functionspaces/cfunspace.ml:1310:4:IS_CLOSED_BY_COP_MUL:0", {miz|!(s:(?1837006->real^2)->bool) op1 op2. (is_closed_by s op1 /\ is_closed_by s op2
==> is_closed_by s (op1 ** op2)) by (REWRITE_TAC [is_closed_by; COP_TO_CFUN] THEN MESON_TAC []);
|miz}));;

let IS_CLOSED_SCALAR = Miz3_inline.prove
  (`!s a. is_cfun_subspace s ==> is_closed_by s (a % I)`,
  ("@binding:Functionspaces/cfunspace.ml:1315:4:IS_CLOSED_SCALAR:0", {miz|!(s:(?1837033->real^2)->bool) a. (is_cfun_subspace s ==> is_closed_by s (a % I)) by SIMP_TAC [is_closed_by; is_cfun_subspace; COP_TO_CFUN];
|miz}));;

let IS_CLOSED_INPROD_SCALAR = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1319:4:IS_CLOSED_INPROD_SCALAR:0" {miz|!(s:(?1837066->real^2)->bool) inprod a. (is_inner_space (s,inprod) ==> is_closed_by s (a % I)) by SIMP_TAC [is_closed_by; is_inner_space; IS_CLOSED_SCALAR];
|miz});;

let IS_CLOSED_BY_COP_SMUL = Miz3_inline.prove
  (`!s a op.
      is_cfun_subspace s /\ is_closed_by s op ==> is_closed_by s (a % op)`,
  ("@binding:Functionspaces/cfunspace.ml:1323:4:IS_CLOSED_BY_COP_SMUL:0", {miz|!(s:(?1837099->real^2)->bool) a op. (is_cfun_subspace s /\ is_closed_by s op ==> is_closed_by s (a % op)) by IMP_REWRITE_TAC [is_closed_by; COP_TO_CFUN; CFUN_SUBSPACE_SMUL];
|miz}));;

let IS_CLOSED_BY_COMMUTATOR = Miz3_inline.prove
  (`!s a op.
      is_cfun_subspace s /\ is_closed_by s op1 /\ is_closed_by s op2
        ==> is_closed_by s (commutator op1 op2)`,
  ("@binding:Functionspaces/cfunspace.ml:1328:4:IS_CLOSED_BY_COMMUTATOR:0", {miz|parameter op1 op2 be (?1837134->real^2)->?1837134->real^2;
!s (a:?1837110) (op:?1837114). (is_cfun_subspace s /\ is_closed_by s op1 /\ is_closed_by s op2
==> is_closed_by s (op1 com op2)) by IMP_REWRITE_TAC [commutator; IS_CLOSED_BY_COP_MUL; IS_CLOSED_BY_COP_SUB];
|miz}));;



(* ------------------------------------------------------------------------- *)
(* HERMITIAN                                                                 *)
(* ------------------------------------------------------------------------- *)

let is_hermitian = new_definition
  `is_hermitian ((s,inprod):inner_space) op1 op2 <=>
    is_inner_space (s,inprod) ==>
      is_closed_by s op1 /\ is_closed_by s op2
      /\ is_linear_cop op1 /\ is_linear_cop op2
      /\ !x y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y`;;

let HERM_LINCOP = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1347:4:HERM_LINCOP:0" {miz|!(is:((?1837208->real^2)->bool)#((?1837208->real^2)->(?1837208->real^2)->real^2)) op1 op2. (is_inner_space is /\ is_hermitian is op1 op2
==> is_linear_cop op1 /\ is_linear_cop op2) by SIMP_TAC [FORALL_INNER_SPACE_THM; is_hermitian];
|miz});;

let HERM_LINCOP_L = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1352:4:HERM_LINCOP_L:0" {miz|!(is:((?1837239->real^2)->bool)#((?1837239->real^2)->(?1837239->real^2)->real^2)) op1 op2. (is_inner_space is /\ is_hermitian is op1 op2 ==> is_linear_cop op1) by SIMP_TAC [FORALL_INNER_SPACE_THM; is_hermitian];
|miz});;

let HERM_LINCOP_R = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1356:4:HERM_LINCOP_R:0" {miz|!(is:((?1837265->real^2)->bool)#((?1837265->real^2)->(?1837265->real^2)->real^2)) op1 op2. (is_inner_space is /\ is_hermitian is op1 op2 ==> is_linear_cop op2) by SIMP_TAC [FORALL_INNER_SPACE_THM; is_hermitian];
|miz});;

let HERM_IS_CLOSED_BY_L = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1360:4:HERM_IS_CLOSED_BY_L:0" {miz|!(s:(?1837295->real^2)->bool) inprod op1 op2. (is_inner_space (s,inprod) /\ is_hermitian (s,inprod) op1 op2
==> is_closed_by s op1) by SIMP_TAC [is_hermitian];
|miz});;

let HERM_IS_CLOSED_BY_R = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1364:4:HERM_IS_CLOSED_BY_R:0" {miz|!(s:(?1837333->real^2)->bool) inprod op1 op2. (is_inner_space (s,inprod) /\ is_hermitian (s,inprod) op1 op2
==> is_closed_by s op2) by SIMP_TAC [is_hermitian];
|miz});;


let HERM_ITSELF = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1369:4:HERM_ITSELF:0" {miz|!(s:(?1837371->real^2)->bool) inprod op1 op2 x y. (is_inner_space (s,inprod) /\
is_hermitian (s,inprod) op1 op2 /\
x IN s /\
y IN s
==> inprod x (op1 y) = inprod (op2 x) y) by SIMP_TAC [is_hermitian];
|miz});;

let ADD_HERM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1374:4:ADD_HERM:0" {miz|(!(is :((?1837471->real^2)->bool)#((?1837471->real^2)->(?1837471->real^2)->real^2)).
 !op1 op2 op3 op4.
     is_inner_space is /\
     is_hermitian is op1 op2 /\
     is_hermitian is op3 op4
     ==> is_hermitian is (cop_add op1 op3) (cop_add op2 op4)) [1]
proof
  !op2 op4 op1 op3 inprod (x :?1837471->real^2) s.
      (x :?1837471->real^2) IN s
      ==> is_inner_space (s,inprod)
      ==> (!(x :?1837471->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!(x :?1837471->real^2). x IN s ==> op2 x IN s)
      ==> (!(x :?1837471->real^2). x IN s ==> op1 x IN s)
      ==> (!(x :?1837471->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!(x :?1837471->real^2). x IN s ==> op4 x IN s)
      ==> (!(x :?1837471->real^2). x IN s ==> op3 x IN s)
      ==> cop_add op1 op3 (x :?1837471->real^2) IN s [2]
  proof
    let op2 op4 op1 op3 be (?1837471->real^2)->?1837471->real^2;
    let inprod be (?1837471->real^2)->(?1837471->real^2)->real^2;
    let x be ?1837471->real^2;
    let s be (?1837471->real^2)->bool;
    assume x IN s [3];
    assume is_inner_space (s,inprod) [4];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [5];
    assume is_linear_cop op2 [6];
    assume is_linear_cop op1 [7];
    assume !x. x IN s ==> op2 x IN s [8];
    assume !x. x IN s ==> op1 x IN s [9];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [10];
    assume is_linear_cop op4 [11];
    assume is_linear_cop op3 [12];
    assume !x. x IN s ==> op4 x IN s [13];
    assume !x. x IN s ==> op3 x IN s [14];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (IMP_REWRITE_TAC
  [COP_TO_CFUN;
  CFUN_SUBSPACE_ADD;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_ADD_LDIST;
  INPROD_ADD_RDIST]),14,13,12,11,10,9,8,7,6,5,4,3;
  !op1 op3 op2 op4 inprod (x :?1837471->real^2) s.
      (x :?1837471->real^2) IN s
      ==> is_inner_space (s,inprod)
      ==> (!(x :?1837471->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!(x :?1837471->real^2). x IN s ==> op2 x IN s)
      ==> (!(x :?1837471->real^2). x IN s ==> op1 x IN s)
      ==> (!(x :?1837471->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!(x :?1837471->real^2). x IN s ==> op4 x IN s)
      ==> (!(x :?1837471->real^2). x IN s ==> op3 x IN s)
      ==> cop_add op2 op4 (x :?1837471->real^2) IN s [15]
  proof
    let op1 op3 op2 op4 be (?1837471->real^2)->?1837471->real^2;
    let inprod be (?1837471->real^2)->(?1837471->real^2)->real^2;
    let x be ?1837471->real^2;
    let s be (?1837471->real^2)->bool;
    assume x IN s [16];
    assume is_inner_space (s,inprod) [17];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [18];
    assume is_linear_cop op2 [19];
    assume is_linear_cop op1 [20];
    assume !x. x IN s ==> op2 x IN s [21];
    assume !x. x IN s ==> op1 x IN s [22];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [23];
    assume is_linear_cop op4 [24];
    assume is_linear_cop op3 [25];
    assume !x. x IN s ==> op4 x IN s [26];
    assume !x. x IN s ==> op3 x IN s [27];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (IMP_REWRITE_TAC
  [COP_TO_CFUN;
  CFUN_SUBSPACE_ADD;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_ADD_LDIST;
  INPROD_ADD_RDIST]),27,26,25,24,23,22,21,20,19,18,17,16;
  !op2 op4 op1 op3 inprod (s :(?1837471->real^2)->bool).
      is_inner_space ((s :(?1837471->real^2)->bool),inprod)
      ==> (!x y.
               x IN (s :(?1837471->real^2)->bool) /\
               y IN (s :(?1837471->real^2)->bool)
               ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!x.
               x IN (s :(?1837471->real^2)->bool)
               ==> op2 x IN (s :(?1837471->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837471->real^2)->bool)
               ==> op1 x IN (s :(?1837471->real^2)->bool))
      ==> (!x y.
               x IN (s :(?1837471->real^2)->bool) /\
               y IN (s :(?1837471->real^2)->bool)
               ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!x.
               x IN (s :(?1837471->real^2)->bool)
               ==> op4 x IN (s :(?1837471->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837471->real^2)->bool)
               ==> op3 x IN (s :(?1837471->real^2)->bool))
      ==> is_linear_cop (cop_add op1 op3) [28]
  proof
    let op2 op4 op1 op3 be (?1837471->real^2)->?1837471->real^2;
    let inprod be (?1837471->real^2)->(?1837471->real^2)->real^2;
    let s be (?1837471->real^2)->bool;
    assume is_inner_space (s,inprod) [29];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [30];
    assume is_linear_cop op2 [31];
    assume is_linear_cop op1 [32];
    assume !x. x IN s ==> op2 x IN s [33];
    assume !x. x IN s ==> op1 x IN s [34];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [35];
    assume is_linear_cop op4 [36];
    assume is_linear_cop op3 [37];
    assume !x. x IN s ==> op4 x IN s [38];
    assume !x. x IN s ==> op3 x IN s [39];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY LINEARITY_TAC),39,38,37,36,35,34,33,32,31,30,29;
  !op1 op3 op2 op4 inprod (s :(?1837471->real^2)->bool).
      is_inner_space ((s :(?1837471->real^2)->bool),inprod)
      ==> (!x y.
               x IN (s :(?1837471->real^2)->bool) /\
               y IN (s :(?1837471->real^2)->bool)
               ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!x.
               x IN (s :(?1837471->real^2)->bool)
               ==> op2 x IN (s :(?1837471->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837471->real^2)->bool)
               ==> op1 x IN (s :(?1837471->real^2)->bool))
      ==> (!x y.
               x IN (s :(?1837471->real^2)->bool) /\
               y IN (s :(?1837471->real^2)->bool)
               ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!x.
               x IN (s :(?1837471->real^2)->bool)
               ==> op4 x IN (s :(?1837471->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837471->real^2)->bool)
               ==> op3 x IN (s :(?1837471->real^2)->bool))
      ==> is_linear_cop (cop_add op2 op4) [40]
  proof
    let op1 op3 op2 op4 be (?1837471->real^2)->?1837471->real^2;
    let inprod be (?1837471->real^2)->(?1837471->real^2)->real^2;
    let s be (?1837471->real^2)->bool;
    assume is_inner_space (s,inprod) [41];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [42];
    assume is_linear_cop op2 [43];
    assume is_linear_cop op1 [44];
    assume !x. x IN s ==> op2 x IN s [45];
    assume !x. x IN s ==> op1 x IN s [46];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [47];
    assume is_linear_cop op4 [48];
    assume is_linear_cop op3 [49];
    assume !x. x IN s ==> op4 x IN s [50];
    assume !x. x IN s ==> op3 x IN s [51];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY LINEARITY_TAC),51,50,49,48,47,46,45,44,43,42,41;
  !s op1 op3 op2 op4 inprod x (y :?1837471->real^2).
      (y :?1837471->real^2) IN s
      ==> x IN s
      ==> is_inner_space (s,inprod)
      ==> (!x (y :?1837471->real^2).
               x IN s /\ (y :?1837471->real^2) IN s
               ==> inprod x (op1 (y :?1837471->real^2)) =
                   inprod (op2 x) (y :?1837471->real^2))
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!x. x IN s ==> op2 x IN s)
      ==> (!x. x IN s ==> op1 x IN s)
      ==> (!x (y :?1837471->real^2).
               x IN s /\ (y :?1837471->real^2) IN s
               ==> inprod x (op3 (y :?1837471->real^2)) =
                   inprod (op4 x) (y :?1837471->real^2))
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!x. x IN s ==> op4 x IN s)
      ==> (!x. x IN s ==> op3 x IN s)
      ==> inprod x (cop_add op1 op3 (y :?1837471->real^2)) =
          inprod (cop_add op2 op4 x) (y :?1837471->real^2) [52]
  proof
    let s be (?1837471->real^2)->bool;
    let op1 op3 op2 op4 be (?1837471->real^2)->?1837471->real^2;
    let inprod be (?1837471->real^2)->(?1837471->real^2)->real^2;
    let x y be ?1837471->real^2;
    assume y IN s [53];
    assume x IN s [54];
    assume is_inner_space (s,inprod) [55];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [56];
    assume is_linear_cop op2 [57];
    assume is_linear_cop op1 [58];
    assume !x. x IN s ==> op2 x IN s [59];
    assume !x. x IN s ==> op1 x IN s [60];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [61];
    assume is_linear_cop op4 [62];
    assume is_linear_cop op3 [63];
    assume !x. x IN s ==> op4 x IN s [64];
    assume !x. x IN s ==> op3 x IN s [65];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (IMP_REWRITE_TAC
  [COP_TO_CFUN;
  CFUN_SUBSPACE_ADD;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_ADD_LDIST;
  INPROD_ADD_RDIST]),65,64,63,62,61,60,59,58,57,56,55,54,53;
  !s inprod op1 op2 op3 op4.
      (!(x :?1837471->real^2). x IN s ==> op3 x IN s) /\
      (!(x :?1837471->real^2). x IN s ==> op4 x IN s) /\
      is_linear_cop op3 /\
      is_linear_cop op4 /\
      (!(x :?1837471->real^2).
       !y. x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y) /\
      (!(x :?1837471->real^2). x IN s ==> op1 x IN s) /\
      (!(x :?1837471->real^2). x IN s ==> op2 x IN s) /\
      is_linear_cop op1 /\
      is_linear_cop op2 /\
      (!(x :?1837471->real^2).
       !y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y) /\
      is_inner_space (s,inprod)
      ==> is_inner_space (s,inprod)
      ==> (!(x :?1837471->real^2). x IN s ==> cop_add op1 op3 x IN s) /\
          (!(x :?1837471->real^2). x IN s ==> cop_add op2 op4 x IN s) /\
          is_linear_cop (cop_add op1 op3) /\
          is_linear_cop (cop_add op2 op4) /\
          (!(x :?1837471->real^2).
           !y.
               x IN s /\ y IN s
               ==> inprod x (cop_add op1 op3 y) =
                   inprod (cop_add op2 op4 x) y) [66]
    by MIZ3_HOL_BRANCHES [] 5 (REPEAT STRIP_TAC),2,15,28,40,52;
  (!(s :(?1837471->real^2)->bool).
   !inprod op1 op2 op3 op4.
       is_inner_space (s,inprod) /\
       (is_inner_space (s,inprod)
        ==> (!x. x IN s ==> op1 x IN s) /\
            (!x. x IN s ==> op2 x IN s) /\
            is_linear_cop op1 /\
            is_linear_cop op2 /\
            (!x y.
                 x IN s /\ y IN s
                 ==> inprod x (op1 y) = inprod (op2 x) y)) /\
       (is_inner_space (s,inprod)
        ==> (!x. x IN s ==> op3 x IN s) /\
            (!x. x IN s ==> op4 x IN s) /\
            is_linear_cop op3 /\
            is_linear_cop op4 /\
            (!x y.
                 x IN s /\ y IN s
                 ==> inprod x (op3 y) = inprod (op4 x) y))
       ==> is_inner_space (s,inprod)
       ==> (!x. x IN s ==> cop_add op1 op3 x IN s) /\
           (!x. x IN s ==> cop_add op2 op4 x IN s) /\
           is_linear_cop (cop_add op1 op3) /\
           is_linear_cop (cop_add op2 op4) /\
           (!x y.
                x IN s /\ y IN s
                ==> inprod x (cop_add op1 op3 y) =
                    inprod (cop_add op2 op4 x) y)) [67]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_HORN_TAC),66;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INNER_SPACE_THM; is_hermitian; is_closed_by]),67;
|miz});;

let SUB_HERM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1383:4:SUB_HERM:0" {miz|(!(is :((?1837526->real^2)->bool)#((?1837526->real^2)->(?1837526->real^2)->real^2)).
 !op1 op2 op3 op4.
     is_inner_space is /\
     is_hermitian is op1 op2 /\
     is_hermitian is op3 op4
     ==> is_hermitian is (cop_sub op1 op3) (cop_sub op2 op4)) [1]
proof
  !op2 op4 op1 op3 inprod (x :?1837526->real^2) s.
      (x :?1837526->real^2) IN s
      ==> is_inner_space (s,inprod)
      ==> (!(x :?1837526->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!(x :?1837526->real^2). x IN s ==> op2 x IN s)
      ==> (!(x :?1837526->real^2). x IN s ==> op1 x IN s)
      ==> (!(x :?1837526->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!(x :?1837526->real^2). x IN s ==> op4 x IN s)
      ==> (!(x :?1837526->real^2). x IN s ==> op3 x IN s)
      ==> cop_sub op1 op3 (x :?1837526->real^2) IN s [2]
  proof
    let op2 op4 op1 op3 be (?1837526->real^2)->?1837526->real^2;
    let inprod be (?1837526->real^2)->(?1837526->real^2)->real^2;
    let x be ?1837526->real^2;
    let s be (?1837526->real^2)->bool;
    assume x IN s [3];
    assume is_inner_space (s,inprod) [4];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [5];
    assume is_linear_cop op2 [6];
    assume is_linear_cop op1 [7];
    assume !x. x IN s ==> op2 x IN s [8];
    assume !x. x IN s ==> op1 x IN s [9];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [10];
    assume is_linear_cop op4 [11];
    assume is_linear_cop op3 [12];
    assume !x. x IN s ==> op4 x IN s [13];
    assume !x. x IN s ==> op3 x IN s [14];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (IMP_REWRITE_TAC
  [COP_TO_CFUN;
  CFUN_SUBSPACE_SUB;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_SUB_LDIST;
  INPROD_SUB_RDIST]),14,13,12,11,10,9,8,7,6,5,4,3;
  !op1 op3 op2 op4 inprod (x :?1837526->real^2) s.
      (x :?1837526->real^2) IN s
      ==> is_inner_space (s,inprod)
      ==> (!(x :?1837526->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!(x :?1837526->real^2). x IN s ==> op2 x IN s)
      ==> (!(x :?1837526->real^2). x IN s ==> op1 x IN s)
      ==> (!(x :?1837526->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!(x :?1837526->real^2). x IN s ==> op4 x IN s)
      ==> (!(x :?1837526->real^2). x IN s ==> op3 x IN s)
      ==> cop_sub op2 op4 (x :?1837526->real^2) IN s [15]
  proof
    let op1 op3 op2 op4 be (?1837526->real^2)->?1837526->real^2;
    let inprod be (?1837526->real^2)->(?1837526->real^2)->real^2;
    let x be ?1837526->real^2;
    let s be (?1837526->real^2)->bool;
    assume x IN s [16];
    assume is_inner_space (s,inprod) [17];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [18];
    assume is_linear_cop op2 [19];
    assume is_linear_cop op1 [20];
    assume !x. x IN s ==> op2 x IN s [21];
    assume !x. x IN s ==> op1 x IN s [22];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [23];
    assume is_linear_cop op4 [24];
    assume is_linear_cop op3 [25];
    assume !x. x IN s ==> op4 x IN s [26];
    assume !x. x IN s ==> op3 x IN s [27];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (IMP_REWRITE_TAC
  [COP_TO_CFUN;
  CFUN_SUBSPACE_SUB;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_SUB_LDIST;
  INPROD_SUB_RDIST]),27,26,25,24,23,22,21,20,19,18,17,16;
  !op2 op4 op1 op3 inprod (s :(?1837526->real^2)->bool).
      is_inner_space ((s :(?1837526->real^2)->bool),inprod)
      ==> (!x y.
               x IN (s :(?1837526->real^2)->bool) /\
               y IN (s :(?1837526->real^2)->bool)
               ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!x.
               x IN (s :(?1837526->real^2)->bool)
               ==> op2 x IN (s :(?1837526->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837526->real^2)->bool)
               ==> op1 x IN (s :(?1837526->real^2)->bool))
      ==> (!x y.
               x IN (s :(?1837526->real^2)->bool) /\
               y IN (s :(?1837526->real^2)->bool)
               ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!x.
               x IN (s :(?1837526->real^2)->bool)
               ==> op4 x IN (s :(?1837526->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837526->real^2)->bool)
               ==> op3 x IN (s :(?1837526->real^2)->bool))
      ==> is_linear_cop (cop_sub op1 op3) [28]
  proof
    let op2 op4 op1 op3 be (?1837526->real^2)->?1837526->real^2;
    let inprod be (?1837526->real^2)->(?1837526->real^2)->real^2;
    let s be (?1837526->real^2)->bool;
    assume is_inner_space (s,inprod) [29];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [30];
    assume is_linear_cop op2 [31];
    assume is_linear_cop op1 [32];
    assume !x. x IN s ==> op2 x IN s [33];
    assume !x. x IN s ==> op1 x IN s [34];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [35];
    assume is_linear_cop op4 [36];
    assume is_linear_cop op3 [37];
    assume !x. x IN s ==> op4 x IN s [38];
    assume !x. x IN s ==> op3 x IN s [39];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY LINEARITY_TAC),39,38,37,36,35,34,33,32,31,30,29;
  !op1 op3 op2 op4 inprod (s :(?1837526->real^2)->bool).
      is_inner_space ((s :(?1837526->real^2)->bool),inprod)
      ==> (!x y.
               x IN (s :(?1837526->real^2)->bool) /\
               y IN (s :(?1837526->real^2)->bool)
               ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!x.
               x IN (s :(?1837526->real^2)->bool)
               ==> op2 x IN (s :(?1837526->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837526->real^2)->bool)
               ==> op1 x IN (s :(?1837526->real^2)->bool))
      ==> (!x y.
               x IN (s :(?1837526->real^2)->bool) /\
               y IN (s :(?1837526->real^2)->bool)
               ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!x.
               x IN (s :(?1837526->real^2)->bool)
               ==> op4 x IN (s :(?1837526->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837526->real^2)->bool)
               ==> op3 x IN (s :(?1837526->real^2)->bool))
      ==> is_linear_cop (cop_sub op2 op4) [40]
  proof
    let op1 op3 op2 op4 be (?1837526->real^2)->?1837526->real^2;
    let inprod be (?1837526->real^2)->(?1837526->real^2)->real^2;
    let s be (?1837526->real^2)->bool;
    assume is_inner_space (s,inprod) [41];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [42];
    assume is_linear_cop op2 [43];
    assume is_linear_cop op1 [44];
    assume !x. x IN s ==> op2 x IN s [45];
    assume !x. x IN s ==> op1 x IN s [46];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [47];
    assume is_linear_cop op4 [48];
    assume is_linear_cop op3 [49];
    assume !x. x IN s ==> op4 x IN s [50];
    assume !x. x IN s ==> op3 x IN s [51];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY LINEARITY_TAC),51,50,49,48,47,46,45,44,43,42,41;
  !s op1 op3 op2 op4 inprod x (y :?1837526->real^2).
      (y :?1837526->real^2) IN s
      ==> x IN s
      ==> is_inner_space (s,inprod)
      ==> (!x (y :?1837526->real^2).
               x IN s /\ (y :?1837526->real^2) IN s
               ==> inprod x (op1 (y :?1837526->real^2)) =
                   inprod (op2 x) (y :?1837526->real^2))
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!x. x IN s ==> op2 x IN s)
      ==> (!x. x IN s ==> op1 x IN s)
      ==> (!x (y :?1837526->real^2).
               x IN s /\ (y :?1837526->real^2) IN s
               ==> inprod x (op3 (y :?1837526->real^2)) =
                   inprod (op4 x) (y :?1837526->real^2))
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!x. x IN s ==> op4 x IN s)
      ==> (!x. x IN s ==> op3 x IN s)
      ==> inprod x (cop_sub op1 op3 (y :?1837526->real^2)) =
          inprod (cop_sub op2 op4 x) (y :?1837526->real^2) [52]
  proof
    let s be (?1837526->real^2)->bool;
    let op1 op3 op2 op4 be (?1837526->real^2)->?1837526->real^2;
    let inprod be (?1837526->real^2)->(?1837526->real^2)->real^2;
    let x y be ?1837526->real^2;
    assume y IN s [53];
    assume x IN s [54];
    assume is_inner_space (s,inprod) [55];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [56];
    assume is_linear_cop op2 [57];
    assume is_linear_cop op1 [58];
    assume !x. x IN s ==> op2 x IN s [59];
    assume !x. x IN s ==> op1 x IN s [60];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [61];
    assume is_linear_cop op4 [62];
    assume is_linear_cop op3 [63];
    assume !x. x IN s ==> op4 x IN s [64];
    assume !x. x IN s ==> op3 x IN s [65];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (IMP_REWRITE_TAC
  [COP_TO_CFUN;
  CFUN_SUBSPACE_SUB;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_SUB_LDIST;
  INPROD_SUB_RDIST]),65,64,63,62,61,60,59,58,57,56,55,54,53;
  !s inprod op1 op2 op3 op4.
      (!(x :?1837526->real^2). x IN s ==> op3 x IN s) /\
      (!(x :?1837526->real^2). x IN s ==> op4 x IN s) /\
      is_linear_cop op3 /\
      is_linear_cop op4 /\
      (!(x :?1837526->real^2).
       !y. x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y) /\
      (!(x :?1837526->real^2). x IN s ==> op1 x IN s) /\
      (!(x :?1837526->real^2). x IN s ==> op2 x IN s) /\
      is_linear_cop op1 /\
      is_linear_cop op2 /\
      (!(x :?1837526->real^2).
       !y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y) /\
      is_inner_space (s,inprod)
      ==> is_inner_space (s,inprod)
      ==> (!(x :?1837526->real^2). x IN s ==> cop_sub op1 op3 x IN s) /\
          (!(x :?1837526->real^2). x IN s ==> cop_sub op2 op4 x IN s) /\
          is_linear_cop (cop_sub op1 op3) /\
          is_linear_cop (cop_sub op2 op4) /\
          (!(x :?1837526->real^2).
           !y.
               x IN s /\ y IN s
               ==> inprod x (cop_sub op1 op3 y) =
                   inprod (cop_sub op2 op4 x) y) [66]
    by MIZ3_HOL_BRANCHES [] 5 (REPEAT STRIP_TAC),2,15,28,40,52;
  (!(s :(?1837526->real^2)->bool).
   !inprod op1 op2 op3 op4.
       is_inner_space (s,inprod) /\
       (is_inner_space (s,inprod)
        ==> (!x. x IN s ==> op1 x IN s) /\
            (!x. x IN s ==> op2 x IN s) /\
            is_linear_cop op1 /\
            is_linear_cop op2 /\
            (!x y.
                 x IN s /\ y IN s
                 ==> inprod x (op1 y) = inprod (op2 x) y)) /\
       (is_inner_space (s,inprod)
        ==> (!x. x IN s ==> op3 x IN s) /\
            (!x. x IN s ==> op4 x IN s) /\
            is_linear_cop op3 /\
            is_linear_cop op4 /\
            (!x y.
                 x IN s /\ y IN s
                 ==> inprod x (op3 y) = inprod (op4 x) y))
       ==> is_inner_space (s,inprod)
       ==> (!x. x IN s ==> cop_sub op1 op3 x IN s) /\
           (!x. x IN s ==> cop_sub op2 op4 x IN s) /\
           is_linear_cop (cop_sub op1 op3) /\
           is_linear_cop (cop_sub op2 op4) /\
           (!x y.
                x IN s /\ y IN s
                ==> inprod x (cop_sub op1 op3 y) =
                    inprod (cop_sub op2 op4 x) y)) [67]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_HORN_TAC),66;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INNER_SPACE_THM; is_hermitian; is_closed_by]),67;
|miz});;

let MUL_HERM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1392:4:MUL_HERM:0" {miz|(!(is :((?1837586->real^2)->bool)#((?1837586->real^2)->(?1837586->real^2)->real^2)).
 !op1 op2 op3 op4.
     is_inner_space is /\
     is_hermitian is op1 op2 /\
     is_hermitian is op3 op4
     ==> is_hermitian is (cop_mul op1 op3) (cop_mul op4 op2)) [1]
proof
  !op2 op4 op1 op3 inprod (x :?1837586->real^2) s.
      (x :?1837586->real^2) IN s
      ==> is_inner_space (s,inprod)
      ==> (!(x :?1837586->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!(x :?1837586->real^2). x IN s ==> op2 x IN s)
      ==> (!(x :?1837586->real^2). x IN s ==> op1 x IN s)
      ==> (!(x :?1837586->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!(x :?1837586->real^2). x IN s ==> op4 x IN s)
      ==> (!(x :?1837586->real^2). x IN s ==> op3 x IN s)
      ==> cop_mul op1 op3 (x :?1837586->real^2) IN s [2]
  proof
    let op2 op4 op1 op3 be (?1837586->real^2)->?1837586->real^2;
    let inprod be (?1837586->real^2)->(?1837586->real^2)->real^2;
    let x be ?1837586->real^2;
    let s be (?1837586->real^2)->bool;
    assume x IN s [3];
    assume is_inner_space (s,inprod) [4];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [5];
    assume is_linear_cop op2 [6];
    assume is_linear_cop op1 [7];
    assume !x. x IN s ==> op2 x IN s [8];
    assume !x. x IN s ==> op1 x IN s [9];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [10];
    assume is_linear_cop op4 [11];
    assume is_linear_cop op3 [12];
    assume !x. x IN s ==> op4 x IN s [13];
    assume !x. x IN s ==> op3 x IN s [14];
    op1 (op3 x) IN s [15]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COP_TO_CFUN; cop_mul; o_DEF]),14,13,12,11,10,9,8,7,6,5,4,3,15;
  !op1 op3 op4 op2 inprod (x :?1837586->real^2) s.
      (x :?1837586->real^2) IN s
      ==> is_inner_space (s,inprod)
      ==> (!(x :?1837586->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!(x :?1837586->real^2). x IN s ==> op2 x IN s)
      ==> (!(x :?1837586->real^2). x IN s ==> op1 x IN s)
      ==> (!(x :?1837586->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!(x :?1837586->real^2). x IN s ==> op4 x IN s)
      ==> (!(x :?1837586->real^2). x IN s ==> op3 x IN s)
      ==> cop_mul op4 op2 (x :?1837586->real^2) IN s [16]
  proof
    let op1 op3 op4 op2 be (?1837586->real^2)->?1837586->real^2;
    let inprod be (?1837586->real^2)->(?1837586->real^2)->real^2;
    let x be ?1837586->real^2;
    let s be (?1837586->real^2)->bool;
    assume x IN s [17];
    assume is_inner_space (s,inprod) [18];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [19];
    assume is_linear_cop op2 [20];
    assume is_linear_cop op1 [21];
    assume !x. x IN s ==> op2 x IN s [22];
    assume !x. x IN s ==> op1 x IN s [23];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [24];
    assume is_linear_cop op4 [25];
    assume is_linear_cop op3 [26];
    assume !x. x IN s ==> op4 x IN s [27];
    assume !x. x IN s ==> op3 x IN s [28];
    op4 (op2 x) IN s [29]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),28,27,26,25,24,23,22,21,20,19,18,17;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COP_TO_CFUN; cop_mul; o_DEF]),28,27,26,25,24,23,22,21,20,19,18,17,29;
  !op2 op4 op1 op3 inprod (s :(?1837586->real^2)->bool).
      is_inner_space ((s :(?1837586->real^2)->bool),inprod)
      ==> (!x y.
               x IN (s :(?1837586->real^2)->bool) /\
               y IN (s :(?1837586->real^2)->bool)
               ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!x.
               x IN (s :(?1837586->real^2)->bool)
               ==> op2 x IN (s :(?1837586->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837586->real^2)->bool)
               ==> op1 x IN (s :(?1837586->real^2)->bool))
      ==> (!x y.
               x IN (s :(?1837586->real^2)->bool) /\
               y IN (s :(?1837586->real^2)->bool)
               ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!x.
               x IN (s :(?1837586->real^2)->bool)
               ==> op4 x IN (s :(?1837586->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837586->real^2)->bool)
               ==> op3 x IN (s :(?1837586->real^2)->bool))
      ==> is_linear_cop (cop_mul op1 op3) [30]
  proof
    let op2 op4 op1 op3 be (?1837586->real^2)->?1837586->real^2;
    let inprod be (?1837586->real^2)->(?1837586->real^2)->real^2;
    let s be (?1837586->real^2)->bool;
    assume is_inner_space (s,inprod) [31];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [32];
    assume is_linear_cop op2 [33];
    assume is_linear_cop op1 [34];
    assume !x. x IN s ==> op2 x IN s [35];
    assume !x. x IN s ==> op1 x IN s [36];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [37];
    assume is_linear_cop op4 [38];
    assume is_linear_cop op3 [39];
    assume !x. x IN s ==> op4 x IN s [40];
    assume !x. x IN s ==> op3 x IN s [41];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY LINEARITY_TAC),41,40,39,38,37,36,35,34,33,32,31;
  !op1 op3 op4 op2 inprod (s :(?1837586->real^2)->bool).
      is_inner_space ((s :(?1837586->real^2)->bool),inprod)
      ==> (!x y.
               x IN (s :(?1837586->real^2)->bool) /\
               y IN (s :(?1837586->real^2)->bool)
               ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!x.
               x IN (s :(?1837586->real^2)->bool)
               ==> op2 x IN (s :(?1837586->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837586->real^2)->bool)
               ==> op1 x IN (s :(?1837586->real^2)->bool))
      ==> (!x y.
               x IN (s :(?1837586->real^2)->bool) /\
               y IN (s :(?1837586->real^2)->bool)
               ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!x.
               x IN (s :(?1837586->real^2)->bool)
               ==> op4 x IN (s :(?1837586->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837586->real^2)->bool)
               ==> op3 x IN (s :(?1837586->real^2)->bool))
      ==> is_linear_cop (cop_mul op4 op2) [42]
  proof
    let op1 op3 op4 op2 be (?1837586->real^2)->?1837586->real^2;
    let inprod be (?1837586->real^2)->(?1837586->real^2)->real^2;
    let s be (?1837586->real^2)->bool;
    assume is_inner_space (s,inprod) [43];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [44];
    assume is_linear_cop op2 [45];
    assume is_linear_cop op1 [46];
    assume !x. x IN s ==> op2 x IN s [47];
    assume !x. x IN s ==> op1 x IN s [48];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [49];
    assume is_linear_cop op4 [50];
    assume is_linear_cop op3 [51];
    assume !x. x IN s ==> op4 x IN s [52];
    assume !x. x IN s ==> op3 x IN s [53];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY LINEARITY_TAC),53,52,51,50,49,48,47,46,45,44,43;
  !s op1 op3 op4 op2 inprod x (y :?1837586->real^2).
      (y :?1837586->real^2) IN s
      ==> x IN s
      ==> is_inner_space (s,inprod)
      ==> (!x (y :?1837586->real^2).
               x IN s /\ (y :?1837586->real^2) IN s
               ==> inprod x (op1 (y :?1837586->real^2)) =
                   inprod (op2 x) (y :?1837586->real^2))
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!x. x IN s ==> op2 x IN s)
      ==> (!x. x IN s ==> op1 x IN s)
      ==> (!x (y :?1837586->real^2).
               x IN s /\ (y :?1837586->real^2) IN s
               ==> inprod x (op3 (y :?1837586->real^2)) =
                   inprod (op4 x) (y :?1837586->real^2))
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!x. x IN s ==> op4 x IN s)
      ==> (!x. x IN s ==> op3 x IN s)
      ==> inprod x (cop_mul op1 op3 (y :?1837586->real^2)) =
          inprod (cop_mul op4 op2 x) (y :?1837586->real^2) [54]
  proof
    let s be (?1837586->real^2)->bool;
    let op1 op3 op4 op2 be (?1837586->real^2)->?1837586->real^2;
    let inprod be (?1837586->real^2)->(?1837586->real^2)->real^2;
    let x y be ?1837586->real^2;
    assume y IN s [55];
    assume x IN s [56];
    assume is_inner_space (s,inprod) [57];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [58];
    assume is_linear_cop op2 [59];
    assume is_linear_cop op1 [60];
    assume !x. x IN s ==> op2 x IN s [61];
    assume !x. x IN s ==> op1 x IN s [62];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [63];
    assume is_linear_cop op4 [64];
    assume is_linear_cop op3 [65];
    assume !x. x IN s ==> op4 x IN s [66];
    assume !x. x IN s ==> op3 x IN s [67];
    inprod x (op1 (op3 y)) = inprod (op4 (op2 x)) y [68]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),67,66,65,64,63,62,61,60,59,58,57,56,55;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COP_TO_CFUN; cop_mul; o_DEF]),67,66,65,64,63,62,61,60,59,58,57,56,55,68;
  !s inprod op1 op2 op3 op4.
      (!(x :?1837586->real^2). x IN s ==> op3 x IN s) /\
      (!(x :?1837586->real^2). x IN s ==> op4 x IN s) /\
      is_linear_cop op3 /\
      is_linear_cop op4 /\
      (!(x :?1837586->real^2).
       !y. x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y) /\
      (!(x :?1837586->real^2). x IN s ==> op1 x IN s) /\
      (!(x :?1837586->real^2). x IN s ==> op2 x IN s) /\
      is_linear_cop op1 /\
      is_linear_cop op2 /\
      (!(x :?1837586->real^2).
       !y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y) /\
      is_inner_space (s,inprod)
      ==> is_inner_space (s,inprod)
      ==> (!(x :?1837586->real^2). x IN s ==> cop_mul op1 op3 x IN s) /\
          (!(x :?1837586->real^2). x IN s ==> cop_mul op4 op2 x IN s) /\
          is_linear_cop (cop_mul op1 op3) /\
          is_linear_cop (cop_mul op4 op2) /\
          (!(x :?1837586->real^2).
           !y.
               x IN s /\ y IN s
               ==> inprod x (cop_mul op1 op3 y) =
                   inprod (cop_mul op4 op2 x) y) [69]
    by MIZ3_HOL_BRANCHES [] 5 (REPEAT STRIP_TAC),2,16,30,42,54;
  (!(s :(?1837586->real^2)->bool).
   !inprod op1 op2 op3 op4.
       is_inner_space (s,inprod) /\
       (is_inner_space (s,inprod)
        ==> (!x. x IN s ==> op1 x IN s) /\
            (!x. x IN s ==> op2 x IN s) /\
            is_linear_cop op1 /\
            is_linear_cop op2 /\
            (!x y.
                 x IN s /\ y IN s
                 ==> inprod x (op1 y) = inprod (op2 x) y)) /\
       (is_inner_space (s,inprod)
        ==> (!x. x IN s ==> op3 x IN s) /\
            (!x. x IN s ==> op4 x IN s) /\
            is_linear_cop op3 /\
            is_linear_cop op4 /\
            (!x y.
                 x IN s /\ y IN s
                 ==> inprod x (op3 y) = inprod (op4 x) y))
       ==> is_inner_space (s,inprod)
       ==> (!x. x IN s ==> cop_mul op1 op3 x IN s) /\
           (!x. x IN s ==> cop_mul op4 op2 x IN s) /\
           is_linear_cop (cop_mul op1 op3) /\
           is_linear_cop (cop_mul op4 op2) /\
           (!x y.
                x IN s /\ y IN s
                ==> inprod x (cop_mul op1 op3 y) =
                    inprod (cop_mul op4 op2 x) y)) [70]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_HORN_TAC),69;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INNER_SPACE_THM; is_hermitian; is_closed_by]),70;
|miz});;

let SMUL_HERM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1400:4:SMUL_HERM:0" {miz|(!(is :((?1837651->real^2)->bool)#((?1837651->real^2)->(?1837651->real^2)->real^2)).
 !a op1 op2 op3 op4.
     is_inner_space is /\
     is_hermitian is op1 op2 /\
     is_hermitian is op3 op4
     ==> is_hermitian is (cop_smul a op1) (cop_smul (cnj a) op2)) [1]
proof
  !op2 op4 op3 op1 inprod a (x :?1837651->real^2) s.
      (x :?1837651->real^2) IN s
      ==> is_inner_space (s,inprod)
      ==> (!(x :?1837651->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!(x :?1837651->real^2). x IN s ==> op2 x IN s)
      ==> (!(x :?1837651->real^2). x IN s ==> op1 x IN s)
      ==> (!(x :?1837651->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!(x :?1837651->real^2). x IN s ==> op4 x IN s)
      ==> (!(x :?1837651->real^2). x IN s ==> op3 x IN s)
      ==> cop_smul a op1 (x :?1837651->real^2) IN s [2]
  proof
    let op2 op4 op3 op1 be (?1837651->real^2)->?1837651->real^2;
    let inprod be (?1837651->real^2)->(?1837651->real^2)->real^2;
    let a be real^2;
    let x be ?1837651->real^2;
    let s be (?1837651->real^2)->bool;
    assume x IN s [3];
    assume is_inner_space (s,inprod) [4];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [5];
    assume is_linear_cop op2 [6];
    assume is_linear_cop op1 [7];
    assume !x. x IN s ==> op2 x IN s [8];
    assume !x. x IN s ==> op1 x IN s [9];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [10];
    assume is_linear_cop op4 [11];
    assume is_linear_cop op3 [12];
    assume !x. x IN s ==> op4 x IN s [13];
    assume !x. x IN s ==> op3 x IN s [14];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (IMP_REWRITE_TAC
  [COP_TO_CFUN;
  CFUN_SUBSPACE_SMUL;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_LSMUL;
  INPROD_RSMUL]),14,13,12,11,10,9,8,7,6,5,4,3;
  !op1 op4 op3 op2 inprod a (x :?1837651->real^2) s.
      (x :?1837651->real^2) IN s
      ==> is_inner_space (s,inprod)
      ==> (!(x :?1837651->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!(x :?1837651->real^2). x IN s ==> op2 x IN s)
      ==> (!(x :?1837651->real^2). x IN s ==> op1 x IN s)
      ==> (!(x :?1837651->real^2).
           !y. x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!(x :?1837651->real^2). x IN s ==> op4 x IN s)
      ==> (!(x :?1837651->real^2). x IN s ==> op3 x IN s)
      ==> cop_smul (cnj a) op2 (x :?1837651->real^2) IN s [15]
  proof
    let op1 op4 op3 op2 be (?1837651->real^2)->?1837651->real^2;
    let inprod be (?1837651->real^2)->(?1837651->real^2)->real^2;
    let a be real^2;
    let x be ?1837651->real^2;
    let s be (?1837651->real^2)->bool;
    assume x IN s [16];
    assume is_inner_space (s,inprod) [17];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [18];
    assume is_linear_cop op2 [19];
    assume is_linear_cop op1 [20];
    assume !x. x IN s ==> op2 x IN s [21];
    assume !x. x IN s ==> op1 x IN s [22];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [23];
    assume is_linear_cop op4 [24];
    assume is_linear_cop op3 [25];
    assume !x. x IN s ==> op4 x IN s [26];
    assume !x. x IN s ==> op3 x IN s [27];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (IMP_REWRITE_TAC
  [COP_TO_CFUN;
  CFUN_SUBSPACE_SMUL;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_LSMUL;
  INPROD_RSMUL]),27,26,25,24,23,22,21,20,19,18,17,16;
  !op2 op4 op3 op1 inprod (s :(?1837651->real^2)->bool) a.
      is_inner_space ((s :(?1837651->real^2)->bool),inprod)
      ==> (!x y.
               x IN (s :(?1837651->real^2)->bool) /\
               y IN (s :(?1837651->real^2)->bool)
               ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!x.
               x IN (s :(?1837651->real^2)->bool)
               ==> op2 x IN (s :(?1837651->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837651->real^2)->bool)
               ==> op1 x IN (s :(?1837651->real^2)->bool))
      ==> (!x y.
               x IN (s :(?1837651->real^2)->bool) /\
               y IN (s :(?1837651->real^2)->bool)
               ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!x.
               x IN (s :(?1837651->real^2)->bool)
               ==> op4 x IN (s :(?1837651->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837651->real^2)->bool)
               ==> op3 x IN (s :(?1837651->real^2)->bool))
      ==> is_linear_cop (cop_smul a op1) [28]
  proof
    let op2 op4 op3 op1 be (?1837651->real^2)->?1837651->real^2;
    let inprod be (?1837651->real^2)->(?1837651->real^2)->real^2;
    let s be (?1837651->real^2)->bool;
    let a be real^2;
    assume is_inner_space (s,inprod) [29];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [30];
    assume is_linear_cop op2 [31];
    assume is_linear_cop op1 [32];
    assume !x. x IN s ==> op2 x IN s [33];
    assume !x. x IN s ==> op1 x IN s [34];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [35];
    assume is_linear_cop op4 [36];
    assume is_linear_cop op3 [37];
    assume !x. x IN s ==> op4 x IN s [38];
    assume !x. x IN s ==> op3 x IN s [39];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY LINEARITY_TAC),39,38,37,36,35,34,33,32,31,30,29;
  !op1 op4 op3 op2 inprod (s :(?1837651->real^2)->bool) a.
      is_inner_space ((s :(?1837651->real^2)->bool),inprod)
      ==> (!x y.
               x IN (s :(?1837651->real^2)->bool) /\
               y IN (s :(?1837651->real^2)->bool)
               ==> inprod x (op1 y) = inprod (op2 x) y)
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!x.
               x IN (s :(?1837651->real^2)->bool)
               ==> op2 x IN (s :(?1837651->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837651->real^2)->bool)
               ==> op1 x IN (s :(?1837651->real^2)->bool))
      ==> (!x y.
               x IN (s :(?1837651->real^2)->bool) /\
               y IN (s :(?1837651->real^2)->bool)
               ==> inprod x (op3 y) = inprod (op4 x) y)
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!x.
               x IN (s :(?1837651->real^2)->bool)
               ==> op4 x IN (s :(?1837651->real^2)->bool))
      ==> (!x.
               x IN (s :(?1837651->real^2)->bool)
               ==> op3 x IN (s :(?1837651->real^2)->bool))
      ==> is_linear_cop (cop_smul (cnj a) op2) [40]
  proof
    let op1 op4 op3 op2 be (?1837651->real^2)->?1837651->real^2;
    let inprod be (?1837651->real^2)->(?1837651->real^2)->real^2;
    let s be (?1837651->real^2)->bool;
    let a be real^2;
    assume is_inner_space (s,inprod) [41];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [42];
    assume is_linear_cop op2 [43];
    assume is_linear_cop op1 [44];
    assume !x. x IN s ==> op2 x IN s [45];
    assume !x. x IN s ==> op1 x IN s [46];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [47];
    assume is_linear_cop op4 [48];
    assume is_linear_cop op3 [49];
    assume !x. x IN s ==> op4 x IN s [50];
    assume !x. x IN s ==> op3 x IN s [51];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY LINEARITY_TAC),51,50,49,48,47,46,45,44,43,42,41;
  !op4 op3 op1 op2 s inprod a x (y :?1837651->real^2).
      (y :?1837651->real^2) IN s
      ==> x IN s
      ==> is_inner_space (s,inprod)
      ==> (!x (y :?1837651->real^2).
               x IN s /\ (y :?1837651->real^2) IN s
               ==> inprod x (op1 (y :?1837651->real^2)) =
                   inprod (op2 x) (y :?1837651->real^2))
      ==> is_linear_cop op2
      ==> is_linear_cop op1
      ==> (!x. x IN s ==> op2 x IN s)
      ==> (!x. x IN s ==> op1 x IN s)
      ==> (!x (y :?1837651->real^2).
               x IN s /\ (y :?1837651->real^2) IN s
               ==> inprod x (op3 (y :?1837651->real^2)) =
                   inprod (op4 x) (y :?1837651->real^2))
      ==> is_linear_cop op4
      ==> is_linear_cop op3
      ==> (!x. x IN s ==> op4 x IN s)
      ==> (!x. x IN s ==> op3 x IN s)
      ==> inprod x (cop_smul a op1 (y :?1837651->real^2)) =
          inprod (cop_smul (cnj a) op2 x) (y :?1837651->real^2) [52]
  proof
    let op4 op3 op1 op2 be (?1837651->real^2)->?1837651->real^2;
    let s be (?1837651->real^2)->bool;
    let inprod be (?1837651->real^2)->(?1837651->real^2)->real^2;
    let a be real^2;
    let x y be ?1837651->real^2;
    assume y IN s [53];
    assume x IN s [54];
    assume is_inner_space (s,inprod) [55];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y [56];
    assume is_linear_cop op2 [57];
    assume is_linear_cop op1 [58];
    assume !x. x IN s ==> op2 x IN s [59];
    assume !x. x IN s ==> op1 x IN s [60];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y [61];
    assume is_linear_cop op4 [62];
    assume is_linear_cop op3 [63];
    assume !x. x IN s ==> op4 x IN s [64];
    assume !x. x IN s ==> op3 x IN s [65];
    complex_mul a (inprod (op2 x) y) =
    complex_mul (cnj (cnj a)) (inprod (op2 x) y) [66]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CNJ_CNJ]),65,64,63,62,61,60,59,58,57,56,55,54,53;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_REWRITE_TAC
  [COP_TO_CFUN;
  CFUN_SUBSPACE_SMUL;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_LSMUL;
  INPROD_RSMUL]),65,64,63,62,61,60,59,58,57,56,55,54,53,66;
  !s inprod a op1 op2 op3 op4.
      (!(x :?1837651->real^2). x IN s ==> op3 x IN s) /\
      (!(x :?1837651->real^2). x IN s ==> op4 x IN s) /\
      is_linear_cop op3 /\
      is_linear_cop op4 /\
      (!(x :?1837651->real^2).
       !y. x IN s /\ y IN s ==> inprod x (op3 y) = inprod (op4 x) y) /\
      (!(x :?1837651->real^2). x IN s ==> op1 x IN s) /\
      (!(x :?1837651->real^2). x IN s ==> op2 x IN s) /\
      is_linear_cop op1 /\
      is_linear_cop op2 /\
      (!(x :?1837651->real^2).
       !y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op2 x) y) /\
      is_inner_space (s,inprod)
      ==> is_inner_space (s,inprod)
      ==> (!(x :?1837651->real^2). x IN s ==> cop_smul a op1 x IN s) /\
          (!(x :?1837651->real^2).
           x IN s ==> cop_smul (cnj a) op2 x IN s) /\
          is_linear_cop (cop_smul a op1) /\
          is_linear_cop (cop_smul (cnj a) op2) /\
          (!(x :?1837651->real^2).
           !y.
               x IN s /\ y IN s
               ==> inprod x (cop_smul a op1 y) =
                   inprod (cop_smul (cnj a) op2 x) y) [67]
    by MIZ3_HOL_BRANCHES [] 5 (REPEAT STRIP_TAC),2,15,28,40,52;
  (!(s :(?1837651->real^2)->bool).
   !inprod a op1 op2 op3 op4.
       is_inner_space (s,inprod) /\
       (is_inner_space (s,inprod)
        ==> (!x. x IN s ==> op1 x IN s) /\
            (!x. x IN s ==> op2 x IN s) /\
            is_linear_cop op1 /\
            is_linear_cop op2 /\
            (!x y.
                 x IN s /\ y IN s
                 ==> inprod x (op1 y) = inprod (op2 x) y)) /\
       (is_inner_space (s,inprod)
        ==> (!x. x IN s ==> op3 x IN s) /\
            (!x. x IN s ==> op4 x IN s) /\
            is_linear_cop op3 /\
            is_linear_cop op4 /\
            (!x y.
                 x IN s /\ y IN s
                 ==> inprod x (op3 y) = inprod (op4 x) y))
       ==> is_inner_space (s,inprod)
       ==> (!x. x IN s ==> cop_smul a op1 x IN s) /\
           (!x. x IN s ==> cop_smul (cnj a) op2 x IN s) /\
           is_linear_cop (cop_smul a op1) /\
           is_linear_cop (cop_smul (cnj a) op2) /\
           (!x y.
                x IN s /\ y IN s
                ==> inprod x (cop_smul a op1 y) =
                    inprod (cop_smul (cnj a) op2 x) y)) [68]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_HORN_TAC),67;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INNER_SPACE_THM; is_hermitian; is_closed_by]),68;
|miz});;

let HERMITAIN_INPROD = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1410:4:HERMITAIN_INPROD:0" {miz|!(s:(?1837734->real^2)->bool) inprod op1 op2 op3 x y. (is_inner_space (s,inprod) /\
(is_hermitian (s,inprod) op1 op2 /\ is_closed_by s op3) /\
x IN s /\
y IN s
==> inprod x ((op1 ** op3) y) = inprod (op2 x) (op3 y)) by MESON_TAC [HERM_ITSELF; COP_MUL; is_closed_by];
|miz});;

let ZERO_HERM = Miz3_inline.prove
  (`!is. is_hermitian is cop_zero cop_zero`,
  ("@binding:Functionspaces/cfunspace.ml:1416:4:ZERO_HERM:0", {miz|!(is:((?1837751->real^2)->bool)#((?1837751->real^2)->(?1837751->real^2)->real^2)). (is_hermitian is cop_zero cop_zero)
proof
  forall (s:(?1837751->real^2)->bool) (inprod:(?1837751->real^2)->(?1837751->real^2)->real^2).
      (is_inner_space:((?1837751->real^2)->bool)#((?1837751->real^2)->(?1837751->real^2)->real^2)->bool)
      ((s:(?1837751->real^2)->bool),
       (inprod:(?1837751->real^2)->(?1837751->real^2)->real^2))
      ==> (is_closed_by:((?1837751->real^2)->bool)->((?1837751->real^2)->?1837751->real^2)->bool)
          (s:(?1837751->real^2)->bool)
          (cop_zero:(?1837751->real^2)->?1837751->real^2) /\
          (is_closed_by:((?1837751->real^2)->bool)->((?1837751->real^2)->?1837751->real^2)->bool)
          (s:(?1837751->real^2)->bool)
          (cop_zero:(?1837751->real^2)->?1837751->real^2) /\
          (is_linear_cop:((?1837751->real^2)->?1837751->real^2)->bool)
          (cop_zero:(?1837751->real^2)->?1837751->real^2) /\
          (is_linear_cop:((?1837751->real^2)->?1837751->real^2)->bool)
          (cop_zero:(?1837751->real^2)->?1837751->real^2) /\
          (forall (x:?1837751->real^2) (y:?1837751->real^2).
               (x:?1837751->real^2) IN (s:(?1837751->real^2)->bool) /\
               (y:?1837751->real^2) IN (s:(?1837751->real^2)->bool)
               ==> (inprod:(?1837751->real^2)->(?1837751->real^2)->real^2)
                   (x:?1837751->real^2)
                   ((cop_zero:(?1837751->real^2)->?1837751->real^2)
                   (y:?1837751->real^2)) =
                   (inprod:(?1837751->real^2)->(?1837751->real^2)->real^2)
                   ((cop_zero:(?1837751->real^2)->?1837751->real^2)
                   (x:?1837751->real^2))
                   (y:?1837751->real^2)) [sufficient] by IMP_REWRITE_TAC
    [is_closed_by;
    ZERO_LINCOP;
    COP_ZERO_THM;
    CFUN_SUBSPACE_ZERO;
    INNER_SPACE_IS_SUBSPACE;
    INPROD_RZERO;
    INPROD_LZERO];
qed by REWRITE_TAC [FORALL_INNER_SPACE_THM; is_hermitian], sufficient;
|miz}));;

let ARITH_HERM_CLAUSES = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1423:4:ARITH_HERM_CLAUSES:0" {miz|(!(is :((?1837471->real^2)->bool)#((?1837471->real^2)->(?1837471->real^2)->real^2)).
 !op1 op2 op3 op4.
     is_inner_space is /\
     is_hermitian is op1 op2 /\
     is_hermitian is op3 op4
     ==> is_hermitian is (cop_add op1 op3) (cop_add op2 op4)) /\
(!(is :((?1837526->real^2)->bool)#((?1837526->real^2)->(?1837526->real^2)->real^2)).
 !op1 op2 op3 op4.
     is_inner_space is /\
     is_hermitian is op1 op2 /\
     is_hermitian is op3 op4
     ==> is_hermitian is (cop_sub op1 op3) (cop_sub op2 op4)) /\
(!(is :((?1837586->real^2)->bool)#((?1837586->real^2)->(?1837586->real^2)->real^2)).
 !op1 op2 op3 op4.
     is_inner_space is /\
     is_hermitian is op1 op2 /\
     is_hermitian is op3 op4
     ==> is_hermitian is (cop_mul op1 op3) (cop_mul op4 op2)) /\
(!(is :((?1837651->real^2)->bool)#((?1837651->real^2)->(?1837651->real^2)->real^2)).
 !a op1 op2 op3 op4.
     is_inner_space is /\
     is_hermitian is op1 op2 /\
     is_hermitian is op3 op4
     ==> is_hermitian is (cop_smul a op1) (cop_smul (cnj a) op2)) [1] by MIZ3_HOL_RULE (CONJS [ADD_HERM; SUB_HERM; MUL_HERM; SMUL_HERM]);
|miz});;

let HERM_SYM = Miz3_inline.prove
  (`!is op1 op2.
    is_hermitian is op1 op2 <=> is_hermitian is op2 op1`,
  ("@binding:Functionspaces/cfunspace.ml:1425:4:HERM_SYM:0", {miz|!(is:((?1837770->real^2)->bool)#((?1837770->real^2)->(?1837770->real^2)->real^2)) op1 op2. (is_hermitian is op1 op2 <=> is_hermitian is op2 op1) by (REWRITE_TAC [FORALL_INNER_SPACE_THM; is_hermitian; is_closed_by] THEN MESON_TAC [CX_INJ; INPROD_CNJ]);
|miz}));;

let HERM_UNIQUENESS = Miz3_inline.prove
  (`!s inprod op1 op2 op3.
      is_inner_space (s,inprod)
      /\ is_hermitian (s,inprod) op1 op2 /\ is_hermitian (s,inprod) op1 op3
        ==> !x. x IN s ==> (op2 x equv op3 x) inprod`,
  ("@binding:Functionspaces/cfunspace.ml:1431:4:HERM_UNIQUENESS:0", {miz|!(s:(?1837801->real^2)->bool) inprod op1 op2 op3. (is_inner_space (s,inprod) /\
is_hermitian (s,inprod) op1 op2 /\
is_hermitian (s,inprod) op1 op3
==> (forall x. x IN s ==> (op2 x equv op3 x) inprod)) by IMP_REWRITE_TAC [is_hermitian; COP_EQ; is_closed_by; INPROD_INJ_ALT];
|miz}));;

let HERM_UNIQUENESS_ALT = Miz3_inline.prove
  (`!s inprod op1 op2 op3.
    is_inner_space (s,inprod) /\
    is_hermitian (s,inprod) op2 op1 /\ is_hermitian (s,inprod) op3 op1
      ==> !x. x IN s ==> (op2 x equv op3 x) inprod`,
  ("@binding:Functionspaces/cfunspace.ml:1439:4:HERM_UNIQUENESS_ALT:0", {miz|!(s:(?1837865->real^2)->bool) inprod op1 op2 op3. (is_inner_space (s,inprod) /\
is_hermitian (s,inprod) op2 op1 /\
is_hermitian (s,inprod) op3 op1
==> (forall x. x IN s ==> (op2 x equv op3 x) inprod)) by MESON_TAC [HERM_SYM; HERM_UNIQUENESS];
|miz}));;

let HERM_PROP_ADVANCED = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1446:4:HERM_PROP_ADVANCED:0" {miz|!(s:(?1838028->real^2)->bool) inprod a b op1 op2 op3 op4 op5 x. (is_inner_space (s,inprod) /\
(is_hermitian (s,inprod) op1 op2 /\
 is_hermitian (s,inprod) op3 op4 /\
 is_hermitian (s,inprod) op5 (a % op1 + b % op3)) /\
x IN s
==> (op5 x equv (cnj a % op2 + cnj b % op4) x) inprod) by (IMP_REWRITE_TAC [COP_EQ; GIMP_IMP HERM_UNIQUENESS_ALT] THEN MESON_TAC [ARITH_HERM_CLAUSES; CNJ_CNJ; HERM_SYM]);
|miz});;


(* ------------------------------------------------------------------------- *)
(* SELF ADJOINT                                                              *)
(* ------------------------------------------------------------------------- *)

let is_self_adjoint = new_definition
  `is_self_adjoint1 is op <=> is_hermitian is op op`;;

let IS_SELF_ADJOINT =
  (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1462:4:IS_SELF_ADJOINT:0" {miz|!(s:(?1838049->real^2)->bool) inprod op. (is_self_adjoint1 (s,inprod) op <=>
is_inner_space (s,inprod)
==> is_closed_by s op /\
    is_closed_by s op /\
    is_linear_cop op /\
    is_linear_cop op /\
    (forall x y.
         x IN s /\ y IN s ==> inprod x (op y) = inprod (op x) y)) by REWRITE_RULE [FORALL_INNER_SPACE_THM; is_hermitian] is_self_adjoint;
|miz});;

let SELF_ADJ_IS_LINCOP = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1465:4:SELF_ADJ_IS_LINCOP:0" {miz|!(is:((?1838058->real^2)->bool)#((?1838058->real^2)->(?1838058->real^2)->real^2)) op. (is_inner_space is /\ is_self_adjoint1 is op ==> is_linear_cop op) by IMP_REWRITE_TAC [is_self_adjoint; HERM_LINCOP_L];
|miz});;

let SELF_ADJ_IS_CLOSED_BY = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1469:4:SELF_ADJ_IS_CLOSED_BY:0" {miz|!(s:(?1838083->real^2)->bool) inprod op. (is_inner_space (s,inprod) /\ is_self_adjoint1 (s,inprod) op
==> is_closed_by s op) by IMP_REWRITE_TAC [is_self_adjoint; HERM_IS_CLOSED_BY_L];
|miz});;

let SELF_ADJ_INPROD = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1473:4:SELF_ADJ_INPROD:0" {miz|!(s:(?1838177->real^2)->bool) inprod op1 op2 x y. (is_inner_space (s,inprod) /\
(is_self_adjoint1 (s,inprod) op1 /\ is_closed_by s op2) /\
x IN s /\
y IN s
==> inprod x ((op1 ** op2) y) = inprod (op1 x) (op2 y)) by (REWRITE_TAC [IS_SELF_ADJOINT; COP_MUL; is_closed_by] THEN MESON_TAC []);
|miz});;

let ADD_SELF_ADJ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1479:4:ADD_SELF_ADJ:0" {miz|!(is:((?1838216->real^2)->bool)#((?1838216->real^2)->(?1838216->real^2)->real^2)) op1 op2. (is_inner_space is /\ is_self_adjoint1 is op1 /\ is_self_adjoint1 is op2
==> is_self_adjoint1 is (op1 + op2)) by IMP_REWRITE_TAC [is_self_adjoint; ADD_HERM];
|miz});;

let SUB_SELF_ADJ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1484:4:SUB_SELF_ADJ:0" {miz|!(is:((?1838253->real^2)->bool)#((?1838253->real^2)->(?1838253->real^2)->real^2)) op1 op2. (is_inner_space is /\ is_self_adjoint1 is op1 /\ is_self_adjoint1 is op2
==> is_self_adjoint1 is (op1 - op2)) by IMP_REWRITE_TAC [is_self_adjoint; SUB_HERM];
|miz});;

let SMUL_SELF_ADJ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1489:4:SMUL_SELF_ADJ:0" {miz|!(is:((?1838289->real^2)->bool)#((?1838289->real^2)->(?1838289->real^2)->real^2)) a op. (is_inner_space is /\ real a /\ is_self_adjoint1 is op
==> is_self_adjoint1 is (a % op)) by MESON_TAC [is_self_adjoint; SMUL_HERM; REAL_CNJ];
|miz});;

let MUL_SELF_ADJ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1493:4:MUL_SELF_ADJ:0" {miz|!(is:((?1838349->real^2)->bool)#((?1838349->real^2)->(?1838349->real^2)->real^2)) op1 op2. (is_inner_space is /\
is_self_adjoint1 is op1 /\
is_self_adjoint1 is op2 /\
op1 ** op2 = op2 ** op1
==> is_self_adjoint1 is (op1 ** op2)) by MESON_TAC [is_self_adjoint; MUL_HERM];
|miz});;

let I_SELF_ADJ = Miz3_inline.prove
  (`!is. is_self_adjoint1 is I`,
  ("@binding:Functionspaces/cfunspace.ml:1499:4:I_SELF_ADJ:0", {miz|!(is:((?1838367->real^2)->bool)#((?1838367->real^2)->(?1838367->real^2)->real^2)). (is_self_adjoint1 is I) by REWRITE_TAC
  [FORALL_INNER_SPACE_THM; IS_SELF_ADJOINT; I_LINCOP; I_THM; IS_CLOSED_BY_I];
|miz}));;

let ZERO_SELF_ADJ = Miz3_inline.prove
  (`!is. is_self_adjoint1 is cop_zero`,
  ("@binding:Functionspaces/cfunspace.ml:1504:4:ZERO_SELF_ADJ:0", {miz|!(is:((?1838378->real^2)->bool)#((?1838378->real^2)->(?1838378->real^2)->real^2)). (is_self_adjoint1 is cop_zero) by REWRITE_TAC [is_self_adjoint; ZERO_HERM];
|miz}));;

let selfadjoint_thms = ref [];;
let add_selfadjoint_thm thm =
  let thm = GIMP_IMP thm in
  selfadjoint_thms := thm :: !selfadjoint_thms;
  let eta_thm = SIMP_RULE[ETA_AX] thm in
  if (not (equals_thm thm eta_thm))
  then selfadjoint_thms := eta_thm :: !selfadjoint_thms;;
let add_selfadjoint_thms = List.iter add_selfadjoint_thm;;

let rec SELF_ADJOINT_TAC g =
  let MATCH_MP_TAC x y = MATCH_MP_TAC x y in
  let TRY_SELFADJOINT_THM =
    ASM (MAP_FIRST (fun x ->
      MATCH_ACCEPT_TAC x ORELSE MATCH_MP_TAC x)) !selfadjoint_thms in
  let LOOP =
    TRY_SELFADJOINT_THM ORELSE (SIMP_TAC[ETA_AX] THEN TRY_SELFADJOINT_THM)
    ORELSE (ASM_SIMP_TAC[] THEN NO_TAC) ORELSE LINEARITY_TAC
    ORELSE REAL_TAC ~alternatives:[SELF_ADJOINT_TAC;LINEARITY_TAC] in
  (REPEAT STRIP_TAC
  THEN (fun (_,c as g) ->
    let head = fst (strip_comb c) in
    if (name_of head = "is_self_adjoint1"
      && can (type_match `:inner_space->cop->bool` (type_of head)) [])
    then CHANGED_TAC (REPEAT (LOOP THEN REPEAT CONJ_TAC)) g
    else FAIL_TAC "bad goal" g)) g;;

let REAL_TAC ?(alternatives=[]) =
  REAL_TAC ~alternatives:(SELF_ADJOINT_TAC::LINEARITY_TAC::alternatives);;

add_selfadjoint_thms [ADD_SELF_ADJ;SUB_SELF_ADJ;SMUL_SELF_ADJ;
  REWRITE_RULE[COP_SMUL] SMUL_SELF_ADJ;MUL_SELF_ADJ;I_SELF_ADJ;ZERO_SELF_ADJ];;

let ANTI_COMMUTATOR_SELF_ADJ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1540:4:ANTI_COMMUTATOR_SELF_ADJ:0" {miz|(!(is :((?1838428->real^2)->bool)#((?1838428->real^2)->(?1838428->real^2)->real^2)).
 !op1 op2.
     is_inner_space is /\
     is_self_adjoint1 is op1 /\
     is_self_adjoint1 is op2
     ==> is_self_adjoint1 is
         (cop_add (cop_mul op1 op2) (cop_mul op2 op1))) [1]
proof
  !s inprod op2 op1 x (y :?1838428->real^2).
      (y :?1838428->real^2) IN s
      ==> x IN s
      ==> is_closed_by s op2
      ==> is_linear_cop op2
      ==> (!x (y :?1838428->real^2).
               x IN s /\ (y :?1838428->real^2) IN s
               ==> inprod x (op2 (y :?1838428->real^2)) =
                   inprod (op2 x) (y :?1838428->real^2))
      ==> is_closed_by s op1
      ==> is_linear_cop op1
      ==> (!x (y :?1838428->real^2).
               x IN s /\ (y :?1838428->real^2) IN s
               ==> inprod x (op1 (y :?1838428->real^2)) =
                   inprod (op1 x) (y :?1838428->real^2))
      ==> is_inner_space (s,inprod)
      ==> inprod x
          (cop_add (cop_mul op1 op2) (cop_mul op2 op1)
          (y :?1838428->real^2)) =
          inprod (cop_add (cop_mul op1 op2) (cop_mul op2 op1) x)
          (y :?1838428->real^2) [2]
  proof
    let s be (?1838428->real^2)->bool;
    let inprod be (?1838428->real^2)->(?1838428->real^2)->real^2;
    let op2 op1 be (?1838428->real^2)->?1838428->real^2;
    let x y be ?1838428->real^2;
    assume y IN s [3];
    assume x IN s [4];
    assume is_closed_by s op2 [5];
    assume is_linear_cop op2 [6];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op2 y) = inprod (op2 x) y [7];
    assume is_closed_by s op1 [8];
    assume is_linear_cop op1 [9];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op1 x) y [10];
    assume is_inner_space (s,inprod) [11];
    (((((vector_add (inprod (op2 (op1 x)) y) (inprod (op1 (op2 x)) y) =
    vector_add (inprod (op1 (op2 x)) y) (inprod (op2 (op1 x)) y) /\
    op1 (op2 x) IN s /\
    op2 (op1 x) IN s) /\
    op2 x IN s) /\
    op1 y IN s) /\
    op1 x IN s) /\
    op2 y IN s) /\
    op1 (op2 y) IN s /\
    op2 (op1 y) IN s [12]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COMPLEX_ADD_SYM; is_closed_by]),11,10,9,8,7,6,5,4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM IMP_REWRITE_TAC
  [IS_CLOSED_BY_COP_ADD;
  IS_CLOSED_BY_COP_MUL;
  COP_MUL;
  COP_ADD;
  IS_CLOSED_BY_COP_MUL;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_ADD_LDIST;
  INPROD_ADD_RDIST]),11,10,9,8,7,6,5,4,3,12;
  (!(s :(?1838428->real^2)->bool).
   !inprod op2 op1.
       is_closed_by s op2
       ==> is_linear_cop op2
       ==> (!x y.
                x IN s /\ y IN s
                ==> inprod x (op2 y) = inprod (op2 x) y)
       ==> is_closed_by s op1
       ==> is_linear_cop op1
       ==> (!x y.
                x IN s /\ y IN s
                ==> inprod x (op1 y) = inprod (op1 x) y)
       ==> is_inner_space (s,inprod)
       ==> is_linear_cop (cop_add (cop_mul op1 op2) (cop_mul op2 op1))) [13]
  proof
    let s be (?1838428->real^2)->bool;
    let inprod be (?1838428->real^2)->(?1838428->real^2)->real^2;
    let op2 op1 be (?1838428->real^2)->?1838428->real^2;
    assume is_closed_by s op2 [14];
    assume is_linear_cop op2 [15];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op2 y) = inprod (op2 x) y [16];
    assume is_closed_by s op1 [17];
    assume is_linear_cop op1 [18];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op1 x) y [19];
    assume is_inner_space (s,inprod) [20];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (TRY LINEARITY_TAC),20,19,18,17,16,15,14;
  !inprod (s :(?1838428->real^2)->bool) op2 op1.
      is_closed_by (s :(?1838428->real^2)->bool) op2
      ==> is_linear_cop op2
      ==> (!x y.
               x IN (s :(?1838428->real^2)->bool) /\
               y IN (s :(?1838428->real^2)->bool)
               ==> inprod x (op2 y) = inprod (op2 x) y)
      ==> is_closed_by (s :(?1838428->real^2)->bool) op1
      ==> is_linear_cop op1
      ==> (!x y.
               x IN (s :(?1838428->real^2)->bool) /\
               y IN (s :(?1838428->real^2)->bool)
               ==> inprod x (op1 y) = inprod (op1 x) y)
      ==> is_inner_space ((s :(?1838428->real^2)->bool),inprod)
      ==> is_closed_by (s :(?1838428->real^2)->bool)
          (cop_add (cop_mul op1 op2) (cop_mul op2 op1)) [21]
  proof
    let inprod be (?1838428->real^2)->(?1838428->real^2)->real^2;
    let s be (?1838428->real^2)->bool;
    let op2 op1 be (?1838428->real^2)->?1838428->real^2;
    assume is_closed_by s op2 [22];
    assume is_linear_cop op2 [23];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op2 y) = inprod (op2 x) y [24];
    assume is_closed_by s op1 [25];
    assume is_linear_cop op1 [26];
    assume !x y.
               x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op1 x) y [27];
    assume is_inner_space (s,inprod) [28];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM IMP_REWRITE_TAC
  [IS_CLOSED_BY_COP_ADD;
  IS_CLOSED_BY_COP_MUL;
  COP_MUL;
  COP_ADD;
  IS_CLOSED_BY_COP_MUL;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_ADD_LDIST;
  INPROD_ADD_RDIST]),28,27,26,25,24,23,22;
  (!(s :(?1838428->real^2)->bool).
   !inprod op1 op2.
       is_inner_space (s,inprod) /\
       (!x y. x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op1 x) y) /\
       is_linear_cop op1 /\
       is_closed_by s op1 /\
       (!x y. x IN s /\ y IN s ==> inprod x (op2 y) = inprod (op2 x) y) /\
       is_linear_cop op2 /\
       is_closed_by s op2
       ==> is_inner_space (s,inprod)
       ==> (!x y.
                x IN s /\ y IN s
                ==> inprod x
                    (cop_add (cop_mul op1 op2) (cop_mul op2 op1) y) =
                    inprod
                    (cop_add (cop_mul op1 op2) (cop_mul op2 op1) x)
                    y) /\
           is_linear_cop (cop_add (cop_mul op1 op2) (cop_mul op2 op1)) /\
           is_closed_by s (cop_add (cop_mul op1 op2) (cop_mul op2 op1))) [29]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,13,21;
  (!(s :(?1838428->real^2)->bool).
   !inprod op1 op2.
       is_inner_space (s,inprod) /\
       (is_inner_space (s,inprod)
        ==> is_closed_by s op1 /\
            is_closed_by s op1 /\
            is_linear_cop op1 /\
            is_linear_cop op1 /\
            (!x y.
                 x IN s /\ y IN s
                 ==> inprod x (op1 y) = inprod (op1 x) y)) /\
       (is_inner_space (s,inprod)
        ==> is_closed_by s op2 /\
            is_closed_by s op2 /\
            is_linear_cop op2 /\
            is_linear_cop op2 /\
            (!x y.
                 x IN s /\ y IN s
                 ==> inprod x (op2 y) = inprod (op2 x) y))
       ==> is_inner_space (s,inprod)
       ==> is_closed_by s (cop_add (cop_mul op1 op2) (cop_mul op2 op1)) /\
           is_closed_by s (cop_add (cop_mul op1 op2) (cop_mul op2 op1)) /\
           is_linear_cop (cop_add (cop_mul op1 op2) (cop_mul op2 op1)) /\
           is_linear_cop (cop_add (cop_mul op1 op2) (cop_mul op2 op1)) /\
           (!x y.
                x IN s /\ y IN s
                ==> inprod x
                    (cop_add (cop_mul op1 op2) (cop_mul op2 op1) y) =
                    inprod
                    (cop_add (cop_mul op1 op2) (cop_mul op2 op1) x)
                    y)) [30]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_HORN_TAC),29;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INNER_SPACE_THM; IS_SELF_ADJOINT]),30;
|miz});;

add_selfadjoint_thm ANTI_COMMUTATOR_SELF_ADJ;;

let NEG_SELF_ADJ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1552:4:NEG_SELF_ADJ:0" {miz|!(is:((?1838467->real^2)->bool)#((?1838467->real^2)->(?1838467->real^2)->real^2)) op. (is_inner_space is /\ is_linear_cop op /\ is_self_adjoint1 is op
==> is_self_adjoint1 is (--op)) by exec_tactic "ONCE_REWRITE_TAC[GSYM COP_SUB_LZERO] THEN SELF_ADJOINT_TAC";
|miz});;

add_selfadjoint_thm NEG_SELF_ADJ;;

let SCALAR_II_HERM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1559:4:SCALAR_II_HERM:0" {miz|!(s:(?1838537->real^2)->bool) inprod op. (is_inner_space (s,inprod) /\
is_linear_cop op /\
(forall x y. inprod (op x) y = --inprod x (op y)) /\
is_closed_by s op
==> is_self_adjoint1 (s,inprod) (ii % op))
proof
  (!(s :(?1838537->real^2)->bool).
   forall inprod op.
       is_inner_space (s,inprod) /\
       is_linear_cop op /\
       (forall x y. inprod (op x) y = --inprod x (op y)) /\
       (forall x. x IN s ==> op x IN s)
       ==> is_linear_cop (ii % op)) [sufficient] by LINEARITY_TAC;
qed by IMP_REWRITE_TAC
  [IS_SELF_ADJOINT;
  COP_SMUL_THM;
  IS_CLOSED_BY_COP_SMUL;
  is_closed_by;
  INNER_SPACE_IS_SUBSPACE;
  INPROD_LSMUL;
  INPROD_RSMUL;
  CNJ_II;
  COMPLEX_NEG_MUL2], sufficient;
|miz});;

add_selfadjoint_thm SCALAR_II_HERM;;

let COMMUTATOR_ANTI_HERM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1569:4:COMMUTATOR_ANTI_HERM:0" {miz|!(s:(?1838620->real^2)->bool) inprod op1 op2 x y. (is_inner_space (s,inprod) /\
(is_self_adjoint1 (s,inprod) op1 /\ is_self_adjoint1 (s,inprod) op2) /\
x IN s /\
y IN s
==> inprod ((op1 com op2) x) y = --inprod x ((op1 com op2) y)) by IMP_REWRITE_TAC
  [commutator;
  IS_SELF_ADJOINT;
  COP_MUL_THM;
  COP_SUB_THM;
  is_closed_by;
  INPROD_SUB_LDIST;
  INPROD_SUB_RDIST;
  COMPLEX_NEG_SUB];
|miz});;

add_selfadjoint_thm COMMUTATOR_ANTI_HERM;;

let II_COMMUTATOR_HERM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1578:4:II_COMMUTATOR_HERM:0" {miz|(!(is :((?1838690->real^2)->bool)#((?1838690->real^2)->(?1838690->real^2)->real^2)).
 !op1 op2.
     is_inner_space is /\
     is_self_adjoint1 is op1 /\
     is_self_adjoint1 is op2
     ==> is_self_adjoint1 is (cop_smul ii (commutator op1 op2))) [1]
proof
  (!(s :(?1838690->real^2)->bool).
   !inprod op1 op2.
       is_inner_space (s,inprod) /\
       ((!x. x IN s ==> op1 x IN s) /\
        is_linear_cop op1 /\
        (!x y.
             x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op1 x) y)) /\
       (!x. x IN s ==> op2 x IN s) /\
       is_linear_cop op2 /\
       (!x y. x IN s /\ y IN s ==> inprod x (op2 y) = inprod (op2 x) y)
       ==> is_linear_cop (cop_smul ii (commutator op1 op2))) [2]
    by LINEARITY_TAC;
  (!(s :(?1838690->real^2)->bool).
   !inprod op1 op2.
       is_inner_space (s,inprod) /\
       (is_closed_by s op1 /\
        is_linear_cop op1 /\
        (!x y.
             x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op1 x) y)) /\
       is_closed_by s op2 /\
       is_linear_cop op2 /\
       (!x y. x IN s /\ y IN s ==> inprod x (op2 y) = inprod (op2 x) y)
       ==> is_linear_cop (cop_smul ii (commutator op1 op2)) /\
           (!x y.
                x IN s /\ y IN s
                ==> (inprod (commutator op1 op2 x) y =
                     vector_neg (inprod x (commutator op1 op2 y)) /\
                     commutator op1 op2 x IN s) /\
                    commutator op1 op2 y IN s)) [3] by MIZ3_HOL_BRANCHES [] 1 (IMP_REWRITE_TAC
  [GIMP_IMP COMMUTATOR_ANTI_HERM;
  is_self_adjoint;
  is_hermitian;
  REWRITE_RULE [is_closed_by] IS_CLOSED_BY_COMMUTATOR;
  INNER_SPACE_IS_SUBSPACE;
  is_closed_by]),2;
  (!(s :(?1838690->real^2)->bool).
   !inprod op1 op2.
       is_inner_space (s,inprod) /\
       (is_closed_by s op1 /\
        is_linear_cop op1 /\
        (!x y.
             x IN s /\ y IN s ==> inprod x (op1 y) = inprod (op1 x) y)) /\
       is_closed_by s op2 /\
       is_linear_cop op2 /\
       (!x y. x IN s /\ y IN s ==> inprod x (op2 y) = inprod (op2 x) y)
       ==> is_linear_cop (cop_smul ii (commutator op1 op2)) /\
           (!x y.
                x IN s /\ y IN s
                ==> (inprod x (commutator op1 op2 y) =
                     vector_neg (inprod (commutator op1 op2 x) y) /\
                     commutator op1 op2 x IN s) /\
                    commutator op1 op2 y IN s)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [COMPLEX_FIELD (parse_term "x = --y <=> y = --x:complex")]),3;
  (!(s :(?1838690->real^2)->bool).
   !inprod op1 op2.
       is_inner_space (s,inprod) /\
       (is_inner_space (s,inprod)
        ==> is_closed_by s op1 /\
            is_closed_by s op1 /\
            is_linear_cop op1 /\
            is_linear_cop op1 /\
            (!x y.
                 x IN s /\ y IN s
                 ==> inprod x (op1 y) = inprod (op1 x) y)) /\
       (is_inner_space (s,inprod)
        ==> is_closed_by s op2 /\
            is_closed_by s op2 /\
            is_linear_cop op2 /\
            is_linear_cop op2 /\
            (!x y.
                 x IN s /\ y IN s
                 ==> inprod x (op2 y) = inprod (op2 x) y))
       ==> is_inner_space (s,inprod)
       ==> is_closed_by s (cop_smul ii (commutator op1 op2)) /\
           is_closed_by s (cop_smul ii (commutator op1 op2)) /\
           is_linear_cop (cop_smul ii (commutator op1 op2)) /\
           is_linear_cop (cop_smul ii (commutator op1 op2)) /\
           (!x y.
                x IN s /\ y IN s
                ==> inprod x (cop_smul ii (commutator op1 op2) y) =
                    inprod (cop_smul ii (commutator op1 op2) x) y)) [5] by MIZ3_HOL_BRANCHES [] 1 (IMP_REWRITE_TAC
  [COP_SMUL_THM;
  INPROD_RSMUL;
  INPROD_LSMUL;
  IS_CLOSED_BY_COMMUTATOR;
  IS_CLOSED_BY_COP_SMUL;
  CNJ_II;
  II_NZ;
  INNER_SPACE_IS_SUBSPACE;
  COMPLEX_MUL_LNEG;
  GSYM COMPLEX_MUL_RNEG;
  COMPLEX_EQ_MUL_LCANCEL]),4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INNER_SPACE_THM; IS_SELF_ADJOINT]),5;
|miz});;

add_selfadjoint_thm II_COMMUTATOR_HERM;;

let EXPEC_HERM_REAL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1593:4:EXPEC_HERM_REAL:0" {miz|!(s:(?1838705->real^2)->bool) inprod op state. (is_inner_space (s,inprod) /\
is_self_adjoint1 (s,inprod) op /\
state IN s
==> real (expectation inprod state op)) by IMP_REWRITE_TAC
  [IS_SELF_ADJOINT; expectation; is_closed_by; REAL_CNJ; INPROD_CNJ];
|miz});;

add_real_thms [EXPEC_HERM_REAL; REWRITE_RULE[expectation] EXPEC_HERM_REAL];;

let DEVIATION_HERM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1601:4:DEVIATION_HERM:0" {miz|!(s:(?1838786->real^2)->bool) inprod op state. (is_inner_space (s,inprod) /\
is_self_adjoint1 (s,inprod) op /\
state IN s
==> is_self_adjoint1 (s,inprod) (deviation inprod state op)) by exec_tactic "REWRITE_TAC[DEVIATION_ALT] THEN SELF_ADJOINT_TAC THEN ASM_MESON_TAC[]";
|miz});;

add_selfadjoint_thms [DEVIATION_HERM; REWRITE_RULE[deviation] DEVIATION_HERM];;

let VARIANCE_REAL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1608:4:VARIANCE_REAL:0" {miz|!(s:(?1838801->real^2)->bool) inprod op state. (is_inner_space (s,inprod) /\
state IN s /\
is_self_adjoint1 (s,inprod) op
==> real (variance inprod state op)) by exec_tactic "REWRITE_TAC[variance] THEN REAL_TAC THEN HINT_EXISTS_TAC\n  THEN SELF_ADJOINT_TAC";
|miz});;

add_real_thm VARIANCE_REAL;;


(* ------------------------------------------------------------------------- *)
(* EIGEN VALUES AND VECTORS                                                  *)
(* ------------------------------------------------------------------------- *)

let is_eigen_pair = new_definition
  `is_eigen_pair (op:cfun->cfun) (x,a) <=>
    is_linear_cop op ==> op x = a % x /\ ~(x = cfun_zero)`;;

let EIGEN_PAIR_SMUL = Miz3_inline.prove
  (`!op v x. is_eigen_pair op (x,v)
    ==> !a. ~(a = Cx(&0)) ==> is_eigen_pair op (a % x,v)`,
  ("@binding:Functionspaces/cfunspace.ml:1625:4:EIGEN_PAIR_SMUL:0", {miz|!(op:(?1838918->real^2)->?1838918->real^2) v x. (is_eigen_pair op (x,v)
==> (forall a. ~(a = Cx (&0)) ==> is_eigen_pair op (a % x,v))) by SIMP_TAC [is_eigen_pair; CFUN_ENTIRE; LINCOP_SMUL; CFUN_SMUL_SYM];
|miz}));;

let EIGEN_PAIR_ADD = Miz3_inline.prove
  (`!op v x y. is_eigen_pair op (x,v) /\ is_eigen_pair op (y,v)
        /\ ~(x + y = cfun_zero)
          ==> is_eigen_pair op (x+y,v)`,
  ("@binding:Functionspaces/cfunspace.ml:1630:4:EIGEN_PAIR_ADD:0", {miz|!(op:(?1838982->real^2)->?1838982->real^2) v x y. (is_eigen_pair op (x,v) /\
is_eigen_pair op (y,v) /\
~(x + y = cfun_zero)
==> is_eigen_pair op (x + y,v)) by SIMP_TAC [is_eigen_pair; LINCOP_ADD; CFUN_ADD_LDISTRIB];
|miz}));;

let EIGEN_SPACE_THM = Miz3_inline.prove
  (`!op. is_linear_cop op ==>
    !a. is_cfun_subspace ({ x | is_eigen_pair op (x,a) } UNION { cfun_zero })`,
  ("@binding:Functionspaces/cfunspace.ml:1636:4:EIGEN_SPACE_THM:0", {miz|!(op:(?1839030->real^2)->?1839030->real^2). (is_linear_cop op
==> (forall a.
         is_cfun_subspace
         ({x | is_eigen_pair op (x,a)} UNION {cfun_zero})))
proof
  now [branch]
    let op be (?1839030->real^2)->?1839030->real^2;
    let a a' be real^2;
    let x be ?1839030->real^2;
    assume is_linear_cop op [hyp];
    assume is_eigen_pair op (x,a) [hyp2];
    thus is_eigen_pair op (a' % x,a) \/ a' = Cx (&0) \/ x = cfun_zero by ASM_MESON_TAC [EIGEN_PAIR_SMUL; EIGEN_PAIR_ADD], hyp, hyp2;
  end;
  now [branch2]
    let op be (?1839030->real^2)->?1839030->real^2;
    let a be real^2;
    let x y be ?1839030->real^2;
    assume is_linear_cop op [hyp3];
    assume is_eigen_pair op (x,a) [hyp4];
    assume is_eigen_pair op (y,a) [hyp5];
    thus is_eigen_pair op (x + y,a) \/ x + y = cfun_zero by ASM_MESON_TAC [EIGEN_PAIR_SMUL; EIGEN_PAIR_ADD], hyp3, hyp4, hyp5;
  end;
  now [branch3]
    let op be (?1839030->real^2)->?1839030->real^2;
    let a be real^2;
    let x y be ?1839030->real^2;
    assume is_eigen_pair op (x,a) [hyp7];
    assume y = cfun_zero [hyp8];
    thus is_eigen_pair op (x + y,a) \/ x + y = cfun_zero by ASM_SIMP_TAC [CFUN_ADD_RID; CFUN_ADD_LID], hyp7, hyp8;
  end;
  now [branch4]
    let op be (?1839030->real^2)->?1839030->real^2;
    let a a' be real^2;
    let x be ?1839030->real^2;
    assume x = cfun_zero [hyp10];
    thus is_eigen_pair op (a' % x,a) \/ a' = Cx (&0) \/ x = cfun_zero by ASM_SIMP_TAC [CFUN_ADD_RID; CFUN_ADD_LID], hyp10;
  end;
  now [branch5]
    let op be (?1839030->real^2)->?1839030->real^2;
    let a be real^2;
    let x y be ?1839030->real^2;
    assume x = cfun_zero [hyp12];
    assume is_eigen_pair op (y,a) [hyp13];
    thus is_eigen_pair op (x + y,a) \/ x + y = cfun_zero by ASM_SIMP_TAC [CFUN_ADD_RID; CFUN_ADD_LID], hyp12, hyp13;
  end;
  now [branch6]
    let op be (?1839030->real^2)->?1839030->real^2;
    let a be real^2;
    let x y be ?1839030->real^2;
    assume x = cfun_zero [hyp15];
    assume y = cfun_zero [hyp16];
    thus is_eigen_pair op (x + y,a) \/ x + y = cfun_zero by ASM_SIMP_TAC [CFUN_ADD_RID; CFUN_ADD_LID], hyp15, hyp16;
  end;
  forall (op :(?1839030->real^2)->?1839030->real^2).
      is_linear_cop (op :(?1839030->real^2)->?1839030->real^2)
      ==> (forall a x.
               is_eigen_pair (op :(?1839030->real^2)->?1839030->real^2)
               (x,a) \/
               x = cfun_zero
               ==> (forall a'.
                        is_eigen_pair
                        (op :(?1839030->real^2)->?1839030->real^2)
                        (a' % x,a) \/
                        a' = Cx (&0) \/
                        x = cfun_zero) /\
                   (forall y.
                        is_eigen_pair
                        (op :(?1839030->real^2)->?1839030->real^2)
                        (y,a) \/
                        y = cfun_zero
                        ==> is_eigen_pair
                            (op :(?1839030->real^2)->?1839030->real^2)
                            (x + y,a) \/
                            x + y = cfun_zero)) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6;
qed by SIMP_TAC [is_cfun_subspace; IN_ELIM_THM; IN_UNION; IN_SING; CFUN_ENTIRE], sufficient;
|miz}));;

let is_eigen_val = new_definition
  `is_eigen_val (op:cfun->cfun) a <=> ?x. is_eigen_pair op (x,a)`;;

let is_eigen_fun = new_definition
  `is_eigen_fun (op:cfun->cfun) x <=> ?a. is_eigen_pair op (x,a)`;;



(*****************************************************************************)
(* Unbounded   Operators                                                     *)
(*****************************************************************************)


(*****************************************************************************)
(*           Linear Operators                                                *)
(*****************************************************************************)


let is_unbounded_linear_cop = new_definition
  `is_unbounded_linear_cop s (op:cop) <=> is_cfun_subspace s /\
    !x y. x IN s /\ y IN s ==> op (x + y) = op x + op y /\
                !a. op (a % x) = a % (op x)`;;

let ULINCOP_SUBSPACE = Miz3_inline.prove(`!op s.
 is_unbounded_linear_cop s op
   ==> is_cfun_subspace s`,
  ("@binding:Functionspaces/cfunspace.ml:1666:4:ULINCOP_SUBSPACE:0", {miz|!(op:(?1839159->real^2)->?1839160->real^2) s. (is_unbounded_linear_cop s op ==> is_cfun_subspace s) by MESON_TAC [is_unbounded_linear_cop];
|miz}));;


let ULINCOP_SMUL = Miz3_inline.prove(`!op s a x.
 is_unbounded_linear_cop s op /\ x IN s
   ==> op (a % x) = a % op x`,
  ("@binding:Functionspaces/cfunspace.ml:1672:4:ULINCOP_SMUL:0", {miz|!(op:(?1839206->real^2)->?1839209->real^2) s a x. (is_unbounded_linear_cop s op /\ x IN s ==> op (a % x) = a % op x) by MESON_TAC [is_unbounded_linear_cop];
|miz}));;

let ULINCOP_ADD = Miz3_inline.prove
  (`!op s x y. is_unbounded_linear_cop s op /\ x IN s /\ y IN s
   ==> op (x + y) = op x + op y`,
  ("@binding:Functionspaces/cfunspace.ml:1677:4:ULINCOP_ADD:0", {miz|!(op:(?1839263->real^2)->?1839266->real^2) s x y. (is_unbounded_linear_cop s op /\ x IN s /\ y IN s
==> op (x + y) = op x + op y) by SIMP_TAC [is_unbounded_linear_cop];
|miz}));;

let ULINCOP_SUBSPACE = Miz3_inline.prove
  (`!op s. is_unbounded_linear_cop s op
   ==> is_cfun_subspace s`,
  ("@binding:Functionspaces/cfunspace.ml:1682:4:ULINCOP_SUBSPACE:0", {miz|!(op:(?1839286->real^2)->?1839287->real^2) s. (is_unbounded_linear_cop s op ==> is_cfun_subspace s) by SIMP_TAC [is_unbounded_linear_cop];
|miz}));;

let ULINCOP_SUB = Miz3_inline.prove
  (`!x y op s.  is_unbounded_linear_cop s op /\
  x IN s /\ y IN s
   ==> op (x - y) = op x - op y`,
  ("@binding:Functionspaces/cfunspace.ml:1687:4:ULINCOP_SUB:0", {miz|!x y (op:(?1839337->real^2)->?1839340->real^2) s. (is_unbounded_linear_cop s op /\ x IN s /\ y IN s
==> op (x - y) = op x - op y)
proof
  forall x y (op :(?1839337->real^2)->?1839340->real^2) s.
      is_unbounded_linear_cop s
      (op :(?1839337->real^2)->?1839340->real^2) /\
      x IN s /\
      y IN s
      ==> (op :(?1839337->real^2)->?1839340->real^2) x +
          (op :(?1839337->real^2)->?1839340->real^2) (--Cx (&1) % y) =
          (op :(?1839337->real^2)->?1839340->real^2) x +
          --Cx (&1) % (op :(?1839337->real^2)->?1839340->real^2) y [sufficient] by ASM_MESON_TAC [ULINCOP_SMUL];
qed by IMP_REWRITE_TAC
  [CFUN_SUBSPACE_SMUL;
  ULINCOP_SUBSPACE;
  ULINCOP_ADD;
  CFUN_SUB_NEG;
  GSYM CFUN_SMUL_LID_NEG], sufficient;
|miz}));;

let ULINCOP_ZERO = Miz3_inline.prove
  (`!op s. is_unbounded_linear_cop s op  ==>
    op cfun_zero = cfun_zero`,
  ("@binding:Functionspaces/cfunspace.ml:1695:4:ULINCOP_ZERO:0", {miz|!(op:(?1839368->real^2)->?1839369->real^2) s. (is_unbounded_linear_cop s op ==> op cfun_zero = cfun_zero)
proof
  forall (op :(?1839368->real^2)->?1839369->real^2) s.
      is_unbounded_linear_cop s
      (op :(?1839368->real^2)->?1839369->real^2)
      ==> (op :(?1839368->real^2)->?1839369->real^2)
          (Cx (&0) % cfun_zero) =
          Cx (&0) % cfun_zero [sufficient] by MESON_TAC
    [ULINCOP_SMUL; CFUN_SMUL_LZERO; CFUN_SUBSPACE_ZERO; ULINCOP_SUBSPACE];
qed by ONCE_REWRITE_TAC [GSYM (Pa.SPEC "cfun_zero" CFUN_SMUL_LZERO)], sufficient;
|miz}));;

let SUBSPACE_INTER = Miz3_inline.prove
(`!s1 s2. is_cfun_subspace s1 /\ is_cfun_subspace s2 ==>
     is_cfun_subspace (s1 INTER s2)`,
         ("@binding:Functionspaces/cfunspace.ml:1701:4:SUBSPACE_INTER:0", {miz|!(s1:(?1839386->real^2)->bool) s2. (is_cfun_subspace s1 /\ is_cfun_subspace s2
==> is_cfun_subspace (s1 INTER s2)) by SIMP_TAC [is_cfun_subspace; INTER; IN_ELIM_THM];
|miz}));;

let CFUN_ADD_AC = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1706:4:CFUN_ADD_AC:0" {miz|!(m:A->real^2) n p. (m + n = n + m /\ (m + n) + p = m + n + p /\ m + n + p = n + m + p) by CFUN_ARITH;
|miz});;

let ADD_ULINCOP = Miz3_inline.prove
        (`!s1 s2 op1 op2. is_unbounded_linear_cop s1 op1
        /\ is_unbounded_linear_cop s2 op2
                ==> is_unbounded_linear_cop (s1 INTER s2) (op1+op2)`,
                ("@binding:Functionspaces/cfunspace.ml:1709:4:ADD_ULINCOP:0", {miz|!s1 s2 (op1:(?1839547->real^2)->?1839548->real^2) op2. (is_unbounded_linear_cop s1 op1 /\ is_unbounded_linear_cop s2 op2
==> is_unbounded_linear_cop (s1 INTER s2) (op1 + op2)) by (SIMP_TAC
  [is_unbounded_linear_cop;
  SUBSPACE_INTER;
  IN_INTER;
  CFUN_ADD_AC;
  COP_ADD_THM] THEN MESON_TAC [CFUN_ADD_LDISTRIB]);
|miz}));;

let SMUL_ULINCOP = Miz3_inline.prove
        (`!s op a. is_unbounded_linear_cop s op
                ==> is_unbounded_linear_cop s  (a%op)`,
                ("@binding:Functionspaces/cfunspace.ml:1717:4:SMUL_ULINCOP:0", {miz|!s (op:(?1839578->real^2)->?1839579->real^2) a. (is_unbounded_linear_cop s op ==> is_unbounded_linear_cop s (a % op)) by (SIMP_TAC
  [is_unbounded_linear_cop; COP_TO_CFUN; COP_ADD_THM; CFUN_ADD_LDISTRIB] THEN MESON_TAC [COMPLEX_MUL_SYM; CFUN_SMUL_DISTRIB]);
|miz}));;

let SUB_ULINCOP = Miz3_inline.prove
        (`!s1 s2 op1 op2. is_unbounded_linear_cop s1 op1
        /\ is_unbounded_linear_cop s2 op2
                ==> is_unbounded_linear_cop (s1 INTER s2) (op1-op2)`,
                ("@binding:Functionspaces/cfunspace.ml:1723:4:SUB_ULINCOP:0", {miz|!s1 s2 (op1:(?1839623->real^2)->?1839624->real^2) op2. (is_unbounded_linear_cop s1 op1 /\ is_unbounded_linear_cop s2 op2
==> is_unbounded_linear_cop (s1 INTER s2) (op1 - op2)) by IMP_REWRITE_TAC
  [ADD_ULINCOP;
  REWRITE_RULE [CNJ_CX] (SPEC_V ("a", "Cx x") SMUL_ULINCOP);
  COP_SUB;
  GSYM COP_SMUL_LID_NEG;
  GSYM CX_NEG];
|miz}));;


let I_ULINCOP = Miz3_inline.prove
        (`!s1. is_cfun_subspace s1 ==> is_unbounded_linear_cop s1 I`,
        ("@binding:Functionspaces/cfunspace.ml:1732:4:I_ULINCOP:0", {miz|!(s1:(?1839639->real^2)->bool). (is_cfun_subspace s1 ==> is_unbounded_linear_cop s1 I) by REWRITE_TAC [is_unbounded_linear_cop; I_THM];
|miz}));;

let MUL_LEMMA = Miz3_inline.prove
(`!s1 s2 op2. is_cfun_subspace s1 /\
 is_unbounded_linear_cop s2 op2 ==>
  is_cfun_subspace {x| x IN s2 /\ op2 x IN s1}`,
  ("@binding:Functionspaces/cfunspace.ml:1736:4:MUL_LEMMA:0", {miz|!(s1:(?1839659->real^2)->bool) (s2:(?1839662->real^2)->bool) op2. (is_cfun_subspace s1 /\ is_unbounded_linear_cop s2 op2
==> is_cfun_subspace {x | x IN s2 /\ op2 x IN s1})
proof
  let s1 be (?1839659->real^2)->bool;
  let s2 be (?1839662->real^2)->bool;
  let op2 be (?1839662->real^2)->?1839659->real^2;
  assume is_cfun_subspace s1 /\ is_unbounded_linear_cop s2 op2 [hyp];
  is_cfun_subspace s1 [part] by MESON_TAC, hyp;
  is_unbounded_linear_cop s2 op2 [part2] by MESON_TAC, hyp;
  (cfun_zero IN s2 /\ op2 cfun_zero IN s1) /\
  (forall x.
       x IN s2 /\ op2 x IN s1
       ==> (forall a. a % x IN s2 /\ op2 (a % x) IN s1) /\
           (forall y.
                y IN s2 /\ op2 y IN s1
                ==> x + y IN s2 /\ op2 (x + y) IN s1)) [sufficient] by IMP_REWRITE_TAC
    [ULINCOP_SMUL;
    ULINCOP_SUBSPACE;
    CFUN_SUBSPACE_SMUL;
    CFUN_SUBSPACE_ADD;
    ULINCOP_ADD;
    CFUN_SUBSPACE_ZERO;
    ULINCOP_ZERO], part, part2;
qed by REWRITE_TAC [is_cfun_subspace; IN_ELIM_THM], sufficient;
|miz});
  );;

let MUL_ULINCOP = Miz3_inline.prove
        (`!s1 s2 op1 op2. is_unbounded_linear_cop s1 op1
        /\ is_unbounded_linear_cop s2 op2
                ==> is_unbounded_linear_cop {x| x IN s2 /\ op2 x IN s1} (op1**op2)`,
                ("@binding:Functionspaces/cfunspace.ml:1745:4:MUL_ULINCOP:0", {miz|!s1 (s2:(?1839747->real^2)->bool) (op1:(?1839746->real^2)->?1839748->real^2) op2. (is_unbounded_linear_cop s1 op1 /\ is_unbounded_linear_cop s2 op2
==> is_unbounded_linear_cop {x | x IN s2 /\ op2 x IN s1} (op1 ** op2))
proof
  let s1 be (?1839746->real^2)->bool;
  let s2 be (?1839747->real^2)->bool;
  let op1 be (?1839746->real^2)->?1839748->real^2;
  let op2 be (?1839747->real^2)->?1839746->real^2;
  assume is_unbounded_linear_cop s1 op1 /\ is_unbounded_linear_cop s2 op2 [hyp];
  is_unbounded_linear_cop s1 op1 [part] by MESON_TAC, hyp;
  is_unbounded_linear_cop s2 op2 [part2] by MESON_TAC, hyp;
  is_cfun_subspace s1 /\
  (forall x y.
       x IN s1 /\ y IN s1
       ==> op1 (x + y) = op1 x + op1 y /\
           (forall a. op1 (a % x) = a % op1 x))
  ==> is_cfun_subspace s2 /\
      (forall x y.
           x IN s2 /\ y IN s2
           ==> op2 (x + y) = op2 x + op2 y /\
               (forall a. op2 (a % x) = a % op2 x))
  ==> (forall x y.
           (x IN s2 /\ op2 x IN s1) /\ y IN s2 /\ op2 y IN s1
           ==> (forall a. op1 (op2 (a % x)) = a % op1 (op2 x))) [sufficient5] by ASM_MESON_TAC [COMPLEX_MUL_SYM; CFUN_SMUL_DISTRIB];
  is_unbounded_linear_cop s1 op1
  ==> is_unbounded_linear_cop s2 op2
  ==> (forall x y.
           x IN {x | x IN s2 /\ op2 x IN s1} /\
           y IN {x | x IN s2 /\ op2 x IN s1}
           ==> (op1 ** op2) (x + y) = (op1 ** op2) x + (op1 ** op2) y /\
               (forall a. (op1 ** op2) (a % x) = a % (op1 ** op2) x)) [sufficient4] by SIMP_TAC
    [is_unbounded_linear_cop;
    COP_TO_CFUN;
    COP_ADD_THM;
    CFUN_ADD_LDISTRIB;
    IN_ELIM_THM], sufficient5;
  is_unbounded_linear_cop s2 op2
  ==> (forall x y.
           x IN {x | x IN s2 /\ op2 x IN s1} /\
           y IN {x | x IN s2 /\ op2 x IN s1}
           ==> (op1 ** op2) (x + y) = (op1 ** op2) x + (op1 ** op2) y /\
               (forall a. (op1 ** op2) (a % x) = a % (op1 ** op2) x)) [sufficient3] by MATCH_MP_TAC, sufficient4, part;
  forall x y.
      x IN {x | x IN s2 /\ op2 x IN s1} /\
      y IN {x | x IN s2 /\ op2 x IN s1}
      ==> (op1 ** op2) (x + y) = (op1 ** op2) x + (op1 ** op2) y /\
          (forall a. (op1 ** op2) (a % x) = a % (op1 ** op2) x) [sufficient2] by MATCH_MP_TAC, sufficient3, part2;
  is_cfun_subspace {x | x IN s2 /\ op2 x IN s1} /\
  (forall x y.
       x IN {x | x IN s2 /\ op2 x IN s1} /\
       y IN {x | x IN s2 /\ op2 x IN s1}
       ==> (op1 ** op2) (x + y) = (op1 ** op2) x + (op1 ** op2) y /\
           (forall a. (op1 ** op2) (a % x) = a % (op1 ** op2) x)) [sufficient] by IMP_REWRITE_TAC [MUL_LEMMA; ULINCOP_SUBSPACE], part, part2, sufficient2;
qed by REWRITE_TAC [is_unbounded_linear_cop], sufficient;
|miz}));;

let ulinearity_thms = ref [];;
let add_ulinearity_thm thm =
  let thm = GIMP_IMP thm in
  ulinearity_thms := thm :: !ulinearity_thms;
  let eta_thm = SIMP_RULE[ETA_AX] thm in
  if (not (equals_thm thm eta_thm))
  then ulinearity_thms := eta_thm :: !ulinearity_thms;;
let add_ulinearity_thms = List.iter add_ulinearity_thm;;

add_ulinearity_thms [ADD_ULINCOP;SUB_ULINCOP;SMUL_ULINCOP;MUL_ULINCOP;
  REWRITE_RULE[cop_smul] SMUL_ULINCOP];;

let ULINEARITY_TAC g =
  let MATCH_MP_TAC x y = MATCH_MP_TAC x y in
  let TRY_LINEARITY_THM = ASM (MAP_FIRST (fun x ->
    MATCH_ACCEPT_TAC x ORELSE MATCH_MP_TAC x)) !ulinearity_thms in
  let LOOP = TRY_LINEARITY_THM ORELSE (SIMP_TAC[ETA_AX] THEN TRY_LINEARITY_THM)
    ORELSE (ASM_SIMP_TAC[] THEN NO_TAC) in
  (REPEAT STRIP_TAC THEN CHANGED_TAC (REPEAT (LOOP THEN REPEAT CONJ_TAC))) g;;

let COMMUTAOR_ULINCOP = Miz3_inline.prove

(`!op1 s1 op2 s2.
   is_unbounded_linear_cop s1 op1 /\ is_unbounded_linear_cop s2 op2
        ==> is_unbounded_linear_cop  ({x|x IN s2 /\ op2 x IN s1}
               INTER {x|x IN s1 /\ op1 x IN s2}) (commutator op1 op2)`,
        ("@binding:Functionspaces/cfunspace.ml:1776:4:COMMUTAOR_ULINCOP:0", {miz|!(op1:(?1839832->real^2)->?1839832->real^2) s1 op2 s2. (is_unbounded_linear_cop s1 op1 /\ is_unbounded_linear_cop s2 op2
==> is_unbounded_linear_cop
    ({x | x IN s2 /\ op2 x IN s1} INTER {x | x IN s1 /\ op1 x IN s2})
    (op1 com op2)) by (REWRITE_TAC [commutator] THEN ULINEARITY_TAC);
|miz}));;

(*****************************************************************************)
(* Adjoints of Unbounded Linear Operators                                    *)
(*****************************************************************************)

let is_hermitian_unbounded = new_definition
  `is_hermitian_unbounded ((s,inprod):inner_space) s1 s2 op1 op2 <=>
    is_inner_space (s,inprod) ==>
       s1 SUBSET s /\ s2 SUBSET s /\
           is_unbounded_linear_cop s1 op1 /\ is_unbounded_linear_cop s2 op2 /\
           (!x. x IN s1 ==> op1 x IN s) /\ (!x. x IN s2 ==> op2 x IN s)
      /\ (!x y. x IN s2 /\ y IN s1  ==> inprod x (op1 y) = inprod (op2 x) y)`;;


let ADD_HERM_UNBOUNDED = Miz3_inline.prove
(`!op1 op2 op3 op4 s1 s2 s3 s4 s inprod.
  is_hermitian_unbounded ((s,inprod):inner_space) s1 s2 op1 op2 /\
        is_hermitian_unbounded ((s,inprod):inner_space) s3 s4 op3 op4
        ==> is_hermitian_unbounded (
          (s,inprod):inner_space) (s1 INTER s3)  (s2 INTER s4) (op1+op3) (op2+op4)`,
        ("@binding:Functionspaces/cfunspace.ml:1797:4:ADD_HERM_UNBOUNDED:0", {miz|!(op1:(A->real^2)->A->real^2) op2 op3 op4 s1 s2 s3 s4 s inprod. (is_hermitian_unbounded (s,inprod) s1 s2 op1 op2 /\
is_hermitian_unbounded (s,inprod) s3 s4 op3 op4
==> is_hermitian_unbounded (s,inprod) (s1 INTER s3) (s2 INTER s4)
    (op1 + op3)
    (op2 + op4))
proof
  now [branch]
    let s4 s2 s1 s3 s be (A->real^2)->bool;
    let op3 op4 op1 op2 be (A->real^2)->A->real^2;
    let inprod be (A->real^2)->(A->real^2)->real^2;
    assume is_inner_space (s,inprod)
    ==> s1 SUBSET s /\
        s2 SUBSET s /\
        is_unbounded_linear_cop s1 op1 /\
        is_unbounded_linear_cop s2 op2 /\
        (forall x. x IN s1 ==> op1 x IN s) /\
        (forall x. x IN s2 ==> op2 x IN s) /\
        (forall x y.
             x IN s2 /\ y IN s1 ==> inprod x (op1 y) = inprod (op2 x) y) [hyp];
    assume is_inner_space (s,inprod)
    ==> s3 SUBSET s /\
        s4 SUBSET s /\
        is_unbounded_linear_cop s3 op3 /\
        is_unbounded_linear_cop s4 op4 /\
        (forall x. x IN s3 ==> op3 x IN s) /\
        (forall x. x IN s4 ==> op4 x IN s) /\
        (forall x y.
             x IN s4 /\ y IN s3 ==> inprod x (op3 y) = inprod (op4 x) y) [hyp2];
    assume is_inner_space (s,inprod) [hyp3];
    thus s1 INTER s3 SUBSET s by ASSUM_LIST SET_TAC, hyp, hyp2, hyp3;
  end;
  now [branch2]
    let s3 s1 s2 s4 s be (A->real^2)->bool;
    let op3 op4 op1 op2 be (A->real^2)->A->real^2;
    let inprod be (A->real^2)->(A->real^2)->real^2;
    assume is_inner_space (s,inprod)
    ==> s1 SUBSET s /\
        s2 SUBSET s /\
        is_unbounded_linear_cop s1 op1 /\
        is_unbounded_linear_cop s2 op2 /\
        (forall x. x IN s1 ==> op1 x IN s) /\
        (forall x. x IN s2 ==> op2 x IN s) /\
        (forall x y.
             x IN s2 /\ y IN s1 ==> inprod x (op1 y) = inprod (op2 x) y) [hyp4];
    assume is_inner_space (s,inprod)
    ==> s3 SUBSET s /\
        s4 SUBSET s /\
        is_unbounded_linear_cop s3 op3 /\
        is_unbounded_linear_cop s4 op4 /\
        (forall x. x IN s3 ==> op3 x IN s) /\
        (forall x. x IN s4 ==> op4 x IN s) /\
        (forall x y.
             x IN s4 /\ y IN s3 ==> inprod x (op3 y) = inprod (op4 x) y) [hyp5];
    assume is_inner_space (s,inprod) [hyp6];
    thus s2 INTER s4 SUBSET s by ASSUM_LIST SET_TAC, hyp4, hyp5, hyp6;
  end;
  now [branch3]
    let s4 s s2 s1 s3 be (A->real^2)->bool;
    let op4 op2 op1 op3 be (A->real^2)->A->real^2;
    let inprod be (A->real^2)->(A->real^2)->real^2;
    assume is_inner_space (s,inprod)
    ==> s1 SUBSET s /\
        s2 SUBSET s /\
        is_unbounded_linear_cop s1 op1 /\
        is_unbounded_linear_cop s2 op2 /\
        (forall x. x IN s1 ==> op1 x IN s) /\
        (forall x. x IN s2 ==> op2 x IN s) /\
        (forall x y.
             x IN s2 /\ y IN s1 ==> inprod x (op1 y) = inprod (op2 x) y) [hyp7];
    assume is_inner_space (s,inprod)
    ==> s3 SUBSET s /\
        s4 SUBSET s /\
        is_unbounded_linear_cop s3 op3 /\
        is_unbounded_linear_cop s4 op4 /\
        (forall x. x IN s3 ==> op3 x IN s) /\
        (forall x. x IN s4 ==> op4 x IN s) /\
        (forall x y.
             x IN s4 /\ y IN s3 ==> inprod x (op3 y) = inprod (op4 x) y) [hyp8];
    assume is_inner_space (s,inprod) [hyp9];
    thus is_unbounded_linear_cop (s1 INTER s3) (op1 + op3) by ASM_SIMP_TAC [ADD_ULINCOP], hyp7, hyp8, hyp9;
  end;
  now [branch4]
    let s3 s s1 s2 s4 be (A->real^2)->bool;
    let op3 op1 op2 op4 be (A->real^2)->A->real^2;
    let inprod be (A->real^2)->(A->real^2)->real^2;
    assume is_inner_space (s,inprod)
    ==> s1 SUBSET s /\
        s2 SUBSET s /\
        is_unbounded_linear_cop s1 op1 /\
        is_unbounded_linear_cop s2 op2 /\
        (forall x. x IN s1 ==> op1 x IN s) /\
        (forall x. x IN s2 ==> op2 x IN s) /\
        (forall x y.
             x IN s2 /\ y IN s1 ==> inprod x (op1 y) = inprod (op2 x) y) [hyp10];
    assume is_inner_space (s,inprod)
    ==> s3 SUBSET s /\
        s4 SUBSET s /\
        is_unbounded_linear_cop s3 op3 /\
        is_unbounded_linear_cop s4 op4 /\
        (forall x. x IN s3 ==> op3 x IN s) /\
        (forall x. x IN s4 ==> op4 x IN s) /\
        (forall x y.
             x IN s4 /\ y IN s3 ==> inprod x (op3 y) = inprod (op4 x) y) [hyp11];
    assume is_inner_space (s,inprod) [hyp12];
    thus is_unbounded_linear_cop (s2 INTER s4) (op2 + op4) by ASM_SIMP_TAC [ADD_ULINCOP], hyp10, hyp11, hyp12;
  end;
  now [branch5]
    let s4 s3 s2 s1 s be (A->real^2)->bool;
    let op4 op2 op1 op3 be (A->real^2)->A->real^2;
    let inprod be (A->real^2)->(A->real^2)->real^2;
    let x be A->real^2;
    assume is_inner_space (s,inprod)
    ==> s1 SUBSET s /\
        s2 SUBSET s /\
        is_unbounded_linear_cop s1 op1 /\
        is_unbounded_linear_cop s2 op2 /\
        (forall x. x IN s1 ==> op1 x IN s) /\
        (forall x. x IN s2 ==> op2 x IN s) /\
        (forall x y.
             x IN s2 /\ y IN s1 ==> inprod x (op1 y) = inprod (op2 x) y) [hyp13];
    assume is_inner_space (s,inprod)
    ==> s3 SUBSET s /\
        s4 SUBSET s /\
        is_unbounded_linear_cop s3 op3 /\
        is_unbounded_linear_cop s4 op4 /\
        (forall x. x IN s3 ==> op3 x IN s) /\
        (forall x. x IN s4 ==> op4 x IN s) /\
        (forall x y.
             x IN s4 /\ y IN s3 ==> inprod x (op3 y) = inprod (op4 x) y) [hyp14];
    assume is_inner_space (s,inprod) [hyp15];
    assume x IN s1 [hyp16];
    assume x IN s3 [hyp17];
    thus (op1 + op3) x IN s by (REWRITE_TAC [COP_ADD_THM] THEN ASM_MESON_TAC [INNER_SPACE_ADD; SUBSET]), hyp13, hyp14, hyp15, hyp16, hyp17;
  end;
  now [branch6]
    let s4 s3 s2 s1 s be (A->real^2)->bool;
    let op3 op1 op2 op4 be (A->real^2)->A->real^2;
    let inprod be (A->real^2)->(A->real^2)->real^2;
    let x be A->real^2;
    assume is_inner_space (s,inprod)
    ==> s1 SUBSET s /\
        s2 SUBSET s /\
        is_unbounded_linear_cop s1 op1 /\
        is_unbounded_linear_cop s2 op2 /\
        (forall x. x IN s1 ==> op1 x IN s) /\
        (forall x. x IN s2 ==> op2 x IN s) /\
        (forall x y.
             x IN s2 /\ y IN s1 ==> inprod x (op1 y) = inprod (op2 x) y) [hyp18];
    assume is_inner_space (s,inprod)
    ==> s3 SUBSET s /\
        s4 SUBSET s /\
        is_unbounded_linear_cop s3 op3 /\
        is_unbounded_linear_cop s4 op4 /\
        (forall x. x IN s3 ==> op3 x IN s) /\
        (forall x. x IN s4 ==> op4 x IN s) /\
        (forall x y.
             x IN s4 /\ y IN s3 ==> inprod x (op3 y) = inprod (op4 x) y) [hyp19];
    assume is_inner_space (s,inprod) [hyp20];
    assume x IN s2 [hyp21];
    assume x IN s4 [hyp22];
    thus (op2 + op4) x IN s by (REWRITE_TAC [COP_ADD_THM] THEN ASM_MESON_TAC [INNER_SPACE_ADD; SUBSET]), hyp18, hyp19, hyp20, hyp21, hyp22;
  end;
  now [branch7]
    let s4 s3 s s2 s1 be (A->real^2)->bool;
    let op1 op3 op2 op4 be (A->real^2)->A->real^2;
    let inprod be (A->real^2)->(A->real^2)->real^2;
    let x y be A->real^2;
    assume is_inner_space (s,inprod)
    ==> s1 SUBSET s /\
        s2 SUBSET s /\
        is_unbounded_linear_cop s1 op1 /\
        is_unbounded_linear_cop s2 op2 /\
        (forall x. x IN s1 ==> op1 x IN s) /\
        (forall x. x IN s2 ==> op2 x IN s) /\
        (forall x y.
             x IN s2 /\ y IN s1 ==> inprod x (op1 y) = inprod (op2 x) y) [hyp23];
    assume is_inner_space (s,inprod)
    ==> s3 SUBSET s /\
        s4 SUBSET s /\
        is_unbounded_linear_cop s3 op3 /\
        is_unbounded_linear_cop s4 op4 /\
        (forall x. x IN s3 ==> op3 x IN s) /\
        (forall x. x IN s4 ==> op4 x IN s) /\
        (forall x y.
             x IN s4 /\ y IN s3 ==> inprod x (op3 y) = inprod (op4 x) y) [hyp24];
    assume is_inner_space (s,inprod) [hyp25];
    assume x IN s2 [hyp26];
    assume x IN s4 [hyp27];
    assume y IN s1 [hyp28];
    assume y IN s3 [hyp29];
    thus inprod x ((op1 + op3) y) = inprod ((op2 + op4) x) y by (IMP_REWRITE_TAC [COP_ADD_THM; INPROD_ADD_RDIST; INPROD_ADD_LDIST] THEN ASM_MESON_TAC [INNER_SPACE_ADD; SUBSET]), hyp23, hyp24, hyp25, hyp26, hyp27, hyp28, hyp29;
  end;
  forall op1 op2 op3 op4 s1 s2 s3 s4 (s :(A->real^2)->bool) inprod.
      (is_inner_space ((s :(A->real^2)->bool),inprod)
       ==> s1 SUBSET (s :(A->real^2)->bool) /\
           s2 SUBSET (s :(A->real^2)->bool) /\
           is_unbounded_linear_cop s1 op1 /\
           is_unbounded_linear_cop s2 op2 /\
           (forall x. x IN s1 ==> op1 x IN (s :(A->real^2)->bool)) /\
           (forall x. x IN s2 ==> op2 x IN (s :(A->real^2)->bool)) /\
           (forall x y.
                x IN s2 /\ y IN s1
                ==> inprod x (op1 y) = inprod (op2 x) y)) /\
      (is_inner_space ((s :(A->real^2)->bool),inprod)
       ==> s3 SUBSET (s :(A->real^2)->bool) /\
           s4 SUBSET (s :(A->real^2)->bool) /\
           is_unbounded_linear_cop s3 op3 /\
           is_unbounded_linear_cop s4 op4 /\
           (forall x. x IN s3 ==> op3 x IN (s :(A->real^2)->bool)) /\
           (forall x. x IN s4 ==> op4 x IN (s :(A->real^2)->bool)) /\
           (forall x y.
                x IN s4 /\ y IN s3
                ==> inprod x (op3 y) = inprod (op4 x) y))
      ==> is_inner_space ((s :(A->real^2)->bool),inprod)
      ==> s1 INTER s3 SUBSET (s :(A->real^2)->bool) /\
          s2 INTER s4 SUBSET (s :(A->real^2)->bool) /\
          is_unbounded_linear_cop (s1 INTER s3) (op1 + op3) /\
          is_unbounded_linear_cop (s2 INTER s4) (op2 + op4) /\
          (forall x.
               x IN s1 /\ x IN s3
               ==> (op1 + op3) x IN (s :(A->real^2)->bool)) /\
          (forall x.
               x IN s2 /\ x IN s4
               ==> (op2 + op4) x IN (s :(A->real^2)->bool)) /\
          (forall x y.
               (x IN s2 /\ x IN s4) /\ y IN s1 /\ y IN s3
               ==> inprod x ((op1 + op3) y) = inprod ((op2 + op4) x) y) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6, branch7;
qed by REWRITE_TAC [is_hermitian_unbounded; IN_INTER], sufficient;
|miz}));;

let SMUL_HERM_UNBOUNDED = Miz3_inline.prove
  (`!a op1 op2 op3 op4 s1 s2 s3 s4 s inprod.
    is_hermitian_unbounded ((s,inprod):inner_space) s1 s2 op1 op2
      ==> is_hermitian_unbounded ((s,inprod):inner_space) s1 s2 (a % op1) (cnj a % op2)`,
  ("@binding:Functionspaces/cfunspace.ml:1813:4:SMUL_HERM_UNBOUNDED:0", {miz|!a (op1:(A->real^2)->A->real^2) op2 (op3:?1840043) (op4:?1840047) s1 s2 (s3:?1840059) (s4:?1840063) s inprod. (is_hermitian_unbounded (s,inprod) s1 s2 op1 op2
==> is_hermitian_unbounded (s,inprod) s1 s2 (a % op1) (cnj a % op2))
proof
  now [branch]
    let s2 s1 s be (A->real^2)->bool;
    let inprod be (A->real^2)->(A->real^2)->real^2;
    let op2 op1 be (A->real^2)->A->real^2;
    let a be real^2;
    let x be A->real^2;
    assume is_inner_space (s,inprod)
    ==> s1 SUBSET s /\
        s2 SUBSET s /\
        is_unbounded_linear_cop s1 op1 /\
        is_unbounded_linear_cop s2 op2 /\
        (forall x. x IN s1 ==> op1 x IN s) /\
        (forall x. x IN s2 ==> op2 x IN s) /\
        (forall x y.
             x IN s2 /\ y IN s1 ==> inprod x (op1 y) = inprod (op2 x) y) [hyp];
    assume is_inner_space (s,inprod) [hyp2];
    assume x IN s1 [hyp3];
    thus (a % op1) x IN s
    proof
      op1 x IN s [sufficient2] by ASM_MESON_TAC [INNER_SPACE_SMUL; SUBSET; COP_TO_CFUN], hyp, hyp2, hyp3;
    qed by IMP_REWRITE_TAC
      [INPROD_LSMUL;
      INPROD_RSMUL;
      CNJ_CNJ;
      INNER_SPACE_SMUL;
      SUBSET;
      COP_TO_CFUN], hyp, hyp2, hyp3, sufficient2;
  end;
  now [branch2]
    let s2 s1 s be (A->real^2)->bool;
    let op1 op2 be (A->real^2)->A->real^2;
    let inprod be (A->real^2)->(A->real^2)->real^2;
    let a be real^2;
    let x be A->real^2;
    assume is_inner_space (s,inprod)
    ==> s1 SUBSET s /\
        s2 SUBSET s /\
        is_unbounded_linear_cop s1 op1 /\
        is_unbounded_linear_cop s2 op2 /\
        (forall x. x IN s1 ==> op1 x IN s) /\
        (forall x. x IN s2 ==> op2 x IN s) /\
        (forall x y.
             x IN s2 /\ y IN s1 ==> inprod x (op1 y) = inprod (op2 x) y) [hyp4];
    assume is_inner_space (s,inprod) [hyp5];
    assume x IN s2 [hyp6];
    thus (cnj a % op2) x IN s
    proof
      op2 x IN s [sufficient3] by ASM_MESON_TAC [INNER_SPACE_SMUL; SUBSET; COP_TO_CFUN], hyp4, hyp5, hyp6;
    qed by IMP_REWRITE_TAC
      [INPROD_LSMUL;
      INPROD_RSMUL;
      CNJ_CNJ;
      INNER_SPACE_SMUL;
      SUBSET;
      COP_TO_CFUN], hyp4, hyp5, hyp6, sufficient3;
  end;
  now [branch3]
    let s s2 s1 be (A->real^2)->bool;
    let op1 op2 be (A->real^2)->A->real^2;
    let inprod be (A->real^2)->(A->real^2)->real^2;
    let a be real^2;
    let x y be A->real^2;
    assume is_inner_space (s,inprod)
    ==> s1 SUBSET s /\
        s2 SUBSET s /\
        is_unbounded_linear_cop s1 op1 /\
        is_unbounded_linear_cop s2 op2 /\
        (forall x. x IN s1 ==> op1 x IN s) /\
        (forall x. x IN s2 ==> op2 x IN s) /\
        (forall x y.
             x IN s2 /\ y IN s1 ==> inprod x (op1 y) = inprod (op2 x) y) [hyp7];
    assume is_inner_space (s,inprod) [hyp8];
    assume x IN s2 [hyp9];
    assume y IN s1 [hyp10];
    thus inprod x ((a % op1) y) = inprod ((cnj a % op2) x) y
    proof
      (a * inprod x (op1 y) = a * inprod (op2 x) y /\ op2 x IN s /\ y IN s) /\
      x IN s /\
      op1 y IN s [sufficient4] by ASM_MESON_TAC [INNER_SPACE_SMUL; SUBSET; COP_TO_CFUN], hyp7, hyp8, hyp9, hyp10;
    qed by IMP_REWRITE_TAC
      [INPROD_LSMUL;
      INPROD_RSMUL;
      CNJ_CNJ;
      INNER_SPACE_SMUL;
      SUBSET;
      COP_TO_CFUN], hyp7, hyp8, hyp9, hyp10, sufficient4;
  end;
  forall a op1 op2 s1 s2 (s :(A->real^2)->bool) inprod.
      (is_inner_space ((s :(A->real^2)->bool),inprod)
       ==> s1 SUBSET (s :(A->real^2)->bool) /\
           s2 SUBSET (s :(A->real^2)->bool) /\
           is_unbounded_linear_cop s1 op1 /\
           is_unbounded_linear_cop s2 op2 /\
           (forall x. x IN s1 ==> op1 x IN (s :(A->real^2)->bool)) /\
           (forall x. x IN s2 ==> op2 x IN (s :(A->real^2)->bool)) /\
           (forall x y.
                x IN s2 /\ y IN s1
                ==> inprod x (op1 y) = inprod (op2 x) y))
      ==> is_inner_space ((s :(A->real^2)->bool),inprod)
      ==> (forall x. x IN s1 ==> (a % op1) x IN (s :(A->real^2)->bool)) /\
          (forall x.
               x IN s2 ==> (cnj a % op2) x IN (s :(A->real^2)->bool)) /\
          (forall x y.
               x IN s2 /\ y IN s1
               ==> inprod x ((a % op1) y) = inprod ((cnj a % op2) x) y) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3;
qed by SIMP_TAC [is_hermitian_unbounded; SMUL_ULINCOP], sufficient;
|miz}));;

let SUB_HERM_UNBOUNDED = Miz3_inline.prove
(`!op1 op2 op3 op4 s1 s2 s3 s4 s inprod.
  is_hermitian_unbounded ((s,inprod):inner_space) s1 s2 op1 op2 /\
        is_hermitian_unbounded ((s,inprod):inner_space) s3 s4 op3 op4
        ==> is_hermitian_unbounded ((s,inprod):inner_space)
        (s1 INTER s3)  (s2 INTER s4) (op1-op3) (op2-op4)`,
        ("@binding:Functionspaces/cfunspace.ml:1821:4:SUB_HERM_UNBOUNDED:0", {miz|!(op1:(A->real^2)->A->real^2) op2 op3 op4 s1 s2 s3 s4 s inprod. (is_hermitian_unbounded (s,inprod) s1 s2 op1 op2 /\
is_hermitian_unbounded (s,inprod) s3 s4 op3 op4
==> is_hermitian_unbounded (s,inprod) (s1 INTER s3) (s2 INTER s4)
    (op1 - op3)
    (op2 - op4)) by IMP_REWRITE_TAC
  [ADD_HERM_UNBOUNDED;
  REWRITE_RULE [CNJ_CX] (SPEC_V ("a", "Cx x") SMUL_HERM_UNBOUNDED);
  COP_SUB;
  GSYM COP_SMUL_LID_NEG;
  GSYM CX_NEG];
|miz}));;

let MUL_HERM_UNBOUNDED = Miz3_inline.prove
(`!op1 op2 op3 op4 s1 s2 s3 s4 s inprod.
  is_hermitian_unbounded ((s,inprod):inner_space) s1 s2 op1 op2 /\
        is_hermitian_unbounded ((s,inprod):inner_space) s3 s4 op3 op4
    ==>
        is_hermitian_unbounded ((s,inprod):inner_space)
        {x| x IN s3 /\ op3 x IN s1}
        {x| x IN s2 /\ op2 x IN s4}  (op1**op3) (op4**op2)`,
        ("@binding:Functionspaces/cfunspace.ml:1831:4:MUL_HERM_UNBOUNDED:0", {miz|!(op1:(A->real^2)->A->real^2) op2 op3 op4 s1 s2 s3 s4 s inprod. (is_hermitian_unbounded (s,inprod) s1 s2 op1 op2 /\
is_hermitian_unbounded (s,inprod) s3 s4 op3 op4
==> is_hermitian_unbounded (s,inprod) {x | x IN s3 /\ op3 x IN s1}
    {x | x IN s2 /\ op2 x IN s4}
    (op1 ** op3)
    (op4 ** op2)) by SIMP_TAC [is_hermitian_unbounded; MUL_ULINCOP; IN_ELIM_THM; COP_MUL; SUBSET];
|miz}));;


let HERM_ITSELF_UNBOUNDED = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1843:4:HERM_ITSELF_UNBOUNDED:0" {miz|!(s:(?1840359->real^2)->bool) inprod op1 op2 s1 s2 x y. (is_inner_space (s,inprod) /\
is_hermitian_unbounded (s,inprod) s1 s2 op1 op2 /\
x IN s2 /\
y IN s1
==> inprod x (op1 y) = inprod (op2 x) y) by SIMP_TAC [is_hermitian_unbounded];
|miz});;

let HERMITAIN_INPROD_UNBOUNDED = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1850:4:HERMITAIN_INPROD_UNBOUNDED:0" {miz|!s inprod op1 op2 (op3:(?1840503->real^2)->?1840504->real^2) s1 s2 x y. (is_inner_space (s,inprod) /\
is_hermitian_unbounded (s,inprod) s1 s2 op1 op2 /\
x IN s2 /\
op3 y IN s1
==> inprod x ((op1 ** op3) y) = inprod (op2 x) (op3 y)) by MESON_TAC [HERM_ITSELF_UNBOUNDED; COP_MUL];
|miz});;


let HERM_SYM_UNBOUNDED = Miz3_inline.prove
  (`!is op1 op2 s1 s2.
    is_hermitian_unbounded is s1 s2 op1 op2 <=>
        is_hermitian_unbounded is s2 s1 op2 op1`,
  ("@binding:Functionspaces/cfunspace.ml:1857:4:HERM_SYM_UNBOUNDED:0", {miz|!(is:((?1840536->real^2)->bool)#((?1840536->real^2)->(?1840536->real^2)->real^2)) op1 op2 s1 s2. (is_hermitian_unbounded is s1 s2 op1 op2 <=>
is_hermitian_unbounded is s2 s1 op2 op1) by (REWRITE_TAC [FORALL_INNER_SPACE_THM; is_hermitian_unbounded] THEN MESON_TAC [SUBSET; INPROD_CNJ]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* SYMMETRIC Operators                                                       *)
(* ------------------------------------------------------------------------- *)

let is_symmetric  = new_definition
  `is_symmetric is s op <=> is_hermitian_unbounded is s s op op`;;

let IS_SYMMETRIC =
  (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:1871:4:IS_SYMMETRIC:0" {miz|!(s:(?1840554->real^2)->bool) inprod s' op. (is_symmetric (s,inprod) s' op <=>
is_inner_space (s,inprod)
==> s' SUBSET s /\
    s' SUBSET s /\
    is_unbounded_linear_cop s' op /\
    is_unbounded_linear_cop s' op /\
    (forall x. x IN s' ==> op x IN s) /\
    (forall x. x IN s' ==> op x IN s) /\
    (forall x y.
         x IN s' /\ y IN s' ==> inprod x (op y) = inprod (op x) y)) by REWRITE_RULE [FORALL_INNER_SPACE_THM; is_hermitian_unbounded] is_symmetric;
|miz});;

let SYMMETRIC_IS_LINCOP = Miz3_inline.prove
  (`!op s1 s inprod. is_inner_space (s,inprod) /\
  is_symmetric (s,inprod) s1 op ==> is_unbounded_linear_cop s1 op`,
  ("@binding:Functionspaces/cfunspace.ml:1874:4:SYMMETRIC_IS_LINCOP:0", {miz|!(op:(?1840577->real^2)->?1840577->real^2) s1 s inprod. (is_inner_space (s,inprod) /\ is_symmetric (s,inprod) s1 op
==> is_unbounded_linear_cop s1 op) by MESON_TAC [is_symmetric; is_hermitian_unbounded];
|miz}));;


let SYMMETRIC_SUBSET = Miz3_inline.prove
  (`!op s1 s inprod. is_inner_space (s,inprod) /\
  is_symmetric (s,inprod) s1 op ==> s1 SUBSET s`,
  ("@binding:Functionspaces/cfunspace.ml:1880:4:SYMMETRIC_SUBSET:0", {miz|!(op:(?1840616->real^2)->?1840616->real^2) s1 s inprod. (is_inner_space (s,inprod) /\ is_symmetric (s,inprod) s1 op
==> s1 SUBSET s) by MESON_TAC [is_symmetric; is_hermitian_unbounded];
|miz}));;

let SYMMETRIC_CLOSURE = Miz3_inline.prove
  (`!op s1 s inprod. is_inner_space (s,inprod) /\
  is_symmetric (s,inprod) s1 op ==> !x. x IN s1 ==> op x IN s`,
  ("@binding:Functionspaces/cfunspace.ml:1885:4:SYMMETRIC_CLOSURE:0", {miz|!(op:(?1840654->real^2)->?1840654->real^2) s1 s inprod. (is_inner_space (s,inprod) /\ is_symmetric (s,inprod) s1 op
==> (forall x. x IN s1 ==> op x IN s)) by MESON_TAC [is_symmetric; is_hermitian_unbounded];
|miz}));;

let SYMMETRIC_ITSELF = Miz3_inline.prove
  (`!op s1 s inprod. is_inner_space (s,inprod) /\
  is_symmetric (s,inprod) s1 op ==>
  (!x y. x IN s1 /\ y IN s1  ==> inprod x (op y) = inprod (op x) y) `,
  ("@binding:Functionspaces/cfunspace.ml:1890:4:SYMMETRIC_ITSELF:0", {miz|!(op:(?1840702->real^2)->?1840702->real^2) s1 s inprod. (is_inner_space (s,inprod) /\ is_symmetric (s,inprod) s1 op
==> (forall x y.
         x IN s1 /\ y IN s1 ==> inprod x (op y) = inprod (op x) y)) by MESON_TAC [is_symmetric; is_hermitian_unbounded];
|miz}));;

  let IS_SYMMETRIC_INPROD = Miz3_inline.prove
  (`!op1 op2 s1 s inprod. is_inner_space (s,inprod)
  /\ is_symmetric (s,inprod) s1 op1
    ==> !x y. x IN s1 /\ op2 y IN s1
      ==> inprod x ((op1 ** op2) y) = inprod (op1 x) (op2 y)`,
  ("@binding:Functionspaces/cfunspace.ml:1896:6:IS_SYMMETRIC_INPROD:0", {miz|!op1 (op2:(?1840816->real^2)->?1840817->real^2) s1 s inprod. (is_inner_space (s,inprod) /\ is_symmetric (s,inprod) s1 op1
==> (forall x y.
         x IN s1 /\ op2 y IN s1
         ==> inprod x ((op1 ** op2) y) = inprod (op1 x) (op2 y))) by MESON_TAC [is_symmetric; HERMITAIN_INPROD_UNBOUNDED];
|miz}));;

let ADD_SYMMETRIC = Miz3_inline.prove
  (`!op1 op2 s1 s2 s inprod. is_symmetric (s,inprod)  s1 op1 /\
    is_symmetric (s,inprod)  s2 op2
    ==> is_symmetric (s,inprod)  (s1 INTER s2) (op1 + op2)`,
  ("@binding:Functionspaces/cfunspace.ml:1903:4:ADD_SYMMETRIC:0", {miz|!(op1:(?1840881->real^2)->?1840881->real^2) op2 s1 s2 s inprod. (is_symmetric (s,inprod) s1 op1 /\ is_symmetric (s,inprod) s2 op2
==> is_symmetric (s,inprod) (s1 INTER s2) (op1 + op2)) by MESON_TAC [is_symmetric; ADD_HERM_UNBOUNDED];
|miz}));;

let SUB_SYMMETRIC = Miz3_inline.prove
  (`!op1 op2 s1 s2 s inprod. is_symmetric (s,inprod)  s1 op1 /\
    is_symmetric (s,inprod)  s2 op2
    ==> is_symmetric (s,inprod)  (s1 INTER s2) (op1 - op2)`,
  ("@binding:Functionspaces/cfunspace.ml:1909:4:SUB_SYMMETRIC:0", {miz|!(op1:(?1840944->real^2)->?1840944->real^2) op2 s1 s2 s inprod. (is_symmetric (s,inprod) s1 op1 /\ is_symmetric (s,inprod) s2 op2
==> is_symmetric (s,inprod) (s1 INTER s2) (op1 - op2)) by MESON_TAC [is_symmetric; SUB_HERM_UNBOUNDED];
|miz}));;

let SMUL_SYMMETRIC = Miz3_inline.prove
  (`!a ops s inprod. real a /\ is_symmetric (s,inprod) s1 op ==>
  is_symmetric (s,inprod) s1 (a % op)`,
  ("@binding:Functionspaces/cfunspace.ml:1915:4:SMUL_SYMMETRIC:0", {miz|parameter s1 be (?1840990->real^2)->bool;
parameter op be (?1840990->real^2)->?1840990->real^2;
!a (ops:?1840955) s inprod. (real a /\ is_symmetric (s,inprod) s1 op
==> is_symmetric (s,inprod) s1 (a % op)) by MESON_TAC [is_symmetric; SMUL_HERM_UNBOUNDED; REAL_CNJ];
|miz}));;


let POW2_SYM_UNBOUNDED = Miz3_inline.prove
(`!op s1 s inprod.
  is_symmetric (s,inprod)  s1 op
    ==>
        is_symmetric ((s,inprod):inner_space)
        {x| x IN s1 /\ op x IN s1}  (op**op)`,
        ("@binding:Functionspaces/cfunspace.ml:1921:4:POW2_SYM_UNBOUNDED:0", {miz|!(op:(A->real^2)->A->real^2) s1 s inprod. (is_symmetric (s,inprod) s1 op
==> is_symmetric (s,inprod) {x | x IN s1 /\ op x IN s1} (op ** op)) by SIMP_TAC [is_symmetric; MUL_HERM_UNBOUNDED];
|miz}));;


let I_SYMMETRIC = Miz3_inline.prove
  (`!s1 s inprod. s1 SUBSET s /\ is_cfun_subspace s1 ==>  is_symmetric (s,inprod) s1 I`,
  ("@binding:Functionspaces/cfunspace.ml:1930:4:I_SYMMETRIC:0", {miz|!(s1:(?1841085->real^2)->bool) s inprod. (s1 SUBSET s /\ is_cfun_subspace s1 ==> is_symmetric (s,inprod) s1 I) by SIMP_TAC [IS_SYMMETRIC; I_ULINCOP; is_unbounded_linear_cop; I_THM; SUBSET];
|miz}));;

let symmetric_thms = ref [];;
let add_symmetric_thm thm =
  let thm = GIMP_IMP thm in
  symmetric_thms := thm :: !symmetric_thms;
  let eta_thm = SIMP_RULE[ETA_AX] thm in
  if (not (equals_thm thm eta_thm))
  then selfadjoint_thms := eta_thm :: !symmetric_thms;;
let add_symmetric_thms = List.iter add_symmetric_thm;;

add_symmetric_thms [ADD_SYMMETRIC;SUB_SYMMETRIC;SMUL_SYMMETRIC;
    REWRITE_RULE[COP_SMUL] SMUL_SYMMETRIC;I_SYMMETRIC;POW2_SYM_UNBOUNDED];;

let rec SYMMETRIC_TAC g =
  let MATCH_MP_TAC x y = MATCH_MP_TAC x y in
  let TRY_SYMMETRIC_THM =
    ASM (MAP_FIRST (fun x ->
      MATCH_ACCEPT_TAC x ORELSE MATCH_MP_TAC x)) !symmetric_thms in
  let LOOP =
    TRY_SYMMETRIC_THM ORELSE (SIMP_TAC[ETA_AX] THEN TRY_SYMMETRIC_THM)
    ORELSE (ASM_SIMP_TAC[] THEN NO_TAC) ORELSE ULINEARITY_TAC
    ORELSE REAL_TAC ~alternatives:[SYMMETRIC_TAC;ULINEARITY_TAC] in
  (REPEAT STRIP_TAC
  THEN (fun (_,c as g) ->
    let head = fst (strip_comb c) in
    if (name_of head = "is_symmetric"
      && can (type_match `:inner_space->(cfun->boo)->cop->bool` (type_of head)) [])
    then CHANGED_TAC (REPEAT (LOOP THEN REPEAT CONJ_TAC)) g
    else FAIL_TAC "bad goal" g)) g;;

let REAL_TAC ?(alternatives=[]) =
  REAL_TAC ~alternatives:(SYMMETRIC_TAC::ULINEARITY_TAC::SELF_ADJOINT_TAC::LINEARITY_TAC::alternatives);;


let ANTI_COMMUTATOR_SYMMETRIC = Miz3_inline.prove
  (`!op1 op2 s1 s2 s inprod. is_symmetric (s,inprod) s1  op1 /\ is_symmetric (s,inprod) s2 op2
    ==> is_symmetric (s,inprod)
        ( {x| x IN s2 /\ op2 x IN s1} INTER {x| x IN s1 /\ op1 x IN s2})
        (op1 ** op2 + op2 ** op1)`,
  ("@binding:Functionspaces/cfunspace.ml:1967:4:ANTI_COMMUTATOR_SYMMETRIC:0", {miz|!(op1:(?1841208->real^2)->?1841208->real^2) (op2:(?1841208->real^2)->?1841208->real^2) 
    (s1:(?1841208->real^2)->bool) (s2:(?1841208->real^2)->bool) (s:(?1841208->real^2)->bool) 
    (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2).
    (is_symmetric:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
    ((s:(?1841208->real^2)->bool),
     (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
    (s1:(?1841208->real^2)->bool)
    (op1:(?1841208->real^2)->?1841208->real^2) /\
    (is_symmetric:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
    ((s:(?1841208->real^2)->bool),
     (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
    (s2:(?1841208->real^2)->bool)
    (op2:(?1841208->real^2)->?1841208->real^2)
    ==> (is_symmetric:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
        ((s:(?1841208->real^2)->bool),
         (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
        ({(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                 (s2:(?1841208->real^2)->bool) /\
                                 (op2:(?1841208->real^2)->?1841208->real^2)
                                 (x:?1841208->real^2) IN
                                 (s1:(?1841208->real^2)->bool)} INTER
         {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                 (s1:(?1841208->real^2)->bool) /\
                                 (op1:(?1841208->real^2)->?1841208->real^2)
                                 (x:?1841208->real^2) IN
                                 (s2:(?1841208->real^2)->bool)})
        ((cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
         ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
          (op1:(?1841208->real^2)->?1841208->real^2)
         (op2:(?1841208->real^2)->?1841208->real^2))
        ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
         (op2:(?1841208->real^2)->?1841208->real^2)
        (op1:(?1841208->real^2)->?1841208->real^2))) [1]
proof
  !(s2:(?1841208->real^2)->bool) (s1:(?1841208->real^2)->bool) (s:(?1841208->real^2)->bool) 
      (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2) (op2:(?1841208->real^2)->?1841208->real^2) 
      (op1:(?1841208->real^2)->?1841208->real^2) (x:?1841208->real^2) (y:?1841208->real^2).
      (y:?1841208->real^2) IN
      {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                              (s2:(?1841208->real^2)->bool) /\
                              (op2:(?1841208->real^2)->?1841208->real^2)
                              (x:?1841208->real^2) IN
                              (s1:(?1841208->real^2)->bool)} INTER
      {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                              (s1:(?1841208->real^2)->bool) /\
                              (op1:(?1841208->real^2)->?1841208->real^2)
                              (x:?1841208->real^2) IN
                              (s2:(?1841208->real^2)->bool)}
      ==> (x:?1841208->real^2) IN
          {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                  (s2:(?1841208->real^2)->bool) /\
                                  (op2:(?1841208->real^2)->?1841208->real^2)
                                  (x:?1841208->real^2) IN
                                  (s1:(?1841208->real^2)->bool)} INTER
          {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                  (s1:(?1841208->real^2)->bool) /\
                                  (op1:(?1841208->real^2)->?1841208->real^2)
                                  (x:?1841208->real^2) IN
                                  (s2:(?1841208->real^2)->bool)}
      ==> (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
          ((s:(?1841208->real^2)->bool),
           (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
      ==> ((is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s2:(?1841208->real^2)->bool)
               (op2:(?1841208->real^2)->?1841208->real^2) /\
               (s2:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool))
      ==> ((is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s1:(?1841208->real^2)->bool)
               (op1:(?1841208->real^2)->?1841208->real^2) /\
               (s1:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool))
      ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
          (x:?1841208->real^2)
          ((cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
           ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
            (op1:(?1841208->real^2)->?1841208->real^2)
           (op2:(?1841208->real^2)->?1841208->real^2))
           ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
            (op2:(?1841208->real^2)->?1841208->real^2)
           (op1:(?1841208->real^2)->?1841208->real^2))
          (y:?1841208->real^2)) =
          (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
          ((cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
           ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
            (op1:(?1841208->real^2)->?1841208->real^2)
           (op2:(?1841208->real^2)->?1841208->real^2))
           ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
            (op2:(?1841208->real^2)->?1841208->real^2)
           (op1:(?1841208->real^2)->?1841208->real^2))
          (x:?1841208->real^2))
          (y:?1841208->real^2) [2]
  proof
    let s2 s1 s be (?1841208->real^2)->bool;
    let inprod be (?1841208->real^2)->(?1841208->real^2)->real^2;
    let op2 op1 be (?1841208->real^2)->?1841208->real^2;
    let x y be ?1841208->real^2;
    assume (y:?1841208->real^2) IN
           {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool) /\
                                   (op2:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool)} INTER
           {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool) /\
                                   (op1:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool)} [3];
    assume (x:?1841208->real^2) IN
           {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool) /\
                                   (op2:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool)} INTER
           {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool) /\
                                   (op1:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool)} [4];
    assume (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)) [5];
    assume (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s2:(?1841208->real^2)->bool)
               (op2:(?1841208->real^2)->?1841208->real^2) /\
               (s2:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool) [6];
    assume (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s1:(?1841208->real^2)->bool)
               (op1:(?1841208->real^2)->?1841208->real^2) /\
               (s1:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool) [7];
    ((y:?1841208->real^2) IN (s2:(?1841208->real^2)->bool) /\
    (op2:(?1841208->real^2)->?1841208->real^2) (y:?1841208->real^2) IN
    (s1:(?1841208->real^2)->bool)) /\
    (y:?1841208->real^2) IN (s1:(?1841208->real^2)->bool) /\
    (op1:(?1841208->real^2)->?1841208->real^2) (y:?1841208->real^2) IN
    (s2:(?1841208->real^2)->bool)
    ==> ((x:?1841208->real^2) IN (s2:(?1841208->real^2)->bool) /\
    (op2:(?1841208->real^2)->?1841208->real^2) (x:?1841208->real^2) IN
    (s1:(?1841208->real^2)->bool)) /\
    (x:?1841208->real^2) IN (s1:(?1841208->real^2)->bool) /\
    (op1:(?1841208->real^2)->?1841208->real^2) (x:?1841208->real^2) IN
    (s2:(?1841208->real^2)->bool)
    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
    (x:?1841208->real^2)
    ((cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
    ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
    (op1:(?1841208->real^2)->?1841208->real^2)
    (op2:(?1841208->real^2)->?1841208->real^2))
    ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
    (op2:(?1841208->real^2)->?1841208->real^2)
    (op1:(?1841208->real^2)->?1841208->real^2))
    (y:?1841208->real^2)) =
    (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
    ((cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
    ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
    (op1:(?1841208->real^2)->?1841208->real^2)
    (op2:(?1841208->real^2)->?1841208->real^2))
    ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
    (op2:(?1841208->real^2)->?1841208->real^2)
    (op1:(?1841208->real^2)->?1841208->real^2))
    (x:?1841208->real^2))
    (y:?1841208->real^2) [8]
    proof
      assume ((y:?1841208->real^2) IN (s2:(?1841208->real^2)->bool) /\
              (op2:(?1841208->real^2)->?1841208->real^2)
              (y:?1841208->real^2) IN
              (s1:(?1841208->real^2)->bool)) /\
             (y:?1841208->real^2) IN (s1:(?1841208->real^2)->bool) /\
             (op1:(?1841208->real^2)->?1841208->real^2)
             (y:?1841208->real^2) IN
             (s2:(?1841208->real^2)->bool) [9];
      assume ((x:?1841208->real^2) IN (s2:(?1841208->real^2)->bool) /\
              (op2:(?1841208->real^2)->?1841208->real^2)
              (x:?1841208->real^2) IN
              (s1:(?1841208->real^2)->bool)) /\
             (x:?1841208->real^2) IN (s1:(?1841208->real^2)->bool) /\
             (op1:(?1841208->real^2)->?1841208->real^2)
             (x:?1841208->real^2) IN
             (s2:(?1841208->real^2)->bool) [10];
      (y:?1841208->real^2) IN (s:(?1841208->real^2)->bool) /\
      (x:?1841208->real^2) IN (s:(?1841208->real^2)->bool) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),7,6,5,10,9;
      ((vector_add:real^2->real^2->real^2)
       ((inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
        (x:?1841208->real^2)
       ((op1:(?1841208->real^2)->?1841208->real^2)
       ((op2:(?1841208->real^2)->?1841208->real^2)
       (y:?1841208->real^2))))
       ((inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
        (x:?1841208->real^2)
       ((op2:(?1841208->real^2)->?1841208->real^2)
       ((op1:(?1841208->real^2)->?1841208->real^2)
       (y:?1841208->real^2)))) =
       (vector_add:real^2->real^2->real^2)
       ((inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
        ((op1:(?1841208->real^2)->?1841208->real^2)
        ((op2:(?1841208->real^2)->?1841208->real^2)
        (x:?1841208->real^2)))
       (y:?1841208->real^2))
       ((inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
        ((op2:(?1841208->real^2)->?1841208->real^2)
        ((op1:(?1841208->real^2)->?1841208->real^2)
        (x:?1841208->real^2)))
       (y:?1841208->real^2)) /\
       (op1:(?1841208->real^2)->?1841208->real^2)
       ((op2:(?1841208->real^2)->?1841208->real^2)
       (x:?1841208->real^2)) IN
       (s:(?1841208->real^2)->bool) /\
       (op2:(?1841208->real^2)->?1841208->real^2)
       ((op1:(?1841208->real^2)->?1841208->real^2)
       (x:?1841208->real^2)) IN
       (s:(?1841208->real^2)->bool) /\
       (y:?1841208->real^2) IN (s:(?1841208->real^2)->bool)) /\
      (op1:(?1841208->real^2)->?1841208->real^2)
      ((op2:(?1841208->real^2)->?1841208->real^2) (y:?1841208->real^2)) IN
      (s:(?1841208->real^2)->bool) /\
      (op2:(?1841208->real^2)->?1841208->real^2)
      ((op1:(?1841208->real^2)->?1841208->real^2) (y:?1841208->real^2)) IN
      (s:(?1841208->real^2)->bool) /\
      (x:?1841208->real^2) IN (s:(?1841208->real^2)->bool) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [COMPLEX_ADD_SYM]),7,6,5,10,9,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (IMP_REWRITE_TAC
  [COP_MUL; INPROD_ADD_LDIST; INPROD_ADD_RDIST; SUBSET; INTER; COP_ADD_THM]),7,6,5,10,9,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [INTER; IN_ELIM_THM])),7,6,5,4,3,8;
  !(s2:(?1841208->real^2)->bool) (s1:(?1841208->real^2)->bool) (s:(?1841208->real^2)->bool) 
      (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2) (op2:(?1841208->real^2)->?1841208->real^2) 
      (op1:(?1841208->real^2)->?1841208->real^2) (x:?1841208->real^2).
      (x:?1841208->real^2) IN
      {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                              (s2:(?1841208->real^2)->bool) /\
                              (op2:(?1841208->real^2)->?1841208->real^2)
                              (x:?1841208->real^2) IN
                              (s1:(?1841208->real^2)->bool)} INTER
      {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                              (s1:(?1841208->real^2)->bool) /\
                              (op1:(?1841208->real^2)->?1841208->real^2)
                              (x:?1841208->real^2) IN
                              (s2:(?1841208->real^2)->bool)}
      ==> (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
          ((s:(?1841208->real^2)->bool),
           (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
      ==> ((is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s2:(?1841208->real^2)->bool)
               (op2:(?1841208->real^2)->?1841208->real^2) /\
               (s2:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool))
      ==> ((is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s1:(?1841208->real^2)->bool)
               (op1:(?1841208->real^2)->?1841208->real^2) /\
               (s1:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool))
      ==> (cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
          ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
           (op1:(?1841208->real^2)->?1841208->real^2)
          (op2:(?1841208->real^2)->?1841208->real^2))
          ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
           (op2:(?1841208->real^2)->?1841208->real^2)
          (op1:(?1841208->real^2)->?1841208->real^2))
          (x:?1841208->real^2) IN
          (s:(?1841208->real^2)->bool) [13]
  proof
    let s2 s1 s be (?1841208->real^2)->bool;
    let inprod be (?1841208->real^2)->(?1841208->real^2)->real^2;
    let op2 op1 be (?1841208->real^2)->?1841208->real^2;
    let x be ?1841208->real^2;
    assume (x:?1841208->real^2) IN
           {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool) /\
                                   (op2:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool)} INTER
           {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool) /\
                                   (op1:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool)} [14];
    assume (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)) [15];
    assume (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s2:(?1841208->real^2)->bool)
               (op2:(?1841208->real^2)->?1841208->real^2) /\
               (s2:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool) [16];
    assume (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s1:(?1841208->real^2)->bool)
               (op1:(?1841208->real^2)->?1841208->real^2) /\
               (s1:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool) [17];
    (op1:(?1841208->real^2)->?1841208->real^2)
    ((op2:(?1841208->real^2)->?1841208->real^2) (x:?1841208->real^2)) IN
    (s:(?1841208->real^2)->bool) /\
    (op2:(?1841208->real^2)->?1841208->real^2)
    ((op1:(?1841208->real^2)->?1841208->real^2) (x:?1841208->real^2)) IN
    (s:(?1841208->real^2)->bool) [18]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASSUM_LIST SET_TAC),17,16,15,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (IMP_REWRITE_TAC [SUBSET; INNER_SPACE_ADD; COP_ADD_THM; COP_MUL]),17,16,15,14,18;
  !(inprod:(?1841208->real^2)->(?1841208->real^2)->real^2) (s:(?1841208->real^2)->bool) 
      (s1:(?1841208->real^2)->bool) (s2:(?1841208->real^2)->bool) (op2:(?1841208->real^2)->?1841208->real^2) 
      (op1:(?1841208->real^2)->?1841208->real^2).
      (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
      ((s:(?1841208->real^2)->bool),
       (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
      ==> ((is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s2:(?1841208->real^2)->bool)
               (op2:(?1841208->real^2)->?1841208->real^2) /\
               (s2:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool))
      ==> ((is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s1:(?1841208->real^2)->bool)
               (op1:(?1841208->real^2)->?1841208->real^2) /\
               (s1:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool))
      ==> (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
          ({(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool) /\
                                   (op2:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool)} INTER
           {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool) /\
                                   (op1:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool)})
          ((cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
           ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
            (op1:(?1841208->real^2)->?1841208->real^2)
           (op2:(?1841208->real^2)->?1841208->real^2))
          ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
           (op2:(?1841208->real^2)->?1841208->real^2)
          (op1:(?1841208->real^2)->?1841208->real^2))) [19]
  proof
    let inprod be (?1841208->real^2)->(?1841208->real^2)->real^2;
    let s s1 s2 be (?1841208->real^2)->bool;
    let op2 op1 be (?1841208->real^2)->?1841208->real^2;
    assume (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)) [20];
    assume (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s2:(?1841208->real^2)->bool)
               (op2:(?1841208->real^2)->?1841208->real^2) /\
               (s2:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool) [21];
    assume (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s1:(?1841208->real^2)->bool)
               (op1:(?1841208->real^2)->?1841208->real^2) /\
               (s1:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool) [22];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ULINEARITY_TAC),22,21,20;
  !(inprod:(?1841208->real^2)->(?1841208->real^2)->real^2) (op2:(?1841208->real^2)->?1841208->real^2) 
      (op1:(?1841208->real^2)->?1841208->real^2) (s1:(?1841208->real^2)->bool) 
      (s2:(?1841208->real^2)->bool) (s:(?1841208->real^2)->bool).
      (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
      ((s:(?1841208->real^2)->bool),
       (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
      ==> ((is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s2:(?1841208->real^2)->bool)
               (op2:(?1841208->real^2)->?1841208->real^2) /\
               (s2:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool))
      ==> ((is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s1:(?1841208->real^2)->bool)
               (op1:(?1841208->real^2)->?1841208->real^2) /\
               (s1:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool))
      ==> {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                  (s2:(?1841208->real^2)->bool) /\
                                  (op2:(?1841208->real^2)->?1841208->real^2)
                                  (x:?1841208->real^2) IN
                                  (s1:(?1841208->real^2)->bool)} INTER
          {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                  (s1:(?1841208->real^2)->bool) /\
                                  (op1:(?1841208->real^2)->?1841208->real^2)
                                  (x:?1841208->real^2) IN
                                  (s2:(?1841208->real^2)->bool)} SUBSET
          (s:(?1841208->real^2)->bool) [23]
  proof
    let inprod be (?1841208->real^2)->(?1841208->real^2)->real^2;
    let op2 op1 be (?1841208->real^2)->?1841208->real^2;
    let s1 s2 s be (?1841208->real^2)->bool;
    assume (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)) [24];
    assume (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s2:(?1841208->real^2)->bool)
                    ==> (op2:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s2:(?1841208->real^2)->bool)
               (op2:(?1841208->real^2)->?1841208->real^2) /\
               (s2:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool) [25];
    assume (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
           ((s:(?1841208->real^2)->bool),
            (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
           ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool) /\
                    (y:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        (x:?1841208->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (y:?1841208->real^2)) =
                        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                        ((op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2))
                        (y:?1841208->real^2)) /\
               (!(x:?1841208->real^2).
                    (x:?1841208->real^2) IN
                    (s1:(?1841208->real^2)->bool)
                    ==> (op1:(?1841208->real^2)->?1841208->real^2)
                        (x:?1841208->real^2) IN
                        (s:(?1841208->real^2)->bool)) /\
               (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
               (s1:(?1841208->real^2)->bool)
               (op1:(?1841208->real^2)->?1841208->real^2) /\
               (s1:(?1841208->real^2)->bool) SUBSET
               (s:(?1841208->real^2)->bool) [26];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASSUM_LIST SET_TAC),26,25,24;
  !(op1:(?1841208->real^2)->?1841208->real^2) (op2:(?1841208->real^2)->?1841208->real^2) 
      (s1:(?1841208->real^2)->bool) (s2:(?1841208->real^2)->bool) (s:(?1841208->real^2)->bool) 
      (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2).
      ((is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
       ((s:(?1841208->real^2)->bool),
        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
       ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                (x:?1841208->real^2) IN (s1:(?1841208->real^2)->bool) /\
                (y:?1841208->real^2) IN (s1:(?1841208->real^2)->bool)
                ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                    (x:?1841208->real^2)
                    ((op1:(?1841208->real^2)->?1841208->real^2)
                    (y:?1841208->real^2)) =
                    (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                    ((op1:(?1841208->real^2)->?1841208->real^2)
                    (x:?1841208->real^2))
                    (y:?1841208->real^2)) /\
           (!(x:?1841208->real^2).
                (x:?1841208->real^2) IN (s1:(?1841208->real^2)->bool)
                ==> (op1:(?1841208->real^2)->?1841208->real^2)
                    (x:?1841208->real^2) IN
                    (s:(?1841208->real^2)->bool)) /\
           (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
           (s1:(?1841208->real^2)->bool)
           (op1:(?1841208->real^2)->?1841208->real^2) /\
           (s1:(?1841208->real^2)->bool) SUBSET
           (s:(?1841208->real^2)->bool)) /\
      ((is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
       ((s:(?1841208->real^2)->bool),
        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
       ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
                (x:?1841208->real^2) IN (s2:(?1841208->real^2)->bool) /\
                (y:?1841208->real^2) IN (s2:(?1841208->real^2)->bool)
                ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                    (x:?1841208->real^2)
                    ((op2:(?1841208->real^2)->?1841208->real^2)
                    (y:?1841208->real^2)) =
                    (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                    ((op2:(?1841208->real^2)->?1841208->real^2)
                    (x:?1841208->real^2))
                    (y:?1841208->real^2)) /\
           (!(x:?1841208->real^2).
                (x:?1841208->real^2) IN (s2:(?1841208->real^2)->bool)
                ==> (op2:(?1841208->real^2)->?1841208->real^2)
                    (x:?1841208->real^2) IN
                    (s:(?1841208->real^2)->bool)) /\
           (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
           (s2:(?1841208->real^2)->bool)
           (op2:(?1841208->real^2)->?1841208->real^2) /\
           (s2:(?1841208->real^2)->bool) SUBSET
           (s:(?1841208->real^2)->bool))
      ==> (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
          ((s:(?1841208->real^2)->bool),
           (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
      ==> (!(x:?1841208->real^2) (y:?1841208->real^2).
               (x:?1841208->real^2) IN
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool) /\
                                       (op2:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool)} INTER
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool) /\
                                       (op1:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool)} /\
               (y:?1841208->real^2) IN
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool) /\
                                       (op2:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool)} INTER
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool) /\
                                       (op1:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool)}
               ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                   (x:?1841208->real^2)
                   ((cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                    ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                     (op1:(?1841208->real^2)->?1841208->real^2)
                    (op2:(?1841208->real^2)->?1841208->real^2))
                    ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                     (op2:(?1841208->real^2)->?1841208->real^2)
                    (op1:(?1841208->real^2)->?1841208->real^2))
                   (y:?1841208->real^2)) =
                   (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                   ((cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                    ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                     (op1:(?1841208->real^2)->?1841208->real^2)
                    (op2:(?1841208->real^2)->?1841208->real^2))
                    ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                     (op2:(?1841208->real^2)->?1841208->real^2)
                    (op1:(?1841208->real^2)->?1841208->real^2))
                   (x:?1841208->real^2))
                   (y:?1841208->real^2)) /\
          (!(x:?1841208->real^2).
               (x:?1841208->real^2) IN
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool) /\
                                       (op2:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool)} INTER
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool) /\
                                       (op1:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool)}
               ==> (cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                   ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                    (op1:(?1841208->real^2)->?1841208->real^2)
                   (op2:(?1841208->real^2)->?1841208->real^2))
                   ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                    (op2:(?1841208->real^2)->?1841208->real^2)
                   (op1:(?1841208->real^2)->?1841208->real^2))
                   (x:?1841208->real^2) IN
                   (s:(?1841208->real^2)->bool)) /\
          (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
          ({(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool) /\
                                   (op2:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool)} INTER
           {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool) /\
                                   (op1:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool)})
          ((cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
           ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
            (op1:(?1841208->real^2)->?1841208->real^2)
           (op2:(?1841208->real^2)->?1841208->real^2))
          ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
           (op2:(?1841208->real^2)->?1841208->real^2)
          (op1:(?1841208->real^2)->?1841208->real^2))) /\
          {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                  (s2:(?1841208->real^2)->bool) /\
                                  (op2:(?1841208->real^2)->?1841208->real^2)
                                  (x:?1841208->real^2) IN
                                  (s1:(?1841208->real^2)->bool)} INTER
          {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                  (s1:(?1841208->real^2)->bool) /\
                                  (op1:(?1841208->real^2)->?1841208->real^2)
                                  (x:?1841208->real^2) IN
                                  (s2:(?1841208->real^2)->bool)} SUBSET
          (s:(?1841208->real^2)->bool) [27]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,13,19,23;
  !(op1:(?1841208->real^2)->?1841208->real^2) (op2:(?1841208->real^2)->?1841208->real^2) 
      (s1:(?1841208->real^2)->bool) (s2:(?1841208->real^2)->bool) (s:(?1841208->real^2)->bool) 
      (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2).
      ((is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
       ((s:(?1841208->real^2)->bool),
        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
       ==> (s1:(?1841208->real^2)->bool) SUBSET
           (s:(?1841208->real^2)->bool) /\
           (s1:(?1841208->real^2)->bool) SUBSET
           (s:(?1841208->real^2)->bool) /\
           (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
           (s1:(?1841208->real^2)->bool)
           (op1:(?1841208->real^2)->?1841208->real^2) /\
           (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
           (s1:(?1841208->real^2)->bool)
           (op1:(?1841208->real^2)->?1841208->real^2) /\
           (!(x:?1841208->real^2).
                (x:?1841208->real^2) IN (s1:(?1841208->real^2)->bool)
                ==> (op1:(?1841208->real^2)->?1841208->real^2)
                    (x:?1841208->real^2) IN
                    (s:(?1841208->real^2)->bool)) /\
           (!(x:?1841208->real^2).
                (x:?1841208->real^2) IN (s1:(?1841208->real^2)->bool)
                ==> (op1:(?1841208->real^2)->?1841208->real^2)
                    (x:?1841208->real^2) IN
                    (s:(?1841208->real^2)->bool)) /\
           (!(x:?1841208->real^2) (y:?1841208->real^2).
                (x:?1841208->real^2) IN (s1:(?1841208->real^2)->bool) /\
                (y:?1841208->real^2) IN (s1:(?1841208->real^2)->bool)
                ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                    (x:?1841208->real^2)
                    ((op1:(?1841208->real^2)->?1841208->real^2)
                    (y:?1841208->real^2)) =
                    (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                    ((op1:(?1841208->real^2)->?1841208->real^2)
                    (x:?1841208->real^2))
                    (y:?1841208->real^2))) /\
      ((is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
       ((s:(?1841208->real^2)->bool),
        (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
       ==> (s2:(?1841208->real^2)->bool) SUBSET
           (s:(?1841208->real^2)->bool) /\
           (s2:(?1841208->real^2)->bool) SUBSET
           (s:(?1841208->real^2)->bool) /\
           (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
           (s2:(?1841208->real^2)->bool)
           (op2:(?1841208->real^2)->?1841208->real^2) /\
           (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
           (s2:(?1841208->real^2)->bool)
           (op2:(?1841208->real^2)->?1841208->real^2) /\
           (!(x:?1841208->real^2).
                (x:?1841208->real^2) IN (s2:(?1841208->real^2)->bool)
                ==> (op2:(?1841208->real^2)->?1841208->real^2)
                    (x:?1841208->real^2) IN
                    (s:(?1841208->real^2)->bool)) /\
           (!(x:?1841208->real^2).
                (x:?1841208->real^2) IN (s2:(?1841208->real^2)->bool)
                ==> (op2:(?1841208->real^2)->?1841208->real^2)
                    (x:?1841208->real^2) IN
                    (s:(?1841208->real^2)->bool)) /\
           (!(x:?1841208->real^2) (y:?1841208->real^2).
                (x:?1841208->real^2) IN (s2:(?1841208->real^2)->bool) /\
                (y:?1841208->real^2) IN (s2:(?1841208->real^2)->bool)
                ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                    (x:?1841208->real^2)
                    ((op2:(?1841208->real^2)->?1841208->real^2)
                    (y:?1841208->real^2)) =
                    (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                    ((op2:(?1841208->real^2)->?1841208->real^2)
                    (x:?1841208->real^2))
                    (y:?1841208->real^2)))
      ==> (is_inner_space:((?1841208->real^2)->bool)#((?1841208->real^2)->(?1841208->real^2)->real^2)->bool)
          ((s:(?1841208->real^2)->bool),
           (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2))
      ==> {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                  (s2:(?1841208->real^2)->bool) /\
                                  (op2:(?1841208->real^2)->?1841208->real^2)
                                  (x:?1841208->real^2) IN
                                  (s1:(?1841208->real^2)->bool)} INTER
          {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                  (s1:(?1841208->real^2)->bool) /\
                                  (op1:(?1841208->real^2)->?1841208->real^2)
                                  (x:?1841208->real^2) IN
                                  (s2:(?1841208->real^2)->bool)} SUBSET
          (s:(?1841208->real^2)->bool) /\
          {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                  (s2:(?1841208->real^2)->bool) /\
                                  (op2:(?1841208->real^2)->?1841208->real^2)
                                  (x:?1841208->real^2) IN
                                  (s1:(?1841208->real^2)->bool)} INTER
          {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                  (s1:(?1841208->real^2)->bool) /\
                                  (op1:(?1841208->real^2)->?1841208->real^2)
                                  (x:?1841208->real^2) IN
                                  (s2:(?1841208->real^2)->bool)} SUBSET
          (s:(?1841208->real^2)->bool) /\
          (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
          ({(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool) /\
                                   (op2:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool)} INTER
           {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool) /\
                                   (op1:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool)})
          ((cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
           ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
            (op1:(?1841208->real^2)->?1841208->real^2)
           (op2:(?1841208->real^2)->?1841208->real^2))
          ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
           (op2:(?1841208->real^2)->?1841208->real^2)
          (op1:(?1841208->real^2)->?1841208->real^2))) /\
          (is_unbounded_linear_cop:((?1841208->real^2)->bool)->((?1841208->real^2)->?1841208->real^2)->bool)
          ({(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool) /\
                                   (op2:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool)} INTER
           {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                   (s1:(?1841208->real^2)->bool) /\
                                   (op1:(?1841208->real^2)->?1841208->real^2)
                                   (x:?1841208->real^2) IN
                                   (s2:(?1841208->real^2)->bool)})
          ((cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
           ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
            (op1:(?1841208->real^2)->?1841208->real^2)
           (op2:(?1841208->real^2)->?1841208->real^2))
          ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
           (op2:(?1841208->real^2)->?1841208->real^2)
          (op1:(?1841208->real^2)->?1841208->real^2))) /\
          (!(x:?1841208->real^2).
               (x:?1841208->real^2) IN
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool) /\
                                       (op2:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool)} INTER
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool) /\
                                       (op1:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool)}
               ==> (cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                   ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                    (op1:(?1841208->real^2)->?1841208->real^2)
                   (op2:(?1841208->real^2)->?1841208->real^2))
                   ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                    (op2:(?1841208->real^2)->?1841208->real^2)
                   (op1:(?1841208->real^2)->?1841208->real^2))
                   (x:?1841208->real^2) IN
                   (s:(?1841208->real^2)->bool)) /\
          (!(x:?1841208->real^2).
               (x:?1841208->real^2) IN
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool) /\
                                       (op2:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool)} INTER
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool) /\
                                       (op1:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool)}
               ==> (cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                   ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                    (op1:(?1841208->real^2)->?1841208->real^2)
                   (op2:(?1841208->real^2)->?1841208->real^2))
                   ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                    (op2:(?1841208->real^2)->?1841208->real^2)
                   (op1:(?1841208->real^2)->?1841208->real^2))
                   (x:?1841208->real^2) IN
                   (s:(?1841208->real^2)->bool)) /\
          (!(x:?1841208->real^2) (y:?1841208->real^2).
               (x:?1841208->real^2) IN
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool) /\
                                       (op2:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool)} INTER
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool) /\
                                       (op1:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool)} /\
               (y:?1841208->real^2) IN
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool) /\
                                       (op2:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool)} INTER
               {(x:?1841208->real^2) | (x:?1841208->real^2) IN
                                       (s1:(?1841208->real^2)->bool) /\
                                       (op1:(?1841208->real^2)->?1841208->real^2)
                                       (x:?1841208->real^2) IN
                                       (s2:(?1841208->real^2)->bool)}
               ==> (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                   (x:?1841208->real^2)
                   ((cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                    ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                     (op1:(?1841208->real^2)->?1841208->real^2)
                    (op2:(?1841208->real^2)->?1841208->real^2))
                    ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                     (op2:(?1841208->real^2)->?1841208->real^2)
                    (op1:(?1841208->real^2)->?1841208->real^2))
                   (y:?1841208->real^2)) =
                   (inprod:(?1841208->real^2)->(?1841208->real^2)->real^2)
                   ((cop_add:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                    ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                     (op1:(?1841208->real^2)->?1841208->real^2)
                    (op2:(?1841208->real^2)->?1841208->real^2))
                    ((cop_mul:((?1841208->real^2)->?1841208->real^2)->((?1841208->real^2)->?1841208->real^2)->(?1841208->real^2)->?1841208->real^2)
                     (op2:(?1841208->real^2)->?1841208->real^2)
                    (op1:(?1841208->real^2)->?1841208->real^2))
                   (x:?1841208->real^2))
                   (y:?1841208->real^2)) [28]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_HORN_TAC),27;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IS_SYMMETRIC]),28;
|miz}));;

add_symmetric_thm ANTI_COMMUTATOR_SYMMETRIC;;

let NEG_SYMMETRIC = Miz3_inline.prove
  (`!op s1 s inprod. is_symmetric (s,inprod) s1 op
    ==> is_symmetric (s,inprod) s1 (--op)`,
  ("@binding:Functionspaces/cfunspace.ml:1982:4:NEG_SYMMETRIC:0", {miz|!(op:(?1841285->real^2)->?1841285->real^2) s1 s inprod. (is_symmetric (s,inprod) s1 op ==> is_symmetric (s,inprod) s1 (--op))
proof
  now [sufficient2]
    let s s1 be (?1841285->real^2)->bool;
    let inprod be (?1841285->real^2)->(?1841285->real^2)->real^2;
    let op be (?1841285->real^2)->?1841285->real^2;
    thus real (--Cx (&1)) by REWRITE_TAC [REAL_CX; GSYM CX_NEG];
  end;
  forall op s1 (s :(?1841285->real^2)->bool) inprod.
      is_symmetric ((s :(?1841285->real^2)->bool),inprod) s1 op
      ==> is_symmetric ((s :(?1841285->real^2)->bool),inprod) s1
          (--Cx (&1) % op) [sufficient] by SYMMETRIC_TAC, sufficient2;
qed by REWRITE_TAC [COP_ARITH `--op = --Cx(&1) % op`], sufficient;
|miz}));;

add_symmetric_thm NEG_SYMMETRIC;;

let SCALAR_II_HERM_UNBOUND = Miz3_inline.prove
  (`!op s1 s inprod.
  is_unbounded_linear_cop s1 op /\ s1 SUBSET s  /\ (!x. x IN s1 ==> op x IN s)
  /\ (!x y. x IN s1 /\ y IN s1 ==> inprod (op x) y = -- (inprod x (op y)))
        ==> is_symmetric (s,inprod) s1 (ii % op)`,
  ("@binding:Functionspaces/cfunspace.ml:1990:4:SCALAR_II_HERM_UNBOUND:0", {miz|!(op:(?1841379->real^2)->?1841379->real^2) s1 s inprod. (is_unbounded_linear_cop s1 op /\
s1 SUBSET s /\
(forall x. x IN s1 ==> op x IN s) /\
(forall x y.
     x IN s1 /\ y IN s1 ==> inprod (op x) y = --inprod x (op y))
==> is_symmetric (s,inprod) s1 (ii % op))
proof
  let op be (?1841379->real^2)->?1841379->real^2;
  let s1 s be (?1841379->real^2)->bool;
  let inprod be (?1841379->real^2)->(?1841379->real^2)->real^2;
  assume is_unbounded_linear_cop s1 op /\
  s1 SUBSET s /\
  (forall x. x IN s1 ==> op x IN s) /\
  (forall x y.
       x IN s1 /\ y IN s1 ==> inprod (op x) y = --inprod x (op y)) [hyp];
  is_unbounded_linear_cop s1 op [part] by MESON_TAC, hyp;
  s1 SUBSET s [part2] by MESON_TAC, hyp;
  forall x. x IN s1 ==> op x IN s [part3] by MESON_TAC, hyp;
  forall x y. x IN s1 /\ y IN s1 ==> inprod (op x) y = --inprod x (op y) [part4] by MESON_TAC, hyp;
  forall x y.
      is_inner_space (s,inprod) /\ x IN s1 /\ y IN s1
      ==> y IN s /\ x IN s [sufficient] by ASSUM_LIST SET_TAC, part, part2, part3, part4;
qed by IMP_REWRITE_TAC
  [IS_SYMMETRIC;
  COP_SMUL_THM;
  INPROD_LSMUL;
  INPROD_RSMUL;
  CNJ_II;
  COMPLEX_NEG_MUL2;
  SUBSET;
  INNER_SPACE_SMUL;
  SMUL_ULINCOP], part, part2, part3, part4, sufficient;
|miz}));;

add_symmetric_thm SCALAR_II_HERM_UNBOUND;;

let COMMUTATOR_ANTI_UNBOUNDED_HERM = Miz3_inline.prove
  (`!op1 op2 s1 s2 s inprod.
  is_inner_space (s,inprod) /\
  is_symmetric (s,inprod) s1  op1 /\ is_symmetric (s,inprod) s2 op2
    ==> !x y. x IN s2 /\ op2 x IN s1 /\ x IN s1 /\ op1 x IN s2
         /\ y IN s2 /\ op2 y IN s1 /\ y IN s1 /\ op1 y IN s2
      ==> inprod (commutator op1 op2 x) y = --(inprod x (commutator op1 op2 y))`,
  ("@binding:Functionspaces/cfunspace.ml:2003:4:COMMUTATOR_ANTI_UNBOUNDED_HERM:0", {miz|!(op1:(?1841506->real^2)->?1841506->real^2) (op2:(?1841506->real^2)->?1841506->real^2) 
    (s1:(?1841506->real^2)->bool) (s2:(?1841506->real^2)->bool) (s:(?1841506->real^2)->bool) 
    (inprod:(?1841506->real^2)->(?1841506->real^2)->real^2).
    (is_inner_space:((?1841506->real^2)->bool)#((?1841506->real^2)->(?1841506->real^2)->real^2)->bool)
    ((s:(?1841506->real^2)->bool),
     (inprod:(?1841506->real^2)->(?1841506->real^2)->real^2)) /\
    (is_symmetric:((?1841506->real^2)->bool)#((?1841506->real^2)->(?1841506->real^2)->real^2)->((?1841506->real^2)->bool)->((?1841506->real^2)->?1841506->real^2)->bool)
    ((s:(?1841506->real^2)->bool),
     (inprod:(?1841506->real^2)->(?1841506->real^2)->real^2))
    (s1:(?1841506->real^2)->bool)
    (op1:(?1841506->real^2)->?1841506->real^2) /\
    (is_symmetric:((?1841506->real^2)->bool)#((?1841506->real^2)->(?1841506->real^2)->real^2)->((?1841506->real^2)->bool)->((?1841506->real^2)->?1841506->real^2)->bool)
    ((s:(?1841506->real^2)->bool),
     (inprod:(?1841506->real^2)->(?1841506->real^2)->real^2))
    (s2:(?1841506->real^2)->bool)
    (op2:(?1841506->real^2)->?1841506->real^2)
    ==> (!(x:?1841506->real^2) (y:?1841506->real^2).
             (x:?1841506->real^2) IN (s2:(?1841506->real^2)->bool) /\
             (op2:(?1841506->real^2)->?1841506->real^2)
             (x:?1841506->real^2) IN
             (s1:(?1841506->real^2)->bool) /\
             (x:?1841506->real^2) IN (s1:(?1841506->real^2)->bool) /\
             (op1:(?1841506->real^2)->?1841506->real^2)
             (x:?1841506->real^2) IN
             (s2:(?1841506->real^2)->bool) /\
             (y:?1841506->real^2) IN (s2:(?1841506->real^2)->bool) /\
             (op2:(?1841506->real^2)->?1841506->real^2)
             (y:?1841506->real^2) IN
             (s1:(?1841506->real^2)->bool) /\
             (y:?1841506->real^2) IN (s1:(?1841506->real^2)->bool) /\
             (op1:(?1841506->real^2)->?1841506->real^2)
             (y:?1841506->real^2) IN
             (s2:(?1841506->real^2)->bool)
             ==> (inprod:(?1841506->real^2)->(?1841506->real^2)->real^2)
                 ((commutator:((?1841506->real^2)->?1841506->real^2)->((?1841506->real^2)->?1841506->real^2)->(?1841506->real^2)->?1841506->real^2)
                  (op1:(?1841506->real^2)->?1841506->real^2)
                  (op2:(?1841506->real^2)->?1841506->real^2)
                 (x:?1841506->real^2))
                 (y:?1841506->real^2) =
                 (vector_neg:real^2->real^2)
                 ((inprod:(?1841506->real^2)->(?1841506->real^2)->real^2)
                  (x:?1841506->real^2)
                 ((commutator:((?1841506->real^2)->?1841506->real^2)->((?1841506->real^2)->?1841506->real^2)->(?1841506->real^2)->?1841506->real^2)
                  (op1:(?1841506->real^2)->?1841506->real^2)
                  (op2:(?1841506->real^2)->?1841506->real^2)
                 (y:?1841506->real^2)))) [1]
proof
  !(op1:(?1841506->real^2)->?1841506->real^2) (op2:(?1841506->real^2)->?1841506->real^2) 
      (s1:(?1841506->real^2)->bool) (s2:(?1841506->real^2)->bool) (s:(?1841506->real^2)->bool) 
      (inprod:(?1841506->real^2)->(?1841506->real^2)->real^2).
      (is_inner_space:((?1841506->real^2)->bool)#((?1841506->real^2)->(?1841506->real^2)->real^2)->bool)
      ((s:(?1841506->real^2)->bool),
       (inprod:(?1841506->real^2)->(?1841506->real^2)->real^2)) /\
      ((s1:(?1841506->real^2)->bool) SUBSET
       (s:(?1841506->real^2)->bool) /\
       (is_unbounded_linear_cop:((?1841506->real^2)->bool)->((?1841506->real^2)->?1841506->real^2)->bool)
       (s1:(?1841506->real^2)->bool)
       (op1:(?1841506->real^2)->?1841506->real^2) /\
       (!(x:?1841506->real^2).
            (x:?1841506->real^2) IN (s1:(?1841506->real^2)->bool)
            ==> (op1:(?1841506->real^2)->?1841506->real^2)
                (x:?1841506->real^2) IN
                (s:(?1841506->real^2)->bool)) /\
       (!(x:?1841506->real^2) (y:?1841506->real^2).
            (x:?1841506->real^2) IN (s1:(?1841506->real^2)->bool) /\
            (y:?1841506->real^2) IN (s1:(?1841506->real^2)->bool)
            ==> (inprod:(?1841506->real^2)->(?1841506->real^2)->real^2)
                (x:?1841506->real^2)
                ((op1:(?1841506->real^2)->?1841506->real^2)
                (y:?1841506->real^2)) =
                (inprod:(?1841506->real^2)->(?1841506->real^2)->real^2)
                ((op1:(?1841506->real^2)->?1841506->real^2)
                (x:?1841506->real^2))
                (y:?1841506->real^2))) /\
      (s2:(?1841506->real^2)->bool) SUBSET (s:(?1841506->real^2)->bool) /\
      (is_unbounded_linear_cop:((?1841506->real^2)->bool)->((?1841506->real^2)->?1841506->real^2)->bool)
      (s2:(?1841506->real^2)->bool)
      (op2:(?1841506->real^2)->?1841506->real^2) /\
      (!(x:?1841506->real^2).
           (x:?1841506->real^2) IN (s2:(?1841506->real^2)->bool)
           ==> (op2:(?1841506->real^2)->?1841506->real^2)
               (x:?1841506->real^2) IN
               (s:(?1841506->real^2)->bool)) /\
      (!(x:?1841506->real^2) (y:?1841506->real^2).
           (x:?1841506->real^2) IN (s2:(?1841506->real^2)->bool) /\
           (y:?1841506->real^2) IN (s2:(?1841506->real^2)->bool)
           ==> (inprod:(?1841506->real^2)->(?1841506->real^2)->real^2)
               (x:?1841506->real^2)
               ((op2:(?1841506->real^2)->?1841506->real^2)
               (y:?1841506->real^2)) =
               (inprod:(?1841506->real^2)->(?1841506->real^2)->real^2)
               ((op2:(?1841506->real^2)->?1841506->real^2)
               (x:?1841506->real^2))
               (y:?1841506->real^2))
      ==> (!(x:?1841506->real^2) (y:?1841506->real^2).
               (x:?1841506->real^2) IN (s2:(?1841506->real^2)->bool) /\
               (op2:(?1841506->real^2)->?1841506->real^2)
               (x:?1841506->real^2) IN
               (s1:(?1841506->real^2)->bool) /\
               (x:?1841506->real^2) IN (s1:(?1841506->real^2)->bool) /\
               (op1:(?1841506->real^2)->?1841506->real^2)
               (x:?1841506->real^2) IN
               (s2:(?1841506->real^2)->bool) /\
               (y:?1841506->real^2) IN (s2:(?1841506->real^2)->bool) /\
               (op2:(?1841506->real^2)->?1841506->real^2)
               (y:?1841506->real^2) IN
               (s1:(?1841506->real^2)->bool) /\
               (y:?1841506->real^2) IN (s1:(?1841506->real^2)->bool) /\
               (op1:(?1841506->real^2)->?1841506->real^2)
               (y:?1841506->real^2) IN
               (s2:(?1841506->real^2)->bool)
               ==> (x:?1841506->real^2) IN (s:(?1841506->real^2)->bool) /\
                   (y:?1841506->real^2) IN (s:(?1841506->real^2)->bool)) [2]
    by SET_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (IMP_REWRITE_TAC
  [commutator;
  IS_SYMMETRIC;
  COP_MUL_THM;
  COP_SUB_THM;
  INPROD_SUB_LDIST;
  INPROD_SUB_RDIST;
  COMPLEX_NEG_SUB;
  INPROD_SUB_LDIST;
  INPROD_SUB_RDIST;
  COMPLEX_NEG_SUB]),2;
|miz}));;

add_symmetric_thm COMMUTATOR_ANTI_UNBOUNDED_HERM;;


let II_COMMUTATOR_UNBOUNDED_HERM = Miz3_inline.prove
  (`!op1 op2 s1 s2 s inprod.
  is_inner_space (s,inprod) /\
  is_symmetric (s,inprod) s1  op1 /\ is_symmetric (s,inprod) s2 op2
   ==> is_symmetric (s,inprod) ({x| x IN s2 /\ op2 x IN s1} INTER {x| x IN s1 /\ op1 x IN s2})
   (ii % commutator op1 op2)`,
   ("@binding:Functionspaces/cfunspace.ml:2017:4:II_COMMUTATOR_UNBOUNDED_HERM:0", {miz|!op1 op2 s1 s2 (s :(?1841657->real^2)->bool) inprod.
    is_inner_space ((s :(?1841657->real^2)->bool),inprod) /\
    is_symmetric ((s :(?1841657->real^2)->bool),inprod) s1 op1 /\
    is_symmetric ((s :(?1841657->real^2)->bool),inprod) s2 op2
    ==> is_symmetric ((s :(?1841657->real^2)->bool),inprod)
        ({x | x IN s2 /\ op2 x IN s1} INTER
         {x | x IN s1 /\ op1 x IN s2})
        (cop_smul ii (commutator op1 op2)) [1]
proof
  !(s :(?1841657->real^2)->bool) s1 s2 inprod op1 op2.
      is_symmetric ((s :(?1841657->real^2)->bool),inprod) s2 op2
      ==> is_symmetric ((s :(?1841657->real^2)->bool),inprod) s1 op1
      ==> is_inner_space ((s :(?1841657->real^2)->bool),inprod)
      ==> is_unbounded_linear_cop
          ({x | x IN s2 /\ op2 x IN s1} INTER
           {x | x IN s1 /\ op1 x IN s2})
          (commutator op1 op2) [2]
  proof
    let s s1 s2 be (?1841657->real^2)->bool;
    let inprod be (?1841657->real^2)->(?1841657->real^2)->real^2;
    let op1 op2 be (?1841657->real^2)->?1841657->real^2;
    assume is_symmetric (s,inprod) s2 op2 [3];
    assume is_symmetric (s,inprod) s1 op1 [4];
    assume is_inner_space (s,inprod) [5];
    is_unbounded_linear_cop s1 op1 [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SYMMETRIC_IS_LINCOP]),5,4,3;
    is_unbounded_linear_cop s2 op2 [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SYMMETRIC_IS_LINCOP]),5,4,3;
    is_unbounded_linear_cop
    ({x | x IN s2 /\ op2 x IN s1} INTER {x | x IN s1 /\ op1 x IN s2})
    (cop_sub (cop_mul op1 op2) (cop_mul op2 op1)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 4 (ULINEARITY_TAC),5,4,3,6,7,7,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [commutator]),5,4,3,8;
  !inprod op2 op1 s1 s2 (s :(?1841657->real^2)->bool).
      is_symmetric ((s :(?1841657->real^2)->bool),inprod) s2 op2
      ==> is_symmetric ((s :(?1841657->real^2)->bool),inprod) s1 op1
      ==> is_inner_space ((s :(?1841657->real^2)->bool),inprod)
      ==> {x | x IN s2 /\ op2 x IN s1} INTER
          {x | x IN s1 /\ op1 x IN s2} SUBSET
          (s :(?1841657->real^2)->bool) [9]
  proof
    let inprod be (?1841657->real^2)->(?1841657->real^2)->real^2;
    let op2 op1 be (?1841657->real^2)->?1841657->real^2;
    let s1 s2 s be (?1841657->real^2)->bool;
    assume is_symmetric (s,inprod) s2 op2 [10];
    assume is_symmetric (s,inprod) s1 op1 [11];
    assume is_inner_space (s,inprod) [12];
    !x. (x IN s2 /\ op2 x IN s1) /\ x IN s1 /\ op1 x IN s2 ==> x IN s [13]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SUBSET; SYMMETRIC_SUBSET]),12,11,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; INTER; IN_ELIM_THM]),12,11,10,13;
  !inprod s1 s2 (s :(?1841657->real^2)->bool) op1 op2.
      is_symmetric ((s :(?1841657->real^2)->bool),inprod) s2 op2
      ==> is_symmetric ((s :(?1841657->real^2)->bool),inprod) s1 op1
      ==> is_inner_space ((s :(?1841657->real^2)->bool),inprod)
      ==> (!x.
               x IN
               {x | x IN s2 /\ op2 x IN s1} INTER
               {x | x IN s1 /\ op1 x IN s2}
               ==> commutator op1 op2 x IN
                   (s :(?1841657->real^2)->bool)) [14]
  proof
    let inprod be (?1841657->real^2)->(?1841657->real^2)->real^2;
    let s1 s2 s be (?1841657->real^2)->bool;
    let op1 op2 be (?1841657->real^2)->?1841657->real^2;
    assume is_symmetric (s,inprod) s2 op2 [15];
    assume is_symmetric (s,inprod) s1 op1 [16];
    assume is_inner_space (s,inprod) [17];
    !x.
    (x IN s2 /\ op2 x IN s1) /\ x IN s1 /\ op1 x IN s2
    ==> cfun_sub (op1 (op2 x)) (op2 (op1 x)) IN s [18]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SYMMETRIC_CLOSURE; SYMMETRIC_SUBSET; SUBSET; INNER_SPACE_SUB]),17,16,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [commutator; INTER; IN_ELIM_THM; COP_SUB_THM; COP_MUL]),17,16,15,18;
  !(s :(?1841657->real^2)->bool) s1 s2 inprod op1 op2.
      is_symmetric ((s :(?1841657->real^2)->bool),inprod) s2 op2
      ==> is_symmetric ((s :(?1841657->real^2)->bool),inprod) s1 op1
      ==> is_inner_space ((s :(?1841657->real^2)->bool),inprod)
      ==> (!x y.
               x IN
               {x | x IN s2 /\ op2 x IN s1} INTER
               {x | x IN s1 /\ op1 x IN s2} /\
               y IN
               {x | x IN s2 /\ op2 x IN s1} INTER
               {x | x IN s1 /\ op1 x IN s2}
               ==> inprod (commutator op1 op2 x) y =
                   vector_neg (inprod x (commutator op1 op2 y))) [19]
  proof
    let s s1 s2 be (?1841657->real^2)->bool;
    let inprod be (?1841657->real^2)->(?1841657->real^2)->real^2;
    let op1 op2 be (?1841657->real^2)->?1841657->real^2;
    assume is_symmetric (s,inprod) s2 op2 [20];
    assume is_symmetric (s,inprod) s1 op1 [21];
    assume is_inner_space (s,inprod) [22];
    !x y. (x IN s2 /\ x IN s1) /\ y IN s2 /\ y IN s1 ==> x IN s /\ y IN s [23]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SYMMETRIC_SUBSET; SUBSET]),22,21,20;
    !x y.
    ((x IN s2 /\ op2 x IN s1) /\ x IN s1 /\ op1 x IN s2) /\
    (y IN s2 /\ op2 y IN s1) /\
    y IN s1 /\
    op1 y IN s2
    ==> (vector_sub (inprod (op1 (op2 x)) y) (inprod (op2 (op1 x)) y) =
    vector_neg
    (vector_sub (inprod x (op1 (op2 y))) (inprod x (op2 (op1 y)))) /\
    op1 (op2 y) IN s /\
    op2 (op1 y) IN s /\
    x IN s) /\
    op1 (op2 x) IN s /\
    op2 (op1 x) IN s /\
    y IN s [24] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (IMP_REWRITE_TAC
  [SYMMETRIC_ITSELF;
  COMPLEX_FIELD (parse_term "--(a:complex-b) = b-a");
  SYMMETRIC_SUBSET;
  SYMMETRIC_CLOSURE]),22,21,20,23;
    !x y.
    ((x IN s2 /\ op2 x IN s1) /\ x IN s1 /\ op1 x IN s2) /\
    (y IN s2 /\ op2 y IN s1) /\
    y IN s1 /\
    op1 y IN s2
    ==> inprod (cfun_sub (op1 (op2 x)) (op2 (op1 x))) y =
    vector_neg (inprod x (cfun_sub (op1 (op2 y)) (op2 (op1 y)))) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (IMP_REWRITE_TAC [INPROD_SUB_RDIST; INPROD_SUB_LDIST]),22,21,20,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [commutator; INTER; IN_ELIM_THM; COP_SUB_THM; COP_MUL]),22,21,20,25;
qed by MIZ3_HOL_BRANCHES [] 4 (SYMMETRIC_TAC),2,9,14,19;
|miz}));;

add_symmetric_thm II_COMMUTATOR_UNBOUNDED_HERM;;

let EXPEC_UNBOUNDED_HERM_REAL = Miz3_inline.prove
  (`!op s1 s inprod.
  is_inner_space (s,inprod) /\ is_symmetric (s,inprod) s1  op
    ==> !state. state IN s1 ==> real (expectation inprod state op)`,
  ("@binding:Functionspaces/cfunspace.ml:2034:4:EXPEC_UNBOUNDED_HERM_REAL:0", {miz|!(op:(?1841686->real^2)->?1841686->real^2) s1 s inprod. (is_inner_space (s,inprod) /\ is_symmetric (s,inprod) s1 op
==> (forall state. state IN s1 ==> real (expectation inprod state op))) by (IMP_REWRITE_TAC [IS_SYMMETRIC; expectation; REAL_CNJ; INPROD_CNJ] THEN SIMP_TAC [SUBSET]);
|miz}));;

add_real_thms [EXPEC_UNBOUNDED_HERM_REAL; REWRITE_RULE[expectation] EXPEC_UNBOUNDED_HERM_REAL];;

let DEVIATION_UNBOUNDED_HERM_ALT = Miz3_inline.prove
  (`!op s1 s inprod state.
  is_inner_space (s,inprod) /\ is_symmetric (s,inprod) s1  op /\
  state IN s1 ==>  is_symmetric (s,inprod) (s1 INTER s1) (deviation inprod state op)`,
  ("@binding:Functionspaces/cfunspace.ml:2043:4:DEVIATION_UNBOUNDED_HERM_ALT:0", {miz|!(op:(?1841771->real^2)->?1841771->real^2) s1 s inprod state. (is_inner_space (s,inprod) /\
is_symmetric (s,inprod) s1 op /\
state IN s1
==> is_symmetric (s,inprod) (s1 INTER s1) (deviation inprod state op))
proof
  now [branch]
    let s1 s be (?1841771->real^2)->bool;
    let inprod be (?1841771->real^2)->(?1841771->real^2)->real^2;
    let op be (?1841771->real^2)->?1841771->real^2;
    let state be ?1841771->real^2;
    assume is_inner_space (s,inprod) [hyp];
    assume is_symmetric (s,inprod) s1 op [hyp2];
    assume state IN s1 [hyp3];
    thus exists s1 s.
        (is_inner_space (s,inprod) /\ is_symmetric (s,inprod) s1 op) /\
        state IN s1 by ASM_MESON_TAC
      [SYMMETRIC_SUBSET; SUBSET; SYMMETRIC_IS_LINCOP; ULINCOP_SUBSPACE], hyp, hyp2, hyp3;
  end;
  now [branch2]
    let state be ?1841771->real^2;
    let op be (?1841771->real^2)->?1841771->real^2;
    let inprod be (?1841771->real^2)->(?1841771->real^2)->real^2;
    let s1 s be (?1841771->real^2)->bool;
    assume is_inner_space (s,inprod) [hyp4];
    assume is_symmetric (s,inprod) s1 op [hyp5];
    assume state IN s1 [hyp6];
    thus s1 SUBSET s by ASM_MESON_TAC
      [SYMMETRIC_SUBSET; SUBSET; SYMMETRIC_IS_LINCOP; ULINCOP_SUBSPACE], hyp4, hyp5, hyp6;
  end;
  now [branch3]
    let state be ?1841771->real^2;
    let op be (?1841771->real^2)->?1841771->real^2;
    let s s1 be (?1841771->real^2)->bool;
    let inprod be (?1841771->real^2)->(?1841771->real^2)->real^2;
    assume is_inner_space (s,inprod) [hyp7];
    assume is_symmetric (s,inprod) s1 op [hyp8];
    assume state IN s1 [hyp9];
    thus is_cfun_subspace s1 by ASM_MESON_TAC
      [SYMMETRIC_SUBSET; SUBSET; SYMMETRIC_IS_LINCOP; ULINCOP_SUBSPACE], hyp7, hyp8, hyp9;
  end;
  forall op s1 (s :(?1841771->real^2)->bool) inprod state.
      is_inner_space ((s :(?1841771->real^2)->bool),inprod) /\
      is_symmetric ((s :(?1841771->real^2)->bool),inprod) s1 op /\
      state IN s1
      ==> is_symmetric ((s :(?1841771->real^2)->bool),inprod)
          (s1 INTER s1)
          (op - expectation inprod state op % I) [sufficient] by SYMMETRIC_TAC, branch, branch2, branch3;
qed by REWRITE_TAC [DEVIATION_ALT], sufficient;
|miz}));;

let DEVIATION_UNBOUNDED_HERM = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2050:4:DEVIATION_UNBOUNDED_HERM:0" {miz|!(op:(?1841771->real^2)->?1841771->real^2) s1 s inprod state. (is_inner_space (s,inprod) /\
is_symmetric (s,inprod) s1 op /\
state IN s1
==> is_symmetric (s,inprod) s1 (deviation inprod state op)) by REWRITE_RULE [SET_RULE `s INTER s = s`]
  DEVIATION_UNBOUNDED_HERM_ALT;
|miz});;


add_symmetric_thms [DEVIATION_UNBOUNDED_HERM; REWRITE_RULE[deviation] DEVIATION_UNBOUNDED_HERM];;


let VARIANCE_UNBOUNDED_REAL = Miz3_inline.prove
  (`!op s1 s inprod.
  is_inner_space (s,inprod) /\ is_symmetric (s,inprod) s1  op
   ==> !state. state IN s1 /\ deviation inprod state op state IN s1
   ==>  real (variance inprod state op)`,
  ("@binding:Functionspaces/cfunspace.ml:2056:4:VARIANCE_UNBOUNDED_REAL:0", {miz|!(op:(?1841805->real^2)->?1841805->real^2) s1 s inprod. (is_inner_space (s,inprod) /\ is_symmetric (s,inprod) s1 op
==> (forall state.
         state IN s1 /\ deviation inprod state op state IN s1
         ==> real (variance inprod state op)))
proof
  now [sufficient2]
    let s1 s be (?1841805->real^2)->bool;
    let inprod be (?1841805->real^2)->(?1841805->real^2)->real^2;
    let op be (?1841805->real^2)->?1841805->real^2;
    let state be ?1841805->real^2;
    assume is_inner_space (s,inprod) [hyp];
    assume is_symmetric (s,inprod) s1 op [hyp2];
    assume state IN s1 [hyp3];
    assume deviation inprod state op state IN s1 [hyp4];
    thus exists s1 s.
        (is_inner_space (s,inprod) /\
         is_symmetric (s,inprod) s1
         (deviation inprod state op ** deviation inprod state op)) /\
        state IN s1
    proof
      take {x | x IN s1 /\ deviation inprod state op x IN s1};
      (is_inner_space (s,inprod) /\
       is_symmetric (s,inprod)
       {x | x IN s1 /\ deviation inprod state op x IN s1}
       (deviation inprod state op ** deviation inprod state op)) /\
      state IN {x | x IN s1 /\ deviation inprod state op x IN s1} [sufficient3] by (ASM_SIMP_TAC [IN_ELIM_THM] THEN SYMMETRIC_TAC), hyp, hyp2, hyp3, hyp4;
    qed by Pa.EXISTS_TAC "s", hyp, hyp2, hyp3, hyp4, sufficient3;
  end;
  forall op s1 (s :(?1841805->real^2)->bool) inprod.
      is_inner_space ((s :(?1841805->real^2)->bool),inprod) /\
      is_symmetric ((s :(?1841805->real^2)->bool),inprod) s1 op
      ==> (forall state.
               state IN s1 /\ deviation inprod state op state IN s1
               ==> real
                   (expectation inprod state
                   (deviation inprod state op **
                    deviation inprod state op))) [sufficient] by REAL_TAC, sufficient2;
qed by REWRITE_TAC [variance], sufficient;
|miz}));;

add_real_thm VARIANCE_REAL;;

let is_eigen_pair_unbounded = new_definition
  `is_eigen_pair_unbounded s (op:cfun->cfun) (x,a) <=>
    is_unbounded_linear_cop s op ==> x IN s /\ op x = a % x /\ ~(x = cfun_zero)`;;



let EIGEN_PAIR_SMUL_UNBOUNDED = Miz3_inline.prove
  (`!op s v x. is_eigen_pair_unbounded s op (x,v)
    ==> !a. ~(a = Cx(&0)) ==> is_eigen_pair_unbounded s op (a % x,v)`,
  ("@binding:Functionspaces/cfunspace.ml:2074:4:EIGEN_PAIR_SMUL_UNBOUNDED:0", {miz|!(op:(?1841966->real^2)->?1841966->real^2) s v x. (is_eigen_pair_unbounded s op (x,v)
==> (forall a.
         ~(a = Cx (&0)) ==> is_eigen_pair_unbounded s op (a % x,v))) by (SIMP_TAC [is_eigen_pair_unbounded; CFUN_ENTIRE] THEN MESON_TAC [ULINCOP_SMUL; ULINCOP_SUBSPACE; CFUN_SMUL_SYM; CFUN_SUBSPACE_SMUL]);
|miz}));;

let EIGEN_PAIR_ADD_UNBOUNDED = Miz3_inline.prove
  (`!op s v x y. is_eigen_pair_unbounded s op (x,v) /\
    is_eigen_pair_unbounded s op (y,v)
        /\ ~(x + y = cfun_zero)
          ==> is_eigen_pair_unbounded  s op (x+y,v)`,
  ("@binding:Functionspaces/cfunspace.ml:2081:4:EIGEN_PAIR_ADD_UNBOUNDED:0", {miz|!(op:(?1842037->real^2)->?1842037->real^2) s v x y. (is_eigen_pair_unbounded s op (x,v) /\
is_eigen_pair_unbounded s op (y,v) /\
~(x + y = cfun_zero)
==> is_eigen_pair_unbounded s op (x + y,v)) by (SIMP_TAC [is_eigen_pair_unbounded] THEN MESON_TAC
  [ULINCOP_ADD; CFUN_ADD_LDISTRIB; ULINCOP_SUBSPACE; CFUN_SUBSPACE_ADD]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(*                              cfun norm                                    *)
(* ------------------------------------------------------------------------- *)

let cfun_norm = new_definition
 `cfun_norm inprod (x:cfun) =  sqrt(real_of_complex (inprod x x))`;;

let INPROD_SUB_SELF = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2097:4:INPROD_SUB_SELF:0" {miz|!(s:(?1842184->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> real_of_complex (inprod (x - y) (x - y)) =
    real_of_complex (inprod x x) +
    real_of_complex (inprod y y) - &2 * Re (inprod y x))
proof
  (!(s :(?1842184->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> real_of_complex
           (inprod x x + inprod y y - Cx (&2 * Re (inprod y x))) =
           real_of_complex (inprod x x) +
           real_of_complex (inprod y y) - &2 * Re (inprod y x)) [sufficient] by IMP_REWRITE_TAC
    [REAL_OF_COMPLEX_ADD;
    REAL_OF_COMPLEX_CX;
    REAL_OF_COMPLEX_SUB;
    INPROD_SELF_REAL;
    REAL_CX;
    REAL_SUB];
qed by IMP_REWRITE_TAC
  [INNER_SPACE_SUB;
  INPROD_SUB_LDIST;
  INPROD_SUB_RDIST;
  COMPLEX_FIELD `x:complex - y - (z - h) = x + h - (z+y)`;
  INPROD_ADD_CNJ], sufficient;
|miz});;

let INPROD_ADD_SELF = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2106:4:INPROD_ADD_SELF:0" {miz|!(s:(?1842333->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> real_of_complex (inprod (x + y) (x + y)) =
    real_of_complex (inprod x x) +
    real_of_complex (inprod y y) +
    &2 * Re (inprod x y))
proof
  (!(s :(?1842333->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> real_of_complex
           (inprod x x + inprod y y + Cx (&2 * Re (inprod x y))) =
           real_of_complex (inprod x x) +
           real_of_complex (inprod y y) +
           &2 * Re (inprod x y)) [sufficient] by IMP_REWRITE_TAC
    [REAL_OF_COMPLEX_ADD;
    REAL_OF_COMPLEX_CX;
    INPROD_SELF_REAL;
    REAL_CX;
    REAL_ADD];
qed by IMP_REWRITE_TAC
  [INNER_SPACE_ADD;
  INPROD_ADD_LDIST;
  INPROD_ADD_RDIST;
  COMPLEX_FIELD `((x:complex) + y) + z + h = x + h + (y+z)`;
  INPROD_ADD_CNJ], sufficient;
|miz});;

let INPROD_TRIANGLE_INEQ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2116:4:INPROD_TRIANGLE_INEQ:0" {miz|!(s:(?1842621->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> real_of_complex (inprod (x + y) (x + y)) <=
    (sqrt (real_of_complex (inprod x x)) +
     sqrt (real_of_complex (inprod y y))) pow
    2)
proof
  (!(s :(?1842621->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> Re (inprod x y) <=
           sqrt (real_of_complex (inprod x x)) *
           sqrt (real_of_complex (inprod y y)) /\
           &0 < &2) [sufficient4] by MESON_TAC
    [GEN_ALL (Pa.SPEC "Re z" REAL_ABS_LE);
    COMPLEX_NORM_GE_RE_IM;
    REAL_INT_LT_CONV `&0 < &2`;
    SCHWARZ_INEQUALITY2;
    REAL_LE_TRANS];
  (!(s :(?1842621->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> real_of_complex (inprod (x + y) (x + y)) <=
           real_of_complex (inprod x x) +
           real_of_complex (inprod y y) +
           &2 *
           sqrt (real_of_complex (inprod x x)) *
           sqrt (real_of_complex (inprod y y))) [sufficient3] by IMP_REWRITE_TAC
    [INPROD_ADD_SELF; REAL_ADD_ASSOC; REAL_LE_LADD_IMP; REAL_LE_LMUL_EQ], sufficient4;
  (!(s :(?1842621->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> real_of_complex (inprod (x + y) (x + y)) <=
           sqrt (real_of_complex (inprod x x)) pow 2 +
           sqrt (real_of_complex (inprod y y)) pow 2 +
           &2 *
           sqrt (real_of_complex (inprod x x)) *
           sqrt (real_of_complex (inprod y y))) [sufficient2] by IMP_REWRITE_TAC [SQRT_POW_2; INPROD_SELF_POS], sufficient3;
  (!(s :(?1842621->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> real_of_complex (inprod (x + y) (x + y)) <=
           (sqrt (real_of_complex (inprod x x)) +
            sqrt (real_of_complex (inprod y y))) *
           (sqrt (real_of_complex (inprod x x)) +
            sqrt (real_of_complex (inprod y y)))) [sufficient] by SIMP_TAC
    [REAL_ADD_LDISTRIB;
    REAL_ADD_RDISTRIB;
    REAL_MUL_SYM;
    GSYM REAL_ADD_ASSOC;
    REAL_ARITH `x*x+x*y+x*y+y*y = x pow 2 + y pow 2 + &2*x*y`], sufficient2;
qed by REWRITE_TAC [REAL_POW_2], sufficient;
|miz});;

let INPROD_TRIANGLE_INEQ2 = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2130:4:INPROD_TRIANGLE_INEQ2:0" {miz|!(s:(?1842741->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> sqrt (real_of_complex (inprod (x + y) (x + y))) <=
    sqrt (real_of_complex (inprod x x)) +
    sqrt (real_of_complex (inprod y y))) by exec_tactic "let REAL_MANOP =\n  GEN_ALL\n    (Pa.SPECL [\"sqrt x\"; \"sqrt y + sqrt z\"]\n       (GEN_ALL\n          (REAL_ARITH\n             (parse_term\n                \"&0 <= x /\\\\ &0<= y ==> ( x <= y <=> abs x <= abs y)\")))) in\nIMP_REWRITE_TAC\n  [REAL_MANOP;\n  REAL_LE_SQUARE_ABS;\n  SQRT_POW_2;\n  INPROD_TRIANGLE_INEQ;\n  INPROD_SELF_POS;\n  SQRT_POS_LE;\n  INNER_SPACE_ADD;\n  REAL_LE_ADD]";
|miz});;

let CFUN_NORM_SUB = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2140:4:CFUN_NORM_SUB:0" {miz|(!(s :(?1842856->real^2)->bool).
 !inprod x y.
     is_inner_space (s,inprod) /\ x IN s /\ y IN s
     ==> cfun_norm inprod (cfun_sub x y) =
         cfun_norm inprod (cfun_sub y x)) [1]
proof
  (!(s :(?1842856->real^2)->bool).
   !inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> sqrt
           (real_add (real_of_complex (inprod x x))
           (real_sub (real_of_complex (inprod y y))
           (Re (vector_add (inprod x y) (inprod y x))))) =
           sqrt
           (real_add (real_of_complex (inprod y y))
           (real_sub (real_of_complex (inprod x x))
           (Re (vector_add (inprod x y) (inprod y x)))))) [2]
    by REWRITE_TAC [REAL_ARITH (parse_term "(x:real)+y-z = y+x-z")];
  (!(s :(?1842856->real^2)->bool).
   !inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> sqrt
           (real_add (real_of_complex (inprod x x))
           (real_sub (real_of_complex (inprod y y))
           (Re (vector_add (inprod y x) (inprod x y))))) =
           sqrt
           (real_add (real_of_complex (inprod y y))
           (real_sub (real_of_complex (inprod x x))
           (Re (vector_add (inprod x y) (inprod y x)))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_SIMP_TAC [COMPLEX_ADD_SYM]),2;
  (!(s :(?1842856->real^2)->bool).
   !inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> sqrt
           (real_add (real_of_complex (inprod x x))
           (real_sub (real_of_complex (inprod y y))
           (Re (Cx (real_mul (real_of_num 2) (Re (inprod y x))))))) =
           sqrt
           (real_add (real_of_complex (inprod y y))
           (real_sub (real_of_complex (inprod x x))
           (Re (Cx (real_mul (real_of_num 2) (Re (inprod x y)))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (IMP_REWRITE_TAC [GSYM INPROD_ADD_CNJ]),3;
  (!(s :(?1842856->real^2)->bool).
   !inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> sqrt
           (real_add (real_of_complex (inprod x x))
           (real_sub (real_of_complex (inprod y y))
           (real_mul (real_of_num 2) (Re (inprod y x))))) =
           sqrt
           (real_add (real_of_complex (inprod y y))
           (real_sub (real_of_complex (inprod x x))
           (real_mul (real_of_num 2) (Re (inprod x y)))))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM (Pa.SPEC "&2 *Re r" RE_CX)]),4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (IMP_REWRITE_TAC [cfun_norm; INPROD_SUB_SELF]),5;
|miz});;

let CFUN_NORM_SUB_INEQ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2149:4:CFUN_NORM_SUB_INEQ:0" {miz|!(s:(?1842995->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> cfun_norm inprod x - cfun_norm inprod y <= cfun_norm inprod (x - y))
proof
  (!(s :(?1842995->real^2)->bool).
   forall inprod x y.
       is_inner_space (s,inprod) /\ x IN s /\ y IN s
       ==> cfun_norm inprod (x - y + y) - cfun_norm inprod y <=
           cfun_norm inprod (x - y)) [sufficient] by IMP_REWRITE_TAC
    [INPROD_TRIANGLE_INEQ2; REAL_LE_SUB_RADD; cfun_norm; INNER_SPACE_SUB];
qed by exec_tactic "let arrange =\n  MESON [CFUN_ARITH (parse_term \"x = (x:cfun) - y + y\")]\n    (parse_term\n       \"cfun_norm inprod x - cfun_norm inprod y =\\n        cfun_norm inprod (x-y+y) - cfun_norm inprod y\") in\nONCE_REWRITE_TAC [arrange]", sufficient;
|miz});;
let cfun_dist = new_definition
 `cfun_dist (inprod:inprod) (x:cfun) (y:cfun) =
    sqrt (real_of_complex(inprod (x-y) (x-y)))`;;

let CFUN_DIST_TRIANGLE_ADD = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2162:4:CFUN_DIST_TRIANGLE_ADD:0" {miz|!(s:(?1843171->real^2)->bool) inprod x y x' y'. (is_inner_space (s,inprod) /\ x IN s /\ y IN s /\ x' IN s /\ y' IN s
==> cfun_dist inprod (x + y) (x' + y') <=
    cfun_dist inprod x x' + cfun_dist inprod y y') by IMP_REWRITE_TAC
  [cfun_dist;
  CFUN_ARITH `((x:cfun)+y)-(x'+y') = x-x'+y-y'`;
  INPROD_TRIANGLE_INEQ2;
  INNER_SPACE_SUB;
  INPROD_SELF_POS;
  SQRT_POS_LE;
  SQRT_MONO_LE;
  REAL_ABS_REFL;
  SQRT_POW_2;
  POW_2_SQRT];
|miz});;

let CFUN_DIST_REFL =  (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2170:4:CFUN_DIST_REFL:0" {miz|!(s:(?1843196->real^2)->bool) inprod x. (is_inner_space (s,inprod) ==> cfun_dist inprod x x = &0) by (REWRITE_TAC [cfun_dist; CFUN_SUB_REFL] THEN MESON_TAC [INPROD_ZERO; SQRT_0; REAL_OF_COMPLEX_CX]);
|miz});;
let CFUN_NORM_0 = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2174:4:CFUN_NORM_0:0" {miz|!(s:(?1843237->real^2)->bool) inprod. (is_inner_space (s,inprod) ==> cfun_norm inprod cfun_zero = &0) by MESON_TAC [cfun_norm; INPROD_ZERO; REAL_OF_COMPLEX_CX; SQRT_0];
|miz});;

let CFUN_NORM_EQ_0 = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2178:4:CFUN_NORM_EQ_0:0" {miz|!(s:(?1843280->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s
==> (cfun_norm inprod x = &0 <=> (x equv cfun_zero) inprod)) by MESON_TAC
  [cfun_norm; SQRT_EQ_0; REAL_OF_COMPLEX_ZERO; INPROD_NORM; GSYM EQUV_ZERO];
|miz});;


let CFUN_NORM_POS_LE = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2183:4:CFUN_NORM_POS_LE:0" {miz|!(s:(?1843293->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s ==> &0 <= cfun_norm inprod x) by MESON_TAC [cfun_norm; SQRT_POS_LE; INPROD_SELF_POS];
|miz});;

let CFUN_NORM_POW2 = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2187:4:CFUN_NORM_POW2:0" {miz|!(s:(?1843327->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s
==> cfun_norm inprod x pow 2 = real_of_complex (inprod x x)) by MESON_TAC [cfun_norm; SQRT_POW_2; INPROD_SELF_POS];
|miz});;

let CFUN_NORM_INPROD_0 = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2191:4:CFUN_NORM_INPROD_0:0" {miz|!(s:(?1843367->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s
==> (cfun_norm inprod x = &0 <=> real_of_complex (inprod x x) = &0)) by MESON_TAC [cfun_norm; INPROD_SELF_POS; SQRT_EQ_0];
|miz});;

let CFUN_NORM_NZ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2196:4:CFUN_NORM_NZ:0" {miz|!(s:(?1843447->real^2)->bool) inprod x. (is_inner_space (s,inprod) /\ x IN s
==> (~(x equv cfun_zero) inprod <=> &0 < cfun_norm inprod x)) by (IMP_REWRITE_TAC [GSYM CFUN_NORM_EQ_0] THEN MESON_TAC
  [REAL_ARITH ` y <= x ==>  (~(x=y) <=> y < x)`;
  CFUN_NORM_POS_LE]);
|miz});;

let CFUN_NORM_SMUL = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2202:4:CFUN_NORM_SMUL:0" {miz|!(s:(?1843506->real^2)->bool) inprod x a. (is_inner_space (s,inprod) /\ x IN s
==> cfun_norm inprod (a % x) = norm a * cfun_norm inprod x)
proof
  forall s inprod x a.
      (is_inner_space :((?1843506->real^2)->bool)#((?1843506->real^2)->(?1843506->real^2)->real^2)->bool)
      (s,inprod) /\
      x IN s
      ==> sqrt
          (real_of_complex
          (Cx ((norm :real^2->real) a pow 2) * inprod x x)) =
          (norm :real^2->real) a * sqrt (real_of_complex (inprod x x)) [sufficient2] by IMP_REWRITE_TAC
    [REAL_CX;
    INPROD_SELF_REAL;
    REAL_OF_COMPLEX_MUL;
    REAL_OF_COMPLEX_CX;
    SQRT_MUL;
    INPROD_SELF_POS;
    REAL_LE_POW_2;
    POW_2_SQRT;
    NORM_POS_LE];
  (!(s :(?1843506->real^2)->bool).
   forall inprod x a.
       is_inner_space (s,inprod) /\ x IN s
       ==> sqrt (real_of_complex (cnj a * a * inprod x x)) =
           norm a * sqrt (real_of_complex (inprod x x))) [sufficient] by REWRITE_TAC
    [COMPLEX_MUL_ASSOC;
    COMPLEX_MUL_CNJ;
    COMPLEX_POW_2;
    GSYM CX_MUL;
    GSYM REAL_POW_2], sufficient2;
qed by IMP_REWRITE_TAC [cfun_norm; INPROD_RSMUL; INPROD_LSMUL; INNER_SPACE_SMUL], sufficient;
|miz});;

let CFUN_DIST_NZ = (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2211:4:CFUN_DIST_NZ:0" {miz|!(s:(?1843524->real^2)->bool) inprod x y. (is_inner_space (s,inprod) /\ x IN s /\ y IN s
==> (~(x equv y) inprod <=> &0 < cfun_dist inprod x y)) by (REWRITE_TAC [cfun_dist; GSYM cfun_norm] THEN MESON_TAC [CFUN_NORM_NZ; EQUV_SUB_ZERO; INNER_SPACE_SUB]);
|miz});;
(* ------------------------------------------------------------------------- *)
(* FINITE/INFINITE summation of cfun                                         *)
(* ------------------------------------------------------------------------- *)


let cfun_sum = new_definition`cfun_sum = iterate cfun_add`;;

let NEUTRAL_CFUN_ADD = Miz3_inline.prove
(`neutral cfun_add = cfun_zero`,("@binding:Functionspaces/cfunspace.ml:2225:4:NEUTRAL_CFUN_ADD:0", {miz|(neutral :((?1843578->real^2)->(?1843578->real^2)->?1843578->real^2)->?1843578->real^2)
(+) =
cfun_zero
proof
  forall y.
      (\(x :?1843578->real^2).
           forall y.
               (x :?1843578->real^2) + y = y /\
               y + (x :?1843578->real^2) = y)
      y <=>
      y = cfun_zero [sufficient2] by MESON_TAC [CFUN_ADD_LID; CFUN_ADD_RID];
  (@(x :?1843578->real^2).
       forall y.
           (x :?1843578->real^2) + y = y /\ y + (x :?1843578->real^2) = y) =
  cfun_zero [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [neutral], sufficient;
|miz}));;

let MONOIDAL_CFUN_ADD = Miz3_inline.prove
 (`monoidal cfun_add`,
  ("@binding:Functionspaces/cfunspace.ml:2230:4:MONOIDAL_CFUN_ADD:0", {miz|(monoidal :((?1843582->real^2)->(?1843582->real^2)->?1843582->real^2)->bool)
(+) by (REWRITE_TAC [monoidal; NEUTRAL_CFUN_ADD] THEN CFUN_ARITH_TAC);
|miz}));;

let CFUN_SUM_CLAUSES = Miz3_inline.prove
 (`(!f. cfun_sum {} f = cfun_zero) /\
 (!x f s. FINITE s ==>
         cfun_sum (x INSERT s) f =
         (if x IN s then cfun_sum s f else f x + cfun_sum s f))`,
 ("@binding:Functionspaces/cfunspace.ml:2234:4:CFUN_SUM_CLAUSES:0", {miz|(forall (f :?1843597->?1843598->real^2).
     cfun_sum {} (f :?1843597->?1843598->real^2) = cfun_zero) /\
(forall x (f :?1843639->?1843646->real^2) s.
     FINITE s
     ==> cfun_sum (x INSERT s) (f :?1843639->?1843646->real^2) =
         (if x IN s
          then cfun_sum s (f :?1843639->?1843646->real^2)
          else (f :?1843639->?1843646->real^2) x +
               cfun_sum s (f :?1843639->?1843646->real^2)))
proof
  (forall (f :?1843597->?1843598->real^2).
       iterate (+) {} (f :?1843597->?1843598->real^2) = neutral (+)) /\
  (forall x (f :?1843639->?1843646->real^2) s.
       FINITE s
       ==> iterate (+) (x INSERT s) (f :?1843639->?1843646->real^2) =
           (if x IN s
            then iterate (+) s (f :?1843639->?1843646->real^2)
            else (f :?1843639->?1843646->real^2) x +
                 iterate (+) s (f :?1843639->?1843646->real^2))) [sufficient] by (ONCE_REWRITE_TAC [SWAP_FORALL_THM] THEN MESON_TAC [ITERATE_CLAUSES; MONOIDAL_CFUN_ADD]);
qed by REWRITE_TAC [cfun_sum; GSYM NEUTRAL_CFUN_ADD], sufficient;
|miz}));;

let CFUN_SUM_CLAUSES_NUMSEG =
  (Miz3_inline.theorem "@binding:Functionspaces/cfunspace.ml:2243:4:CFUN_SUM_CLAUSES_NUMSEG:0" {miz|parameter f be num->?1843582->real^2;
(forall m. cfun_sum (m..0) f = (if m = 0 then f 0 else neutral (+))) /\
(forall m n.
     cfun_sum (m..SUC n) f =
     (if m <= SUC n
      then cfun_sum (m..n) f + f (SUC n)
      else cfun_sum (m..n) f)) by REWRITE_RULE [GSYM NEUTRAL_CFUN_ADD; GSYM cfun_sum]
  (MATCH_MP ITERATE_CLAUSES_NUMSEG MONOIDAL_CFUN_ADD);
|miz});;
 let CFUN_SUM_CLAUSES_LEFT = Miz3_inline.prove
 (`!f m n. m <= n ==> cfun_sum (m..n) f = f(m) + cfun_sum(m+1..n) f`,
  ("@binding:Functionspaces/cfunspace.ml:2246:5:CFUN_SUM_CLAUSES_LEFT:0", {miz|!(f:num->?1843692->real^2) m n. (m <= n ==> cfun_sum (m..n) f = f m + cfun_sum (m + 1..n) f) by (SIMP_TAC [GSYM NUMSEG_LREC; CFUN_SUM_CLAUSES; FINITE_NUMSEG; IN_NUMSEG] THEN ARITH_TAC);
|miz}));;

let CFUN_SUM_IMAGE = Miz3_inline.prove
 (`!f g s. (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y))
           ==> (cfun_sum (IMAGE f s) g = cfun_sum s (g o f))`,
  ("@binding:Functionspaces/cfunspace.ml:2251:4:CFUN_SUM_IMAGE:0", {miz|!(f:?1843769->?1843743) (g:?1843743->?1843765->real^2) s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> cfun_sum (IMAGE f s) g = cfun_sum s (g o f))
proof
  (monoidal :((?1843765->real^2)->(?1843765->real^2)->?1843765->real^2)->bool)
  (+) [sufficient2] by REWRITE_TAC [MONOIDAL_CFUN_ADD];
  forall f (g :?1843743->?1843765->real^2) s.
      (forall (x :?1843769) y.
           (x :?1843769) IN s /\ y IN s /\ f (x :?1843769) = f y
           ==> (x :?1843769) = y)
      ==> iterate (+) (IMAGE f s) (g :?1843743->?1843765->real^2) =
          iterate (+) s ((g :?1843743->?1843765->real^2) o f) [sufficient] by MATCH_MP_TAC ITERATE_IMAGE, sufficient2;
qed by REWRITE_TAC [cfun_sum; GSYM NEUTRAL_CFUN_ADD], sufficient;
|miz}));;

let NUMSEG_EMPTY_IMP = Miz3_inline.prove(`!m n. n < m ==> (m..n = {}) `,
   ("@binding:Functionspaces/cfunspace.ml:2257:4:NUMSEG_EMPTY_IMP:0", {miz|forall m n. n < m ==> m..n = {} by SIMP_TAC [NUMSEG_EMPTY];
|miz}) );;

let CFUN_SUM_TRIV_NUMSEG = Miz3_inline.prove
 (`!m n f. n < m ==> cfun_sum (m..n) f = cfun_zero`,
   ("@binding:Functionspaces/cfunspace.ml:2260:4:CFUN_SUM_TRIV_NUMSEG:0", {miz|!m n (f:num->?1843818->real^2). (n < m ==> cfun_sum (m..n) f = cfun_zero) by SIMP_TAC [NUMSEG_EMPTY_IMP; CFUN_SUM_CLAUSES];
|miz}));;

let CFUN_SUM_OFFSET = Miz3_inline.prove
 (`!p f m n. cfun_sum(m+p..n+p) f = cfun_sum(m..n) (\i. f(i + p))`,
  ("@binding:Functionspaces/cfunspace.ml:2264:4:CFUN_SUM_OFFSET:0", {miz|!p (f:num->?1843854->real^2) m n. (cfun_sum (m + p..n + p) f = cfun_sum (m..n) (\i. f (i + p))) by (SIMP_TAC [NUMSEG_OFFSET_IMAGE; CFUN_SUM_IMAGE; EQ_ADD_RCANCEL; FINITE_NUMSEG] THEN REWRITE_TAC [o_DEF]);
|miz}));;

let CFUN_SUM_OFFSET_0 = Miz3_inline.prove
 (`!f m n. m <= n ==> (cfun_sum(m..n) f = cfun_sum(0..n-m) (\i. f(i + m)))`,
  ("@binding:Functionspaces/cfunspace.ml:2270:4:CFUN_SUM_OFFSET_0:0", {miz|!(f:num->?1843929->real^2) m n. (m <= n ==> cfun_sum (m..n) f = cfun_sum (0..n - m) (\i. f (i + m))) by SIMP_TAC [GSYM CFUN_SUM_OFFSET; ADD_CLAUSES; SUB_ADD];
|miz}));;

let CFUN_SUM_CONST = Miz3_inline.prove
 (`!c s. FINITE s ==> (cfun_sum s (\n. c) = Cx(&(CARD s)) % c)`,
  ("@binding:Functionspaces/cfunspace.ml:2274:4:CFUN_SUM_CONST:0", {miz|!(c:?1843998->real^2) (s:?1843986->bool). (FINITE s ==> cfun_sum s (\n. c) = Cx (&(CARD s)) % c)
proof
  let c be ?1843998->real^2;
  cfun_zero = Cx (&0) % c [first] by CFUN_ARITH_TAC;
  now [second]
    let x be ?1843986;
    let s be ?1843986->bool;
    assume cfun_sum s (\n. c) = Cx (&(CARD s)) % c [hyp];
    assume ~(x IN s) [hyp2];
    assume FINITE s [hyp3];
    thus c + Cx (&(CARD s)) % c = Cx (&(CARD s) + &1) % c by CFUN_ARITH_TAC, hyp, hyp2, hyp3;
  end;
  cfun_zero = Cx (&0) % c /\
  (forall x (s :?1843986->bool).
       cfun_sum (s :?1843986->bool) (\n. c) =
       Cx (&(CARD (s :?1843986->bool))) % c /\
       ~(x IN (s :?1843986->bool)) /\
       FINITE (s :?1843986->bool)
       ==> c + Cx (&(CARD (s :?1843986->bool))) % c =
           Cx (&(CARD (s :?1843986->bool)) + &1) % c) [sufficient2] by REPEAT STRIP_TAC, first, second;
  (cfun_sum:(?1843986->bool)->(?1843986->?1843998->real^2)->?1843998->real^2)
  {}
  (\(n:?1843986). (c:?1843998->real^2)) =
  Cx (&((CARD:(?1843986->bool)->num) {})) % (c:?1843998->real^2) /\
  (forall (x:?1843986) (s:?1843986->bool).
       (cfun_sum:(?1843986->bool)->(?1843986->?1843998->real^2)->?1843998->real^2)
       (s:?1843986->bool)
       (\(n:?1843986). (c:?1843998->real^2)) =
       Cx (&((CARD:(?1843986->bool)->num) (s:?1843986->bool))) %
       (c:?1843998->real^2) /\
       ~((x:?1843986) IN (s:?1843986->bool)) /\
       (FINITE:(?1843986->bool)->bool) (s:?1843986->bool)
       ==> (cfun_sum:(?1843986->bool)->(?1843986->?1843998->real^2)->?1843998->real^2)
           ((x:?1843986) INSERT (s:?1843986->bool))
           (\(n:?1843986). (c:?1843998->real^2)) =
           Cx
           (&((CARD:(?1843986->bool)->num)
             ((x:?1843986) INSERT (s:?1843986->bool)))) %
           (c:?1843998->real^2)) [sufficient] by SIMP_TAC [CFUN_SUM_CLAUSES; CARD_CLAUSES; GSYM REAL_OF_NUM_SUC], sufficient2;
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let CFUN_SUM_EQ_0 = Miz3_inline.prove
 (`!f s. (!x:A. x IN s ==> (f(x) = cfun_zero)) ==> (cfun_sum s f = cfun_zero)`,
  ("@binding:Functionspaces/cfunspace.ml:2280:4:CFUN_SUM_EQ_0:0", {miz|!(f:A->?1844034->real^2) s. ((forall x. x IN s ==> f x = cfun_zero) ==> cfun_sum s f = cfun_zero) by (REWRITE_TAC [cfun_sum; GSYM NEUTRAL_CFUN_ADD] THEN SIMP_TAC [ITERATE_EQ_NEUTRAL; MONOIDAL_CFUN_ADD]);
|miz}));;

let CFUN_SUM_0 = Miz3_inline.prove
 (`!s:A->bool. cfun_sum s (\n. cfun_zero) = cfun_zero`,
  ("@binding:Functionspaces/cfunspace.ml:2285:4:CFUN_SUM_0:0", {miz|!s. ((cfun_sum :(A->bool)->(A->?1844050->real^2)->?1844050->real^2) s
(\n. cfun_zero) =
cfun_zero) by SIMP_TAC [CFUN_SUM_EQ_0];
|miz}));;



let CFUN_SUM_EQ = Miz3_inline.prove
 (`!f g s. (!x. x IN s ==> (f x = g x)) ==> (cfun_sum s f = cfun_sum s g)`,
  ("@binding:Functionspaces/cfunspace.ml:2291:4:CFUN_SUM_EQ:0", {miz|!(f:?1844079->?1844090->real^2) g s. ((forall x. x IN s ==> f x = g x) ==> cfun_sum s f = cfun_sum s g)
proof
  (monoidal :((?1844090->real^2)->(?1844090->real^2)->?1844090->real^2)->bool)
  (+) [sufficient2] by REWRITE_TAC [MONOIDAL_CFUN_ADD];
  forall (f :?1844079->?1844090->real^2) g s.
      (forall x. x IN s ==> (f :?1844079->?1844090->real^2) x = g x)
      ==> iterate (+) s (f :?1844079->?1844090->real^2) = iterate (+) s g [sufficient] by MATCH_MP_TAC ITERATE_EQ, sufficient2;
qed by REWRITE_TAC [cfun_sum], sufficient;
|miz}));;


let CFUN_SUM_SING = Miz3_inline.prove
 (`!f x. cfun_sum {x} f = f(x)`,
  ("@binding:Functionspaces/cfunspace.ml:2297:4:CFUN_SUM_SING:0", {miz|!(f:?1844111->?1844106->real^2) x. (cfun_sum {x} f = f x) by SIMP_TAC [CFUN_SUM_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; CFUN_ADD_RID];
|miz}));;

let CFUN_SUM_SING_NUMSEG = Miz3_inline.prove
 (`!f n. cfun_sum(n..n) f = f(n)`,
  ("@binding:Functionspaces/cfunspace.ml:2301:4:CFUN_SUM_SING_NUMSEG:0", {miz|!(f:num->?1844127->real^2) n. (cfun_sum (n..n) f = f n) by SIMP_TAC [CFUN_SUM_SING; NUMSEG_SING];
|miz}));;

let CFUN_SUM_EQ_NUMSEG = Miz3_inline.prove
 (`!f g m n. (!i. m <= i /\ i <= n ==> (f(i) = g(i)))
             ==> (cfun_sum(m..n) f = cfun_sum(m..n) g)`,
  ("@binding:Functionspaces/cfunspace.ml:2305:4:CFUN_SUM_EQ_NUMSEG:0", {miz|!(f:num->?1844181->real^2) g m n. ((forall i. m <= i /\ i <= n ==> f i = g i)
==> cfun_sum (m..n) f = cfun_sum (m..n) g) by MESON_TAC [CFUN_SUM_EQ; FINITE_NUMSEG; IN_NUMSEG];
|miz}));;

let CFUN_SUM_IN_SPC = Miz3_inline.prove
 (`!g spc. is_cfun_subspace spc /\ (!n. g n IN spc) ==> !s. FINITE s
    ==> cfun_sum s g IN spc`,
    ("@binding:Functionspaces/cfunspace.ml:2310:4:CFUN_SUM_IN_SPC:0", {miz|!(g:?1844206->?1844221->real^2) spc. (is_cfun_subspace spc /\ (forall n. g n IN spc)
==> (forall s. FINITE s ==> cfun_sum s g IN spc))
proof
  let g be ?1844206->?1844221->real^2;
  let spc be (?1844221->real^2)->bool;
  assume is_cfun_subspace spc /\ (forall n. g n IN spc) [hyp];
  cfun_sum {} g IN spc /\
  (forall x s.
       cfun_sum s g IN spc /\ ~(x IN s) /\ FINITE s
       ==> cfun_sum (x INSERT s) g IN spc) [sufficient] by (SIMP_TAC [CFUN_SUM_CLAUSES] THEN ASM_SIMP_TAC [CFUN_SUBSPACE_ZERO; CFUN_SUBSPACE_ADD]), hyp;
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let SLINEAR_CFUN_SUM = Miz3_inline.prove
 (`! spc f g.  is_cfun_subspace spc /\  (!n. g n IN spc)
     /\ is_set_linear_cop spc f
   ==> !s. FINITE s  ==> (f(cfun_sum s g) = cfun_sum s (f o g))`,
  ("@binding:Functionspaces/cfunspace.ml:2318:4:SLINEAR_CFUN_SUM:0", {miz|!spc (f:(?1844270->real^2)->?1844274->real^2) (g:?1844278->?1844270->real^2). (is_cfun_subspace spc /\
(forall n. g n IN spc) /\
is_set_linear_cop spc f
==> (forall s. FINITE s ==> f (cfun_sum s g) = cfun_sum s (f o g)))
proof
  let spc be (?1844270->real^2)->bool;
  let f be (?1844270->real^2)->?1844274->real^2;
  let g be ?1844278->?1844270->real^2;
  assume is_cfun_subspace spc /\
  (forall n. g n IN spc) /\
  is_set_linear_cop spc f [hyp];
  f cfun_zero = cfun_zero [first] by ASM_MESON_TAC [SLINCOP_CFUN_ZERO], hyp;
  now [second]
    let x be ?1844278;
    let s be ?1844278->bool;
    assume f (cfun_sum s g) = cfun_sum s (f o g) [hyp2];
    assume ~(x IN s) [hyp3];
    assume FINITE s [hyp4];
    thus f (g x + cfun_sum s g) = (f o g) x + cfun_sum s (f o g)
    proof
      exists s'.
          f (g x) + cfun_sum s (f o g) = (f o g) x + cfun_sum s (f o g) /\
          is_set_linear_cop s' f /\
          g x IN s' /\
          cfun_sum s g IN s' [sufficient3]
      proof
        take spc;
      qed by ASM_SIMP_TAC [CFUN_SUM_IN_SPC; o_DEF], hyp, hyp4;
    qed by IMP_REWRITE_TAC [SLINCOP_ADD], hyp, hyp2, hyp3, hyp4, sufficient3;
  end;
  f cfun_zero = cfun_zero /\
  (forall x s.
       f (cfun_sum s g) = cfun_sum s (f o g) /\ ~(x IN s) /\ FINITE s
       ==> f (g x + cfun_sum s g) = (f o g) x + cfun_sum s (f o g)) [sufficient2] by REPEAT STRIP_TAC, hyp, first, second;
  f (cfun_sum {} g) = cfun_sum {} (f o g) /\
  (forall x s.
       f (cfun_sum s g) = cfun_sum s (f o g) /\ ~(x IN s) /\ FINITE s
       ==> f (cfun_sum (x INSERT s) g) = cfun_sum (x INSERT s) (f o g)) [sufficient] by SIMP_TAC [CFUN_SUM_CLAUSES], hyp, sufficient2;
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let SLINEAR_CFUN_SUM_IMP = Miz3_inline.prove
 (`! spc f g s.  is_cfun_subspace spc /\  (!n. g n IN spc)
   /\ is_set_linear_cop spc f
        /\FINITE s  ==> (f(cfun_sum s g) = cfun_sum s (f o g))`,
 ("@binding:Functionspaces/cfunspace.ml:2329:4:SLINEAR_CFUN_SUM_IMP:0", {miz|!spc (f:(?1844329->real^2)->?1844333->real^2) (g:?1844337->?1844329->real^2) s. (is_cfun_subspace spc /\
(forall n. g n IN spc) /\
is_set_linear_cop spc f /\
FINITE s
==> f (cfun_sum s g) = cfun_sum s (f o g)) by MESON_TAC [SLINEAR_CFUN_SUM];
|miz}));;

let LINEAR_CFUN_SUM = Miz3_inline.prove
 (`!f g s. is_linear_cop f /\ FINITE s ==>
        (f(cfun_sum s g) = cfun_sum s (f o g))`,
  ("@binding:Functionspaces/cfunspace.ml:2335:4:LINEAR_CFUN_SUM:0", {miz|!(f:(?1844368->real^2)->?1844372->real^2) (g:?1844376->?1844368->real^2) s. (is_linear_cop f /\ FINITE s ==> f (cfun_sum s g) = cfun_sum s (f o g))
proof
  let f be (?1844368->real^2)->?1844372->real^2;
  let g be ?1844376->?1844368->real^2;
  is_linear_cop f
  ==> (forall s. FINITE s ==> f (cfun_sum s g) = cfun_sum s (f o g)) [sufficient]
  proof
    assume is_linear_cop f [hyp];
    f (cfun_sum {} g) = cfun_sum {} (f o g) /\
    (forall x s.
         f (cfun_sum s g) = cfun_sum s (f o g) /\ ~(x IN s) /\ FINITE s
         ==> f (cfun_sum (x INSERT s) g) = cfun_sum (x INSERT s) (f o g)) [sufficient2] by (SIMP_TAC [CFUN_SUM_CLAUSES] THEN FIRST_ASSUM
      (fun th ->
         SIMP_TAC [MATCH_MP LINCOP_CFUN_ZERO th; MATCH_MP LINCOP_ADD th; o_THM])), hyp;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by SIMP_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let CFUN_SUM_ADD = Miz3_inline.prove
 (`!f g s. FINITE s ==>
        (cfun_sum s (\x. f(x) + g(x)) = cfun_sum s f + cfun_sum s g)`,
  ("@binding:Functionspaces/cfunspace.ml:2343:4:CFUN_SUM_ADD:0", {miz|!(f:?1844408->?1844425->real^2) g s. (FINITE s ==> cfun_sum s (\x. f x + g x) = cfun_sum s f + cfun_sum s g) by SIMP_TAC [cfun_sum; ITERATE_OP; MONOIDAL_CFUN_ADD];
|miz}));;

let CFUN_SUM_SMUL = Miz3_inline.prove
 (`!f a s. FINITE s ==> (cfun_sum s (\x. a % f(x) ) = a % cfun_sum s f)`,
   ("@binding:Functionspaces/cfunspace.ml:2348:4:CFUN_SUM_SMUL:0", {miz|!(f:?1844487->?1844501->real^2) (a:real^2) (s:?1844487->bool).
    (FINITE:(?1844487->bool)->bool) (s:?1844487->bool)
    ==> (cfun_sum:(?1844487->bool)->(?1844487->?1844501->real^2)->?1844501->real^2)
        (s:?1844487->bool)
        (\(x:?1844487).
             (cfun_smul:real^2->(?1844501->real^2)->?1844501->real^2)
             (a:real^2)
             ((f:?1844487->?1844501->real^2) (x:?1844487))) =
        (cfun_smul:real^2->(?1844501->real^2)->?1844501->real^2)
        (a:real^2)
        ((cfun_sum:(?1844487->bool)->(?1844487->?1844501->real^2)->?1844501->real^2)
         (s:?1844487->bool)
        (f:?1844487->?1844501->real^2)) [1]
proof
  !(f:?1844487->?1844501->real^2) (a:real^2) (s:?1844487->bool).
      (FINITE:(?1844487->bool)->bool) (s:?1844487->bool)
      ==> (cfun_sum:(?1844487->bool)->(?1844487->?1844501->real^2)->?1844501->real^2)
          (s:?1844487->bool)
          (\(x:?1844487).
               (\(x:?1844501->real^2).
                    (cfun_smul:real^2->(?1844501->real^2)->?1844501->real^2)
                    (a:real^2)
                    (x:?1844501->real^2))
               ((f:?1844487->?1844501->real^2) (x:?1844487))) =
          (\(x:?1844501->real^2).
               (cfun_smul:real^2->(?1844501->real^2)->?1844501->real^2)
               (a:real^2)
               (x:?1844501->real^2))
          ((cfun_sum:(?1844487->bool)->(?1844487->?1844501->real^2)->?1844501->real^2)
           (s:?1844487->bool)
          (f:?1844487->?1844501->real^2)) [2]
    by MIZ3_HOL_RAW (fun () -> (fun _ -> (SIMP_TAC [REWRITE_RULE [o_DEF] (GSYM LINEAR_CFUN_SUM); SCALAR_LINCOP])));
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MESON [] (parse_term "a % (y:cfun) = (\\x. a%x) y")]),2;
|miz}));;

let CFUN_SUM_SUB = Miz3_inline.prove
 (`!f g s. FINITE s ==>
        (cfun_sum s (\x. f(x) - g(x)) = cfun_sum s f - cfun_sum s g)`,
  ("@binding:Functionspaces/cfunspace.ml:2353:4:CFUN_SUM_SUB:0", {miz|!(f:?1844538->?1844555->real^2) g s. (FINITE s ==> cfun_sum s (\x. f x - g x) = cfun_sum s f - cfun_sum s g)
proof
  forall (f :?1844538->?1844555->real^2) g s.
      FINITE s
      ==> cfun_sum s (\x. (f :?1844538->?1844555->real^2) x + --g x) =
          cfun_sum s (f :?1844538->?1844555->real^2) + --cfun_sum s g [sufficient] by (ONCE_REWRITE_TAC [GSYM CFUN_SMUL_LID_NEG] THEN SIMP_TAC [CFUN_SUM_SMUL; CFUN_SUM_ADD]);
qed by ONCE_REWRITE_TAC [CFUN_SUB_NEG], sufficient;
|miz}));;

let CUN_SUM_ADD_NUMSEG = Miz3_inline.prove
 (`!f g m n. cfun_sum(m..n) (\i. f(i) + g(i)) =
        cfun_sum(m..n) f + cfun_sum(m..n) g`,
  ("@binding:Functionspaces/cfunspace.ml:2360:4:CUN_SUM_ADD_NUMSEG:0", {miz|!(f:num->?1844615->real^2) g m n. (cfun_sum (m..n) (\i. f i + g i) = cfun_sum (m..n) f + cfun_sum (m..n) g) by SIMP_TAC [CFUN_SUM_ADD; FINITE_NUMSEG];
|miz}));;

let cfun_lim = new_definition
  `cfun_lim1 (s,inprod) f l net <=>
   is_inner_space (s,inprod) /\ l IN s /\ (!x. (f x) IN s) /\
   (!e. &0 < e ==> eventually (\x. cfun_dist inprod (f x) l < e) net)`;;

let CFUN_LIM_INNER_SPACE = Miz3_inline.prove
 (`!innerspc f l net. cfun_lim1 innerspc f l net ==> is_inner_space innerspc`,
  ("@binding:Functionspaces/cfunspace.ml:2370:4:CFUN_LIM_INNER_SPACE:0", {miz|!innerspc (f:?1844704->?1844703->real^2) l net. (cfun_lim1 innerspc f l net ==> is_inner_space innerspc) by SIMP_TAC [FORALL_INNER_SPACE_THM; cfun_lim];
|miz}));;

let is_bounded = new_definition
 `is_bounded1  (s,inprod)  h <=> is_inner_space (s,inprod)
     ==>   ?B. &0 < B /\
         (!x.  x IN s /\ h x IN s ==> sqrt(real_of_complex(inprod (h x) (h x))) <=
           B * sqrt(real_of_complex(inprod x x)))`;;

let is_bounded_linear = new_definition
  `is_bounded_linear1 (s,inprod) h <=> is_inner_space (s,inprod)
     ==> is_linear_cop h /\ is_closed_by s h /\ ?B. &0 < B /\
         (!x. x IN s ==> sqrt(real_of_complex(inprod (h x) (h x))) <=
           B * sqrt(real_of_complex(inprod x x)))`;;

let SCALAR_BOUNDED = Miz3_inline.prove
 (`!a is. is_bounded1 is (\x:cfun. a % x)`,
        ("@binding:Functionspaces/cfunspace.ml:2386:4:SCALAR_BOUNDED:0", {miz|!a (is:((A->real^2)->bool)#((A->real^2)->(A->real^2)->real^2)). (is_bounded1 is (\x. a % x))
proof
  forall a (s :(A->real^2)->bool) inprod.
      is_inner_space ((s :(A->real^2)->bool),inprod)
      ==> (exists B.
               &0 < B /\
               (forall x.
                    x IN (s :(A->real^2)->bool) /\
                    a % x IN (s :(A->real^2)->bool)
                    ==> sqrt (real_of_complex (inprod (a % x) (a % x))) <=
                        B * sqrt (real_of_complex (inprod x x)))) [sufficient]
  proof
    let a be real^2;
    let s be (A->real^2)->bool;
    let inprod be (A->real^2)->(A->real^2)->real^2;
    assume is_inner_space (s,inprod) [hyp];
    cases;
    suppose a = Cx (&0) [case_hyp];
      take &1;
      forall x.
          x IN s /\ cfun_zero IN s
          ==> sqrt (real_of_complex (inprod cfun_zero cfun_zero)) <=
              sqrt (real_of_complex (inprod x x)) [sufficient2] by ASM_MESON_TAC
        [SQRT_POS_LE; REAL_OF_COMPLEX_CX; SQRT_0; INPROD_ZERO; INPROD_SELF_POS], hyp, case_hyp;
    qed by ASM_REWRITE_TAC [REAL_LT_01; CFUN_SMUL_LZERO; REAL_MUL_LID], hyp, case_hyp, sufficient2;
    suppose ~(a = Cx (&0)) [case_hyp2];
      take norm a;
    qed by IMP_REWRITE_TAC
      [COMPLEX_NORM_NZ; REAL_LE_REFL; GSYM cfun_norm; CFUN_NORM_SMUL], hyp, case_hyp2;
  end;
qed by SIMP_TAC [FORALL_INNER_SPACE_THM; is_bounded], sufficient;
|miz}));;

let CFUN_LIM_ULINEAR = Miz3_inline.prove
 (`!net:(A)net h s1 f l s inprod.
        cfun_lim1 (s,inprod) f l net /\ is_unbounded_linear_cop s1 h
                /\ (!x. x IN s1 ==> x IN s /\ h x IN s)
                /\ (!x. f x IN s1) /\ l IN s1 /\
                  is_bounded1 (s,inprod) h
                ==> cfun_lim1 (s,inprod) (\x.h (f x)) (h l) net`,
  ("@binding:Functionspaces/cfunspace.ml:2398:4:CFUN_LIM_ULINEAR:0", {miz|!(net:(A)net) (h:(?1844908->real^2)->?1844908->real^2) s1 f l s inprod. (cfun_lim1 (s,inprod) f l net /\
is_unbounded_linear_cop s1 h /\
(forall x. x IN s1 ==> x IN s /\ h x IN s) /\
(forall x. f x IN s1) /\
l IN s1 /\
is_bounded1 (s,inprod) h
==> cfun_lim1 (s,inprod) (\x. h (f x)) (h l) net)
proof
  let net be (A)net;
  let h be (?1844908->real^2)->?1844908->real^2;
  let s1 be (?1844908->real^2)->bool;
  let f be A->?1844908->real^2;
  let l be ?1844908->real^2;
  let s be (?1844908->real^2)->bool;
  let inprod be (?1844908->real^2)->(?1844908->real^2)->real^2;
  (is_inner_space (s,inprod) /\
   l IN s /\
   (forall x. f x IN s) /\
   (forall e.
        &0 < e ==> eventually (\x. cfun_dist inprod (f x) l < e) net)) /\
  is_unbounded_linear_cop s1 h /\
  (forall x. x IN s1 ==> x IN s /\ h x IN s) /\
  (forall x. f x IN s1) /\
  l IN s1 /\
  is_bounded1 (s,inprod) h
  ==> (forall e.
           &0 < e
           ==> eventually (\x. cfun_dist inprod (h (f x)) (h l) < e) net) [sufficient]
  proof
    assume (is_inner_space (s,inprod) /\
     l IN s /\
     (forall x. f x IN s) /\
     (forall e.
          &0 < e ==> eventually (\x. cfun_dist inprod (f x) l < e) net)) /\
    is_unbounded_linear_cop s1 h /\
    (forall x. x IN s1 ==> x IN s /\ h x IN s) /\
    (forall x. f x IN s1) /\
    l IN s1 /\
    is_bounded1 (s,inprod) h [hyp];
    is_inner_space (s,inprod) [part] by MESON_TAC, hyp;
    l IN s [part2] by MESON_TAC, hyp;
    forall x. f x IN s [part3] by MESON_TAC, hyp;
    forall e. &0 < e ==> eventually (\x. cfun_dist inprod (f x) l < e) net [part4] by MESON_TAC, hyp;
    is_unbounded_linear_cop s1 h [part5] by MESON_TAC, hyp;
    forall x. x IN s1 ==> x IN s /\ h x IN s [part6] by MESON_TAC, hyp;
    forall x. f x IN s1 [part7] by MESON_TAC, hyp;
    l IN s1 [part8] by MESON_TAC, hyp;
    is_bounded1 (s,inprod) h [part9] by MESON_TAC, hyp;
    let e be real;
    assume &0 < e [hyp2];
    forall B.
        &0 < B /\
        (forall x.
             x IN s /\ h x IN s
             ==> sqrt (real_of_complex (inprod (h x) (h x))) <=
                 B * sqrt (real_of_complex (inprod x x)))
        ==> eventually (\x. cfun_dist inprod (h (f x)) (h l) < e) net [sufficient3]
    proof
      let B be real;
      assume &0 < B /\
      (forall x.
           x IN s /\ h x IN s
           ==> sqrt (real_of_complex (inprod (h x) (h x))) <=
               B * sqrt (real_of_complex (inprod x x))) [hyp3];
      &0 < B [part10] by MESON_TAC, hyp3;
      forall x.
          x IN s /\ h x IN s
          ==> sqrt (real_of_complex (inprod (h x) (h x))) <=
              B * sqrt (real_of_complex (inprod x x)) [part11] by MESON_TAC, hyp3;
      forall x.
          sqrt (real_of_complex (inprod (f x - l) (f x - l))) * B < e
          ==> sqrt (real_of_complex (inprod (h (f x) - h l) (h (f x) - h l))) <
              e [sufficient7]
      proof
        let x be A;
        sqrt (real_of_complex (inprod (h (f x - l)) (h (f x - l)))) <=
        B * sqrt (real_of_complex (inprod (f x - l) (f x - l))) [sufficient10] by (IMP_REWRITE_TAC [INNER_SPACE_SUB] THEN ASM_MESON_TAC [ULINCOP_SUB; INNER_SPACE_SUB]), part, part2, part3, part5, part6, part7, part8, hyp2, part10, part11;
        sqrt (real_of_complex (inprod (h (f x - l)) (h (f x - l)))) <=
        sqrt (real_of_complex (inprod (f x - l) (f x - l))) * B [sufficient9] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient10;
        sqrt (real_of_complex (inprod (f x - l) (f x - l))) * B < e
        ==> sqrt (real_of_complex (inprod (h (f x - l)) (h (f x - l)))) < e [sufficient8] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] REAL_LET_TRANS), sufficient9;
      qed by IMP_REWRITE_TAC [GSYM (Pa.SPEC "s1" ULINCOP_SUB); ULINCOP_SUBSPACE], part, part2, part3, part5, part6, part7, part8, hyp2, part10, part11, sufficient8;
      forall x.
          (\x. sqrt (real_of_complex (inprod (f x - l) (f x - l))) * B < e) x
          ==> (\x.
                   sqrt
                   (real_of_complex (inprod (h (f x) - h l) (h (f x) - h l))) <
                   e)
              x [sufficient6] by REWRITE_TAC [], sufficient7;
      eventually
      (\x. sqrt (real_of_complex (inprod (f x - l) (f x - l))) * B < e)
      net
      ==> eventually
          (\x.
               sqrt
               (real_of_complex (inprod (h (f x) - h l) (h (f x) - h l))) <
               e)
          net [sufficient5] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO), sufficient6;
      (&0 < e / B ==> eventually (\x. cfun_dist inprod (f x) l < e / B) net)
      ==> eventually (\x. cfun_dist inprod (h (f x)) (h l) < e) net [sufficient4] by ASM_SIMP_TAC [REAL_LT_DIV; cfun_dist; REAL_LT_RDIV_EQ], part, part2, part3, part5, part6, part7, part8, hyp2, part10, part11, sufficient5;
    qed by FIRST_X_ASSUM ((o) MP_TAC (Pa.SPEC "e / B")), part, part2, part3, part4, part5, part6, part7, part8, hyp2, part10, part11, sufficient4;
    (is_inner_space (s,inprod)
     ==> (exists B.
              &0 < B /\
              (forall x.
                   x IN s /\ h x IN s
                   ==> sqrt (real_of_complex (inprod (h x) (h x))) <=
                       B * sqrt (real_of_complex (inprod x x)))))
    ==> eventually (\x. cfun_dist inprod (h (f x)) (h l) < e) net [sufficient2] by ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM], part, part2, part3, part4, part5, part6, part7, part8, hyp2, sufficient3;
  qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [is_bounded])), part, part2, part3, part4, part5, part6, part7, part8, part9, hyp2, sufficient2;
qed by SIMP_TAC [cfun_lim], sufficient;
|miz}));;

let cfun_sums = new_definition
 `cfun_sums innerspc f l s <=>
    cfun_lim1 innerspc (\n. cfun_sum (s INTER (0..n)) f) l sequentially`;;

let cfun_infsum = new_definition
 `cfun_infsum innerspc s f = @l.  cfun_sums innerspc f l s`;;

let cfun_summable = new_definition
 `cfun_summable innerspc s f = ?l. cfun_sums innerspc f l s`;;



let CFUN_SUMS_INNER_SPACE = Miz3_inline.prove
 (`!innerspc f l s. cfun_sums innerspc f l s ==> is_inner_space innerspc`,
  ("@binding:Functionspaces/cfunspace.ml:2431:4:CFUN_SUMS_INNER_SPACE:0", {miz|!(innerspc:((?1845073->real^2)->bool)#((?1845073->real^2)->(?1845073->real^2)->real^2)) f l s. (cfun_sums innerspc f l s ==> is_inner_space innerspc) by SIMP_TAC [FORALL_INNER_SPACE_THM; cfun_sums; cfun_lim];
|miz}));;



let CFUN_SUMS_SUMMABLE = Miz3_inline.prove
 (`!f l s innerspc. cfun_sums innerspc f l s
     ==> cfun_summable innerspc s f`,
  ("@binding:Functionspaces/cfunspace.ml:2437:4:CFUN_SUMS_SUMMABLE:0", {miz|!(f:num->?1845099->real^2) l s innerspc. (cfun_sums innerspc f l s ==> cfun_summable innerspc s f) by (REWRITE_TAC [cfun_summable] THEN MESON_TAC []);
|miz}));;


let CFUN_SUMS_INFSUM = Miz3_inline.prove
 (`!f s innerspc. cfun_sums innerspc f (cfun_infsum innerspc s f) s <=>
     cfun_summable innerspc s f`,
  ("@binding:Functionspaces/cfunspace.ml:2443:4:CFUN_SUMS_INFSUM:0", {miz|!(f:num->?1845127->real^2) s innerspc. (cfun_sums innerspc f (cfun_infsum innerspc s f) s <=>
cfun_summable innerspc s f) by (REWRITE_TAC [cfun_infsum; cfun_summable] THEN MESON_TAC []);
|miz}));;




 let CFUN_SUM_RESTRICT = Miz3_inline.prove
 (`!f s. FINITE s
         ==> (cfun_sum s (\x. if x IN s then f(x) else cfun_zero) =
                                        cfun_sum s f)`,
  ("@binding:Functionspaces/cfunspace.ml:2451:5:CFUN_SUM_RESTRICT:0", {miz|!(f:?1845161->?1845166->real^2) s. (FINITE s
==> cfun_sum s (\x. if x IN s then f x else cfun_zero) = cfun_sum s f)
proof
  let f be ?1845161->?1845166->real^2;
  let s be ?1845161->bool;
  assume FINITE s [hyp];
  forall x. x IN s ==> (\x. if x IN s then f x else cfun_zero) x = f x [sufficient] by ASM_SIMP_TAC [];
qed by MATCH_MP_TAC CFUN_SUM_EQ, sufficient;
|miz}));;

let CFUN_SUM_SUPERSET = Miz3_inline.prove
 (`!f u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> (f(x) = cfun_zero))
        ==> (cfun_sum v f = cfun_sum u f)`,
  ("@binding:Functionspaces/cfunspace.ml:2457:4:CFUN_SUM_SUPERSET:0", {miz|!(f:?1845205->?1845217->real^2) u v. (u SUBSET v /\ (forall x. x IN v /\ ~(x IN u) ==> f x = cfun_zero)
==> cfun_sum v f = cfun_sum u f) by SIMP_TAC
  [cfun_sum; GSYM NEUTRAL_CFUN_ADD; ITERATE_SUPERSET; MONOIDAL_CFUN_ADD];
|miz}));;

let CFUN_LIM_SEQUENTIALLY = Miz3_inline.prove
 (`!f l s inprod. cfun_lim1 (s,inprod) f l sequentially <=>
       is_inner_space (s,inprod) /\  l IN s /\
          (!x. f x IN s)
          /\ (!e. &0 < e ==> ?N. !n. N <= n ==> cfun_dist inprod (f n) l < e)`,
  ("@binding:Functionspaces/cfunspace.ml:2463:4:CFUN_LIM_SEQUENTIALLY:0", {miz|!(f:num->?1845241->real^2) l s inprod. (cfun_lim1 (s,inprod) f l sequentially <=>
is_inner_space (s,inprod) /\
l IN s /\
(forall x. f x IN s) /\
(forall e.
     &0 < e
     ==> (exists N. forall n. N <= n ==> cfun_dist inprod (f n) l < e))) by REWRITE_TAC [cfun_lim; EVENTUALLY_SEQUENTIALLY];
|miz}));;

let CFUN_LIM_NEG = Miz3_inline.prove
 (`!net f l innerspc.  cfun_lim1 innerspc f l net
     ==> cfun_lim1 innerspc (\x. --(f x)) (--l) net`,
  ("@binding:Functionspaces/cfunspace.ml:2470:4:CFUN_LIM_NEG:0", {miz|!(net:(?1845430)net) (f:?1845430->?1845438->real^2) (l:?1845438->real^2) 
    (innerspc:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)).
    (cfun_lim1:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)->(?1845430->?1845438->real^2)->(?1845438->real^2)->(?1845430)net->bool)
    (innerspc:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2))
    (f:?1845430->?1845438->real^2)
    (l:?1845438->real^2)
    (net:(?1845430)net)
    ==> (cfun_lim1:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)->(?1845430->?1845438->real^2)->(?1845438->real^2)->(?1845430)net->bool)
        (innerspc:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2))
        (\(x:?1845430).
             (cfun_neg:(?1845438->real^2)->?1845438->real^2)
             ((f:?1845430->?1845438->real^2) (x:?1845430)))
        ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
        (l:?1845438->real^2))
        (net:(?1845430)net) [1]
proof
  !(s:(?1845438->real^2)->bool) (inprod:(?1845438->real^2)->(?1845438->real^2)->real^2) 
      (f:?1845430->?1845438->real^2) (l:?1845438->real^2) (net:(?1845430)net).
      (cfun_lim1:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)->(?1845430->?1845438->real^2)->(?1845438->real^2)->(?1845430)net->bool)
      ((s:(?1845438->real^2)->bool),
       (inprod:(?1845438->real^2)->(?1845438->real^2)->real^2))
      (f:?1845430->?1845438->real^2)
      (l:?1845438->real^2)
      (net:(?1845430)net)
      ==> (cfun_lim1:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)->(?1845430->?1845438->real^2)->(?1845438->real^2)->(?1845430)net->bool)
          ((s:(?1845438->real^2)->bool),
           (inprod:(?1845438->real^2)->(?1845438->real^2)->real^2))
          (\(x:?1845430).
               (cfun_neg:(?1845438->real^2)->?1845438->real^2)
               ((f:?1845430->?1845438->real^2) (x:?1845430)))
          ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
          (l:?1845438->real^2))
          (net:(?1845430)net) [2]
  proof
    let s be (?1845438->real^2)->bool;
    let inprod be (?1845438->real^2)->(?1845438->real^2)->real^2;
    let f be ?1845430->?1845438->real^2;
    let l be ?1845438->real^2;
    let net be (?1845430)net;
    (!(x:?1845430).
    (f:?1845430->?1845438->real^2) (x:?1845430) IN
    (s:(?1845438->real^2)->bool))
    ==> (l:?1845438->real^2) IN (s:(?1845438->real^2)->bool)
    ==> (is_inner_space:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)->bool)
    ((s:(?1845438->real^2)->bool),
    (inprod:(?1845438->real^2)->(?1845438->real^2)->real^2))
    ==> (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845430->bool)->(?1845430)net->bool)
       (\(x:?1845430).
            (real_lt:real->real->bool)
            ((sqrt:real->real)
            ((real_of_complex:real^2->real)
            ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
             ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
              ((f:?1845430->?1845438->real^2) (x:?1845430))
             (l:?1845438->real^2))
            ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
             ((f:?1845430->?1845438->real^2) (x:?1845430))
            (l:?1845438->real^2)))))
            (e:real))
       (net:(?1845430)net))
    ==> (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845430->bool)->(?1845430)net->bool)
       (\(x:?1845430).
            (real_lt:real->real->bool)
            ((sqrt:real->real)
            ((real_of_complex:real^2->real)
            ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
             ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
              ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
              ((f:?1845430->?1845438->real^2) (x:?1845430)))
             ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
             (l:?1845438->real^2)))
            ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
             ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
             ((f:?1845430->?1845438->real^2) (x:?1845430)))
            ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
            (l:?1845438->real^2))))))
            (e:real))
       (net:(?1845430)net)) [3]
    proof
      assume !(x:?1845430).
                 (f:?1845430->?1845438->real^2) (x:?1845430) IN
                 (s:(?1845438->real^2)->bool) [4];
      assume (l:?1845438->real^2) IN (s:(?1845438->real^2)->bool) [5];
      assume (is_inner_space:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)->bool)
             ((s:(?1845438->real^2)->bool),
              (inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)) [6];
      !(e:real).
          ((real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real)
           ==> (eventually:(?1845430->bool)->(?1845430)net->bool)
               (\(x:?1845430).
                    (real_lt:real->real->bool)
                    ((sqrt:real->real)
                    ((real_of_complex:real^2->real)
                    ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
                     ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                      ((f:?1845430->?1845438->real^2) (x:?1845430))
                     (l:?1845438->real^2))
                    ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                     ((f:?1845430->?1845438->real^2) (x:?1845430))
                    (l:?1845438->real^2)))))
                    (e:real))
               (net:(?1845430)net))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (e:real)
          ==> (eventually:(?1845430->bool)->(?1845430)net->bool)
              (\(x:?1845430).
                   (real_lt:real->real->bool)
                   ((sqrt:real->real)
                   ((real_of_complex:real^2->real)
                   ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
                    ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                     ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                     ((f:?1845430->?1845438->real^2) (x:?1845430)))
                    ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                    (l:?1845438->real^2)))
                   ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                    ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                    ((f:?1845430->?1845438->real^2) (x:?1845430)))
                   ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                   (l:?1845438->real^2))))))
                   (e:real))
              (net:(?1845430)net) [7]
      proof
        let e be real;
        (is_inner_space:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)->bool)
        ((s:(?1845438->real^2)->bool),
         (inprod:(?1845438->real^2)->(?1845438->real^2)->real^2))
        ==> (l:?1845438->real^2) IN (s:(?1845438->real^2)->bool)
        ==> (!(x:?1845430).
                 (f:?1845430->?1845438->real^2) (x:?1845430) IN
                 (s:(?1845438->real^2)->bool))
        ==> (!(x:?1845430).
                 (real_lt:real->real->bool)
                 ((sqrt:real->real)
                 ((real_of_complex:real^2->real)
                 ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
                  ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                   ((f:?1845430->?1845438->real^2) (x:?1845430))
                  (l:?1845438->real^2))
                 ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                  ((f:?1845430->?1845438->real^2) (x:?1845430))
                 (l:?1845438->real^2)))))
                 (e:real)
                 ==> (real_lt:real->real->bool)
                     ((sqrt:real->real)
                     ((real_of_complex:real^2->real)
                     ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
                      ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                       ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                       ((f:?1845430->?1845438->real^2) (x:?1845430)))
                      ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                      (l:?1845438->real^2)))
                     ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                      ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                      ((f:?1845430->?1845438->real^2) (x:?1845430)))
                     ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                     (l:?1845438->real^2))))))
                     (e:real)) [8] from IMP_REWRITE_TAC
  [CFUN_ARITH (parse_term "--(x:cfun) - --y = --(x - y)");
  INPROD_NEG;
  CFUN_SUBSPACE_SUB;
  CFUN_SUBSPACE_NEG;
  INNER_SPACE_IS_SUBSPACE];
        (is_inner_space:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)->bool)
        ((s:(?1845438->real^2)->bool),
         (inprod:(?1845438->real^2)->(?1845438->real^2)->real^2))
        ==> (l:?1845438->real^2) IN (s:(?1845438->real^2)->bool)
        ==> (!(x:?1845430).
                 (f:?1845430->?1845438->real^2) (x:?1845430) IN
                 (s:(?1845438->real^2)->bool))
        ==> (!(x:?1845430).
                 (\(x:?1845430).
                      (real_lt:real->real->bool)
                      ((sqrt:real->real)
                      ((real_of_complex:real^2->real)
                      ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
                       ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                        ((f:?1845430->?1845438->real^2) (x:?1845430))
                       (l:?1845438->real^2))
                      ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                       ((f:?1845430->?1845438->real^2) (x:?1845430))
                      (l:?1845438->real^2)))))
                      (e:real))
                 (x:?1845430)
                 ==> (\(x:?1845430).
                          (real_lt:real->real->bool)
                          ((sqrt:real->real)
                          ((real_of_complex:real^2->real)
                          ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
                           ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                            ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                            ((f:?1845430->?1845438->real^2)
                            (x:?1845430)))
                           ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                           (l:?1845438->real^2)))
                          ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                           ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                           ((f:?1845430->?1845438->real^2)
                           (x:?1845430)))
                          ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                          (l:?1845438->real^2))))))
                          (e:real))
                     (x:?1845430)) [9]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),8;
        !(x:?1845430).
            (\(x:?1845430).
                 (real_lt:real->real->bool)
                 ((sqrt:real->real)
                 ((real_of_complex:real^2->real)
                 ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
                  ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                   ((f:?1845430->?1845438->real^2) (x:?1845430))
                  (l:?1845438->real^2))
                 ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                  ((f:?1845430->?1845438->real^2) (x:?1845430))
                 (l:?1845438->real^2)))))
                 (e:real))
            (x:?1845430)
            ==> (\(x:?1845430).
                     (real_lt:real->real->bool)
                     ((sqrt:real->real)
                     ((real_of_complex:real^2->real)
                     ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
                      ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                       ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                       ((f:?1845430->?1845438->real^2) (x:?1845430)))
                      ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                      (l:?1845438->real^2)))
                     ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                      ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                      ((f:?1845430->?1845438->real^2) (x:?1845430)))
                     ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                     (l:?1845438->real^2))))))
                     (e:real))
                (x:?1845430) [10]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC))),6,5,4,9;
        (eventually:(?1845430->bool)->(?1845430)net->bool)
        (\(x:?1845430).
             (real_lt:real->real->bool)
             ((sqrt:real->real)
             ((real_of_complex:real^2->real)
             ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
              ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
               ((f:?1845430->?1845438->real^2) (x:?1845430))
              (l:?1845438->real^2))
             ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
              ((f:?1845430->?1845438->real^2) (x:?1845430))
             (l:?1845438->real^2)))))
             (e:real))
        (net:(?1845430)net)
        ==> (eventually:(?1845430->bool)->(?1845430)net->bool)
            (\(x:?1845430).
                 (real_lt:real->real->bool)
                 ((sqrt:real->real)
                 ((real_of_complex:real^2->real)
                 ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
                  ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                   ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                   ((f:?1845430->?1845438->real^2) (x:?1845430)))
                  ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                  (l:?1845438->real^2)))
                 ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                  ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                  ((f:?1845430->?1845438->real^2) (x:?1845430)))
                 ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                 (l:?1845438->real^2))))))
                 (e:real))
            (net:(?1845430)net) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO)),6,5,4,10;
        ((real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
         ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)) /\
        ((eventually:(?1845430->bool)->(?1845430)net->bool)
         (\(x:?1845430).
              (real_lt:real->real->bool)
              ((sqrt:real->real)
              ((real_of_complex:real^2->real)
              ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
               ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                ((f:?1845430->?1845438->real^2) (x:?1845430))
               (l:?1845438->real^2))
              ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
               ((f:?1845430->?1845438->real^2) (x:?1845430))
              (l:?1845438->real^2)))))
              (e:real))
         (net:(?1845430)net)
         ==> (eventually:(?1845430->bool)->(?1845430)net->bool)
             (\(x:?1845430).
                  (real_lt:real->real->bool)
                  ((sqrt:real->real)
                  ((real_of_complex:real^2->real)
                  ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
                   ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                    ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                    ((f:?1845430->?1845438->real^2) (x:?1845430)))
                   ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                   (l:?1845438->real^2)))
                  ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
                   ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                   ((f:?1845430->?1845438->real^2) (x:?1845430)))
                  ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
                  (l:?1845438->real^2))))))
                  (e:real))
             (net:(?1845430)net)) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC []),6,5,4,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_IMP),6,5,4,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),6,5,4,7;
    (is_inner_space:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)->bool)
    ((s:(?1845438->real^2)->bool),
    (inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)) /\
    (l:?1845438->real^2) IN (s:(?1845438->real^2)->bool) /\
    (!(x:?1845430).
    (f:?1845430->?1845438->real^2) (x:?1845430) IN
    (s:(?1845438->real^2)->bool)) /\
    (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845430->bool)->(?1845430)net->bool)
    (\(x:?1845430).
        (real_lt:real->real->bool)
        ((sqrt:real->real)
        ((real_of_complex:real^2->real)
        ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
         ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
          ((f:?1845430->?1845438->real^2) (x:?1845430))
         (l:?1845438->real^2))
        ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
         ((f:?1845430->?1845438->real^2) (x:?1845430))
        (l:?1845438->real^2)))))
        (e:real))
    (net:(?1845430)net))
    ==> (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845430->bool)->(?1845430)net->bool)
       (\(x:?1845430).
            (real_lt:real->real->bool)
            ((sqrt:real->real)
            ((real_of_complex:real^2->real)
            ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
             ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
              ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
              ((f:?1845430->?1845438->real^2) (x:?1845430)))
             ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
             (l:?1845438->real^2)))
            ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
             ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
             ((f:?1845430->?1845438->real^2) (x:?1845430)))
            ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
            (l:?1845438->real^2))))))
            (e:real))
       (net:(?1845430)net)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),3;
    (is_inner_space:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)->bool)
    ((s:(?1845438->real^2)->bool),
    (inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)) /\
    (l:?1845438->real^2) IN (s:(?1845438->real^2)->bool) /\
    (!(x:?1845430).
    (f:?1845430->?1845438->real^2) (x:?1845430) IN
    (s:(?1845438->real^2)->bool)) /\
    (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845430->bool)->(?1845430)net->bool)
    (\(x:?1845430).
        (real_lt:real->real->bool)
        ((sqrt:real->real)
        ((real_of_complex:real^2->real)
        ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
         ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
          ((f:?1845430->?1845438->real^2) (x:?1845430))
         (l:?1845438->real^2))
        ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
         ((f:?1845430->?1845438->real^2) (x:?1845430))
        (l:?1845438->real^2)))))
        (e:real))
    (net:(?1845430)net))
    ==> (is_inner_space:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)->bool)
    ((s:(?1845438->real^2)->bool),
    (inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)) /\
    (cfun_neg:(?1845438->real^2)->?1845438->real^2) (l:?1845438->real^2) IN
    (s:(?1845438->real^2)->bool) /\
    (!(x:?1845430).
    (cfun_neg:(?1845438->real^2)->?1845438->real^2)
    ((f:?1845430->?1845438->real^2) (x:?1845430)) IN
    (s:(?1845438->real^2)->bool)) /\
    (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845430->bool)->(?1845430)net->bool)
       (\(x:?1845430).
            (real_lt:real->real->bool)
            ((sqrt:real->real)
            ((real_of_complex:real^2->real)
            ((inprod:(?1845438->real^2)->(?1845438->real^2)->real^2)
             ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
              ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
              ((f:?1845430->?1845438->real^2) (x:?1845430)))
             ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
             (l:?1845438->real^2)))
            ((cfun_sub:(?1845438->real^2)->(?1845438->real^2)->?1845438->real^2)
             ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
             ((f:?1845430->?1845438->real^2) (x:?1845430)))
            ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
            (l:?1845438->real^2))))))
            (e:real))
       (net:(?1845430)net)) [14] by MIZ3_HOL_BRANCHES [] 1 (IMP_REWRITE_TAC
  [CFUN_ARITH (parse_term "--(x:cfun) - --y = --(x - y)");
  INPROD_NEG;
  CFUN_SUBSPACE_SUB;
  CFUN_SUBSPACE_NEG;
  INNER_SPACE_IS_SUBSPACE]),13;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cfun_lim; cfun_dist]),14;
  !(net:(?1845430)net) (f:?1845430->?1845438->real^2) (l:?1845438->real^2) 
      (s:(?1845438->real^2)->bool) (inprod:(?1845438->real^2)->(?1845438->real^2)->real^2).
      (cfun_lim1:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)->(?1845430->?1845438->real^2)->(?1845438->real^2)->(?1845430)net->bool)
      ((s:(?1845438->real^2)->bool),
       (inprod:(?1845438->real^2)->(?1845438->real^2)->real^2))
      (f:?1845430->?1845438->real^2)
      (l:?1845438->real^2)
      (net:(?1845430)net)
      ==> (cfun_lim1:((?1845438->real^2)->bool)#((?1845438->real^2)->(?1845438->real^2)->real^2)->(?1845430->?1845438->real^2)->(?1845438->real^2)->(?1845430)net->bool)
          ((s:(?1845438->real^2)->bool),
           (inprod:(?1845438->real^2)->(?1845438->real^2)->real^2))
          (\(x:?1845430).
               (cfun_neg:(?1845438->real^2)->?1845438->real^2)
               ((f:?1845430->?1845438->real^2) (x:?1845430)))
          ((cfun_neg:(?1845438->real^2)->?1845438->real^2)
          (l:?1845438->real^2))
          (net:(?1845430)net) [15]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INNER_SPACE_THM]),15;
|miz}));;

let CFUN_LIM_ADD = Miz3_inline.prove
 (`!net f g l m innerspc.
    cfun_lim1 innerspc f l net /\ cfun_lim1 innerspc g m net
        ==> cfun_lim1 innerspc (\x. f(x) + g(x)) (l+m) net`,
  ("@binding:Functionspaces/cfunspace.ml:2487:4:CFUN_LIM_ADD:0", {miz|!(net:(?1845543)net) (f:?1845543->?1845552->real^2) (g:?1845543->?1845552->real^2) 
    (l:?1845552->real^2) (m:?1845552->real^2) (innerspc:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)).
    (cfun_lim1:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845543->?1845552->real^2)->(?1845552->real^2)->(?1845543)net->bool)
    (innerspc:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2))
    (f:?1845543->?1845552->real^2)
    (l:?1845552->real^2)
    (net:(?1845543)net) /\
    (cfun_lim1:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845543->?1845552->real^2)->(?1845552->real^2)->(?1845543)net->bool)
    (innerspc:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2))
    (g:?1845543->?1845552->real^2)
    (m:?1845552->real^2)
    (net:(?1845543)net)
    ==> (cfun_lim1:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845543->?1845552->real^2)->(?1845552->real^2)->(?1845543)net->bool)
        (innerspc:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2))
        (\(x:?1845543).
             (cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
             ((f:?1845543->?1845552->real^2) (x:?1845543))
             ((g:?1845543->?1845552->real^2) (x:?1845543)))
        ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
         (l:?1845552->real^2)
        (m:?1845552->real^2))
        (net:(?1845543)net) [1]
proof
  !(s:(?1845552->real^2)->bool) (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2) 
      (f:?1845543->?1845552->real^2) (g:?1845543->?1845552->real^2) (l:?1845552->real^2) 
      (m:?1845552->real^2) (net:(?1845543)net).
      (cfun_lim1:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845543->?1845552->real^2)->(?1845552->real^2)->(?1845543)net->bool)
      ((s:(?1845552->real^2)->bool),
       (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2))
      (f:?1845543->?1845552->real^2)
      (l:?1845552->real^2)
      (net:(?1845543)net) /\
      (cfun_lim1:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845543->?1845552->real^2)->(?1845552->real^2)->(?1845543)net->bool)
      ((s:(?1845552->real^2)->bool),
       (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2))
      (g:?1845543->?1845552->real^2)
      (m:?1845552->real^2)
      (net:(?1845543)net)
      ==> (cfun_lim1:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845543->?1845552->real^2)->(?1845552->real^2)->(?1845543)net->bool)
          ((s:(?1845552->real^2)->bool),
           (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2))
          (\(x:?1845543).
               (cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
               ((f:?1845543->?1845552->real^2) (x:?1845543))
               ((g:?1845543->?1845552->real^2) (x:?1845543)))
          ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
           (l:?1845552->real^2)
          (m:?1845552->real^2))
          (net:(?1845543)net) [2]
  proof
    let s be (?1845552->real^2)->bool;
    let inprod be (?1845552->real^2)->(?1845552->real^2)->real^2;
    let f g be ?1845543->?1845552->real^2;
    let l m be ?1845552->real^2;
    let net be (?1845543)net;
    (is_inner_space:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->bool)
    ((s:(?1845552->real^2)->bool),
    (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2))
    ==> (m:?1845552->real^2) IN (s:(?1845552->real^2)->bool)
    ==> (l:?1845552->real^2) IN (s:(?1845552->real^2)->bool)
    ==> (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
       (\(x:?1845543).
            (real_lt:real->real->bool)
            ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
             (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
             ((g:?1845543->?1845552->real^2) (x:?1845543))
            (m:?1845552->real^2))
            (e:real))
       (net:(?1845543)net))
    ==> (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
       (\(x:?1845543).
            (real_lt:real->real->bool)
            ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
             (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
             ((f:?1845543->?1845552->real^2) (x:?1845543))
            (l:?1845552->real^2))
            (e:real))
       (net:(?1845543)net))
    ==> (!(x:?1845543).
    (g:?1845543->?1845552->real^2) (x:?1845543) IN
    (s:(?1845552->real^2)->bool))
    ==> (!(x:?1845543).
    (f:?1845543->?1845552->real^2) (x:?1845543) IN
    (s:(?1845552->real^2)->bool))
    ==> (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
       (\(x:?1845543).
            (real_lt:real->real->bool)
            ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
             (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
             ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
              ((f:?1845543->?1845552->real^2) (x:?1845543))
             ((g:?1845543->?1845552->real^2) (x:?1845543)))
            ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
             (l:?1845552->real^2)
            (m:?1845552->real^2)))
            (e:real))
       (net:(?1845543)net)) [3]
    proof
      assume (is_inner_space:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->bool)
             ((s:(?1845552->real^2)->bool),
              (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)) [4];
      assume (m:?1845552->real^2) IN (s:(?1845552->real^2)->bool) [5];
      assume (l:?1845552->real^2) IN (s:(?1845552->real^2)->bool) [6];
      assume !(e:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (e:real)
                 ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
                     (\(x:?1845543).
                          (real_lt:real->real->bool)
                          ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                           (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                           ((g:?1845543->?1845552->real^2)
                           (x:?1845543))
                          (m:?1845552->real^2))
                          (e:real))
                     (net:(?1845543)net) [7];
      assume !(e:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (e:real)
                 ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
                     (\(x:?1845543).
                          (real_lt:real->real->bool)
                          ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                           (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                           ((f:?1845543->?1845552->real^2)
                           (x:?1845543))
                          (l:?1845552->real^2))
                          (e:real))
                     (net:(?1845543)net) [8];
      assume !(x:?1845543).
                 (g:?1845543->?1845552->real^2) (x:?1845543) IN
                 (s:(?1845552->real^2)->bool) [9];
      assume !(x:?1845543).
                 (f:?1845543->?1845552->real^2) (x:?1845543) IN
                 (s:(?1845552->real^2)->bool) [10];
      !(e:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
          ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
              (\(x:?1845543).
                   (real_lt:real->real->bool)
                   ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                    (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                    ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
                     ((f:?1845543->?1845552->real^2) (x:?1845543))
                    ((g:?1845543->?1845552->real^2) (x:?1845543)))
                   ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
                    (l:?1845552->real^2)
                   (m:?1845552->real^2)))
                   (e:real))
              (net:(?1845543)net) [11]
      proof
        let e be real;
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
        ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
            (\(x:?1845543).
                 (real_lt:real->real->bool)
                 ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                  (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                  ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
                   ((f:?1845543->?1845552->real^2) (x:?1845543))
                  ((g:?1845543->?1845552->real^2) (x:?1845543)))
                 ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
                  (l:?1845552->real^2)
                 (m:?1845552->real^2)))
                 (e:real))
            (net:(?1845543)net) [12]
        proof
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (e:real) [13];
          !(x:?1845543).
              (\(x:?1845543).
                   (real_lt:real->real->bool)
                   ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                    (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                    ((f:?1845543->?1845552->real^2) (x:?1845543))
                   (l:?1845552->real^2))
                   ((real_div:real->real->real) (e:real)
                   ((real_of_num:num->real)2)) /\
                   (real_lt:real->real->bool)
                   ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                    (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                    ((g:?1845543->?1845552->real^2) (x:?1845543))
                   (m:?1845552->real^2))
                   ((real_div:real->real->real) (e:real)
                   ((real_of_num:num->real)2)))
              (x:?1845543)
              ==> (\(x:?1845543).
                       (real_lt:real->real->bool)
                       ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                        (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                        ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
                         ((f:?1845543->?1845552->real^2) (x:?1845543))
                        ((g:?1845543->?1845552->real^2) (x:?1845543)))
                       ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
                        (l:?1845552->real^2)
                       (m:?1845552->real^2)))
                       (e:real))
                  (x:?1845543) [14]
          proof
            let x be ?1845543;
            (real_le:real->real->bool)
            ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
             (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
             ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
              ((f:?1845543->?1845552->real^2) (x:?1845543))
             ((g:?1845543->?1845552->real^2) (x:?1845543)))
            ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
             (l:?1845552->real^2)
            (m:?1845552->real^2)))
            ((real_add:real->real->real)
             ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
              (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
              ((f:?1845543->?1845552->real^2) (x:?1845543))
             (l:?1845552->real^2))
            ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
             (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
             ((g:?1845543->?1845552->real^2) (x:?1845543))
            (m:?1845552->real^2))) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CFUN_DIST_TRIANGLE_ADD]),10,9,6,5,4,13;
            (real_lt:real->real->bool)
            ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
             (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
             ((f:?1845543->?1845552->real^2) (x:?1845543))
            (l:?1845552->real^2))
            ((real_div:real->real->real) (e:real)
            ((real_of_num:num->real)2)) /\
            (real_lt:real->real->bool)
            ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
             (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
             ((g:?1845543->?1845552->real^2) (x:?1845543))
            (m:?1845552->real^2))
            ((real_div:real->real->real) (e:real)
            ((real_of_num:num->real)2))
            ==> (real_lt:real->real->bool)
                ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                 (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                 ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
                  ((f:?1845543->?1845552->real^2) (x:?1845543))
                 ((g:?1845543->?1845552->real^2) (x:?1845543)))
                ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
                 (l:?1845552->real^2)
                (m:?1845552->real^2)))
                (e:real) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "z <= x + y ==> x < e / &2 /\\ y < e / &2 ==> z < e"))),10,9,6,5,4,13,15;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),10,9,6,5,4,13,16;
          (eventually:(?1845543->bool)->(?1845543)net->bool)
          (\(x:?1845543).
               (real_lt:real->real->bool)
               ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                ((f:?1845543->?1845552->real^2) (x:?1845543))
               (l:?1845552->real^2))
               ((real_div:real->real->real) (e:real)
               ((real_of_num:num->real)2)) /\
               (real_lt:real->real->bool)
               ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                ((g:?1845543->?1845552->real^2) (x:?1845543))
               (m:?1845552->real^2))
               ((real_div:real->real->real) (e:real)
               ((real_of_num:num->real)2)))
          (net:(?1845543)net)
          ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
              (\(x:?1845543).
                   (real_lt:real->real->bool)
                   ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                    (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                    ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
                     ((f:?1845543->?1845552->real^2) (x:?1845543))
                    ((g:?1845543->?1845552->real^2) (x:?1845543)))
                   ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
                    (l:?1845552->real^2)
                   (m:?1845552->real^2)))
                   (e:real))
              (net:(?1845543)net) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO)),10,9,6,5,4,13,14;
          ((real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_div:real->real->real) (e:real)
           ((real_of_num:num->real)2))
           ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
               (\(x:?1845543).
                    (real_lt:real->real->bool)
                    ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                     (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                     ((f:?1845543->?1845552->real^2) (x:?1845543))
                    (l:?1845552->real^2))
                    ((real_div:real->real->real) (e:real)
                    ((real_of_num:num->real)2)))
               (net:(?1845543)net))
          ==> ((real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((real_div:real->real->real) (e:real)
               ((real_of_num:num->real)2))
               ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
                   (\(x:?1845543).
                        (real_lt:real->real->bool)
                        ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                         (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                         ((g:?1845543->?1845552->real^2) (x:?1845543))
                        (m:?1845552->real^2))
                        ((real_div:real->real->real) (e:real)
                        ((real_of_num:num->real)2)))
                   (net:(?1845543)net))
          ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
              (\(x:?1845543).
                   (real_lt:real->real->bool)
                   ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
                    (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
                    ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
                     ((f:?1845543->?1845552->real^2) (x:?1845543))
                    ((g:?1845543->?1845552->real^2) (x:?1845543)))
                   ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
                    (l:?1845552->real^2)
                   (m:?1845552->real^2)))
                   (e:real))
              (net:(?1845543)net) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_HALF; IMP_IMP; GSYM EVENTUALLY_AND]),10,9,6,5,4,13,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "e / &2"))))),10,9,8,7,6,5,4,13,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),10,9,8,7,6,5,4,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "e:real")),10,9,8,7,6,5,4,11;
    (!(x:?1845543).
    (f:?1845543->?1845552->real^2) (x:?1845543) IN
    (s:(?1845552->real^2)->bool)) /\
    (!(x:?1845543).
    (g:?1845543->?1845552->real^2) (x:?1845543) IN
    (s:(?1845552->real^2)->bool)) /\
    (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
    (\(x:?1845543).
        (real_lt:real->real->bool)
        ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
         (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
         ((f:?1845543->?1845552->real^2) (x:?1845543))
        (l:?1845552->real^2))
        (e:real))
    (net:(?1845543)net)) /\
    (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
    (\(x:?1845543).
        (real_lt:real->real->bool)
        ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
         (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
         ((g:?1845543->?1845552->real^2) (x:?1845543))
        (m:?1845552->real^2))
        (e:real))
    (net:(?1845543)net)) /\
    (l:?1845552->real^2) IN (s:(?1845552->real^2)->bool) /\
    (m:?1845552->real^2) IN (s:(?1845552->real^2)->bool) /\
    (is_inner_space:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->bool)
    ((s:(?1845552->real^2)->bool),
    (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2))
    ==> (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
       (\(x:?1845543).
            (real_lt:real->real->bool)
            ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
             (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
             ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
              ((f:?1845543->?1845552->real^2) (x:?1845543))
             ((g:?1845543->?1845552->real^2) (x:?1845543)))
            ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
             (l:?1845552->real^2)
            (m:?1845552->real^2)))
            (e:real))
       (net:(?1845543)net)) [19] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
    (!(x:?1845543).
    (f:?1845543->?1845552->real^2) (x:?1845543) IN
    (s:(?1845552->real^2)->bool)) /\
    (!(x:?1845543).
    (g:?1845543->?1845552->real^2) (x:?1845543) IN
    (s:(?1845552->real^2)->bool)) /\
    (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
    (\(x:?1845543).
        (real_lt:real->real->bool)
        ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
         (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
         ((f:?1845543->?1845552->real^2) (x:?1845543))
        (l:?1845552->real^2))
        (e:real))
    (net:(?1845543)net)) /\
    (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
    (\(x:?1845543).
        (real_lt:real->real->bool)
        ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
         (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
         ((g:?1845543->?1845552->real^2) (x:?1845543))
        (m:?1845552->real^2))
        (e:real))
    (net:(?1845543)net)) /\
    (l:?1845552->real^2) IN (s:(?1845552->real^2)->bool) /\
    (m:?1845552->real^2) IN (s:(?1845552->real^2)->bool) /\
    (is_inner_space:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->bool)
    ((s:(?1845552->real^2)->bool),
    (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2))
    ==> (!(x:?1845543).
    (cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
    ((f:?1845543->?1845552->real^2) (x:?1845543))
    ((g:?1845543->?1845552->real^2) (x:?1845543)) IN
    (s:(?1845552->real^2)->bool)) /\
    (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845543->bool)->(?1845543)net->bool)
       (\(x:?1845543).
            (real_lt:real->real->bool)
            ((cfun_dist:((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845552->real^2)->(?1845552->real^2)->real)
             (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)
             ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
              ((f:?1845543->?1845552->real^2) (x:?1845543))
             ((g:?1845543->?1845552->real^2) (x:?1845543)))
            ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
             (l:?1845552->real^2)
            (m:?1845552->real^2)))
            (e:real))
       (net:(?1845543)net)) /\
    (cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
    (l:?1845552->real^2)
    (m:?1845552->real^2) IN
    (s:(?1845552->real^2)->bool) /\
    (is_inner_space:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->bool)
    ((s:(?1845552->real^2)->bool),
    (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2)) [20]
      by MIZ3_HOL_BRANCHES [] 1 (IMP_REWRITE_TAC [INNER_SPACE_ADD]),19;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cfun_lim; CONJ_ACI]),20;
  !(net:(?1845543)net) (f:?1845543->?1845552->real^2) (g:?1845543->?1845552->real^2) 
      (l:?1845552->real^2) (m:?1845552->real^2) (s:(?1845552->real^2)->bool) 
      (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2).
      (cfun_lim1:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845543->?1845552->real^2)->(?1845552->real^2)->(?1845543)net->bool)
      ((s:(?1845552->real^2)->bool),
       (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2))
      (f:?1845543->?1845552->real^2)
      (l:?1845552->real^2)
      (net:(?1845543)net) /\
      (cfun_lim1:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845543->?1845552->real^2)->(?1845552->real^2)->(?1845543)net->bool)
      ((s:(?1845552->real^2)->bool),
       (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2))
      (g:?1845543->?1845552->real^2)
      (m:?1845552->real^2)
      (net:(?1845543)net)
      ==> (cfun_lim1:((?1845552->real^2)->bool)#((?1845552->real^2)->(?1845552->real^2)->real^2)->(?1845543->?1845552->real^2)->(?1845552->real^2)->(?1845543)net->bool)
          ((s:(?1845552->real^2)->bool),
           (inprod:(?1845552->real^2)->(?1845552->real^2)->real^2))
          (\(x:?1845543).
               (cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
               ((f:?1845543->?1845552->real^2) (x:?1845543))
               ((g:?1845543->?1845552->real^2) (x:?1845543)))
          ((cfun_add:(?1845552->real^2)->(?1845552->real^2)->?1845552->real^2)
           (l:?1845552->real^2)
          (m:?1845552->real^2))
          (net:(?1845543)net) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INNER_SPACE_THM]),21;
|miz}));;

let CFUN_LIM_SUB = Miz3_inline.prove
 (`!net f g l m innerspc.
    cfun_lim1 innerspc f l net /\ cfun_lim1 innerspc g m net
        ==> cfun_lim1 innerspc (\x. f(x) - g(x)) (l-m) net`,
  ("@binding:Functionspaces/cfunspace.ml:2502:4:CFUN_LIM_SUB:0", {miz|!net (f:?1845612->?1845621->real^2) g l m innerspc. (cfun_lim1 innerspc f l net /\ cfun_lim1 innerspc g m net
==> cfun_lim1 innerspc (\x. f x - g x) (l - m) net) by (REWRITE_TAC [CFUN_SUB_NEG] THEN ASM_SIMP_TAC [CFUN_LIM_ADD; CFUN_LIM_NEG]);
|miz}));;

let CFUN_LIM_CONST = Miz3_inline.prove
 (`!net s inprod y. y IN s /\ is_inner_space (s,inprod)
     ==> cfun_lim1 (s,inprod) (\x. y) y net`,
  ("@binding:Functionspaces/cfunspace.ml:2508:4:CFUN_LIM_CONST:0", {miz|!(net:(?1845669)net) (s:(?1845662->real^2)->bool) inprod y. (y IN s /\ is_inner_space (s,inprod)
==> cfun_lim1 (s,inprod) (\x. y) y net) by IMP_REWRITE_TAC [cfun_lim; CFUN_DIST_REFL; EVENTUALLY_TRUE];
|miz}));;

let CFUN_LIM_SMUL = Miz3_inline.prove
 (`!a net f l  innerspc.
    cfun_lim1 innerspc f l net
        ==> cfun_lim1 innerspc (\x. a% f(x)) (a%l) net`,
          ("@binding:Functionspaces/cfunspace.ml:2513:4:CFUN_LIM_SMUL:0", {miz|!(a:real^2) (net:(?1845711)net) (f:?1845711->?1845721->real^2) (l:?1845721->real^2) 
    (innerspc:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)).
    (cfun_lim1:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)->(?1845711->?1845721->real^2)->(?1845721->real^2)->(?1845711)net->bool)
    (innerspc:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2))
    (f:?1845711->?1845721->real^2)
    (l:?1845721->real^2)
    (net:(?1845711)net)
    ==> (cfun_lim1:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)->(?1845711->?1845721->real^2)->(?1845721->real^2)->(?1845711)net->bool)
        (innerspc:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2))
        (\(x:?1845711).
             (cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
             (a:real^2)
             ((f:?1845711->?1845721->real^2) (x:?1845711)))
        ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
         (a:real^2)
        (l:?1845721->real^2))
        (net:(?1845711)net) [1]
proof
  !(s:(?1845721->real^2)->bool) (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2) 
      (f:?1845711->?1845721->real^2) (a:real^2) (l:?1845721->real^2) (net:(?1845711)net).
      (cfun_lim1:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)->(?1845711->?1845721->real^2)->(?1845721->real^2)->(?1845711)net->bool)
      ((s:(?1845721->real^2)->bool),
       (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2))
      (f:?1845711->?1845721->real^2)
      (l:?1845721->real^2)
      (net:(?1845711)net)
      ==> (cfun_lim1:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)->(?1845711->?1845721->real^2)->(?1845721->real^2)->(?1845711)net->bool)
          ((s:(?1845721->real^2)->bool),
           (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2))
          (\(x:?1845711).
               (cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
               (a:real^2)
               ((f:?1845711->?1845721->real^2) (x:?1845711)))
          ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
           (a:real^2)
          (l:?1845721->real^2))
          (net:(?1845711)net) [2]
  proof
    let s be (?1845721->real^2)->bool;
    let inprod be (?1845721->real^2)->(?1845721->real^2)->real^2;
    let f be ?1845711->?1845721->real^2;
    let a be real^2;
    let l be ?1845721->real^2;
    let net be (?1845711)net;
    assume (cfun_lim1:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)->(?1845711->?1845721->real^2)->(?1845721->real^2)->(?1845711)net->bool)
           ((s:(?1845721->real^2)->bool),
            (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2))
           (f:?1845711->?1845721->real^2)
           (l:?1845721->real^2)
           (net:(?1845711)net) [3];
    (is_inner_space:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)->bool)
    ((s:(?1845721->real^2)->bool),
    (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2)) /\
    (l:?1845721->real^2) IN (s:(?1845721->real^2)->bool) /\
    (!(x:?1845711).
    (f:?1845711->?1845721->real^2) (x:?1845711) IN
    (s:(?1845721->real^2)->bool)) /\
    (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (eventually:(?1845711->bool)->(?1845711)net->bool)
    (\(x:?1845711).
        (real_lt:real->real->bool)
        ((cfun_dist:((?1845721->real^2)->(?1845721->real^2)->real^2)->(?1845721->real^2)->(?1845721->real^2)->real)
         (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2)
         ((f:?1845711->?1845721->real^2) (x:?1845711))
        (l:?1845721->real^2))
        (e:real))
    (net:(?1845711)net))
    ==> ((is_cfun_subspace:((?1845721->real^2)->bool)->bool)
    (s:(?1845721->real^2)->bool) /\
    (!(x:?1845721->real^2) (y:?1845721->real^2).
    (x:?1845721->real^2) IN (s:(?1845721->real^2)->bool) /\
    (y:?1845721->real^2) IN (s:(?1845721->real^2)->bool)
    ==> (cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
        (a:real^2)
        ((cfun_add:(?1845721->real^2)->(?1845721->real^2)->?1845721->real^2)
         (x:?1845721->real^2)
        (y:?1845721->real^2)) =
        (cfun_add:(?1845721->real^2)->(?1845721->real^2)->?1845721->real^2)
        ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
         (a:real^2)
        (x:?1845721->real^2))
        ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
         (a:real^2)
        (y:?1845721->real^2)) /\
        (!(a':real^2).
             (cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
             (a:real^2)
             ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
              (a':real^2)
             (x:?1845721->real^2)) =
             (cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
             (a':real^2)
             ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
              (a:real^2)
             (x:?1845721->real^2))))) /\
    (!(x:?1845721->real^2).
    (x:?1845721->real^2) IN (s:(?1845721->real^2)->bool)
    ==> (cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
       (a:real^2)
       (x:?1845721->real^2) IN
       (s:(?1845721->real^2)->bool)) /\
    (!(x:?1845711).
    (f:?1845711->?1845721->real^2) (x:?1845711) IN
    (s:(?1845721->real^2)->bool)) /\
    (l:?1845721->real^2) IN (s:(?1845721->real^2)->bool) [4]
    proof
      assume (is_inner_space:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)->bool)
             ((s:(?1845721->real^2)->bool),
              (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2)) /\
             (l:?1845721->real^2) IN (s:(?1845721->real^2)->bool) /\
             (!(x:?1845711).
                  (f:?1845711->?1845721->real^2) (x:?1845711) IN
                  (s:(?1845721->real^2)->bool)) /\
             (!(e:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (e:real)
                  ==> (eventually:(?1845711->bool)->(?1845711)net->bool)
                      (\(x:?1845711).
                           (real_lt:real->real->bool)
                           ((cfun_dist:((?1845721->real^2)->(?1845721->real^2)->real^2)->(?1845721->real^2)->(?1845721->real^2)->real)
                            (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2)
                            ((f:?1845711->?1845721->real^2)
                            (x:?1845711))
                           (l:?1845721->real^2))
                           (e:real))
                      (net:(?1845711)net)) [5];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [INNER_SPACE_IS_SUBSPACE;
  CFUN_SUBSPACE_SMUL;
  CFUN_ADD_LDISTRIB;
  CFUN_SMUL_ASSOC;
  COMPLEX_MUL_SYM]),5;
    ((is_cfun_subspace:((?1845721->real^2)->bool)->bool)
    (s:(?1845721->real^2)->bool) /\
    (!(x:?1845721->real^2) (y:?1845721->real^2).
    (x:?1845721->real^2) IN (s:(?1845721->real^2)->bool) /\
    (y:?1845721->real^2) IN (s:(?1845721->real^2)->bool)
    ==> (cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2) (a:real^2)
    ((cfun_add:(?1845721->real^2)->(?1845721->real^2)->?1845721->real^2)
     (x:?1845721->real^2)
    (y:?1845721->real^2)) =
    (cfun_add:(?1845721->real^2)->(?1845721->real^2)->?1845721->real^2)
    ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
     (a:real^2)
    (x:?1845721->real^2))
    ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
     (a:real^2)
    (y:?1845721->real^2)) /\
    (!(a':real^2).
         (cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
         (a:real^2)
         ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
          (a':real^2)
         (x:?1845721->real^2)) =
         (cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
         (a':real^2)
         ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
          (a:real^2)
         (x:?1845721->real^2))))) /\
    (!(x:?1845721->real^2).
    (x:?1845721->real^2) IN (s:(?1845721->real^2)->bool)
    ==> (cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2) (a:real^2)
    (x:?1845721->real^2) IN
    (s:(?1845721->real^2)->bool)) /\
    (!(x:?1845711).
    (f:?1845711->?1845721->real^2) (x:?1845711) IN
    (s:(?1845721->real^2)->bool)) /\
    (l:?1845721->real^2) IN (s:(?1845721->real^2)->bool) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [cfun_lim])),3,4;
    (cfun_lim1:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)->(?1845711->?1845721->real^2)->(?1845721->real^2)->(?1845711)net->bool)
    ((s:(?1845721->real^2)->bool),
    (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2))
    (f:?1845711->?1845721->real^2)
    (l:?1845721->real^2)
    (net:(?1845711)net) /\
    (is_unbounded_linear_cop:((?1845721->real^2)->bool)->((?1845721->real^2)->?1845721->real^2)->bool)
    (s:(?1845721->real^2)->bool)
    ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2) (a:real^2)) /\
    (!(x:?1845721->real^2).
    (x:?1845721->real^2) IN (s:(?1845721->real^2)->bool)
    ==> (x:?1845721->real^2) IN (s:(?1845721->real^2)->bool) /\
    (cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2) (a:real^2)
    (x:?1845721->real^2) IN
    (s:(?1845721->real^2)->bool)) /\
    (!(x:?1845711).
    (f:?1845711->?1845721->real^2) (x:?1845711) IN
    (s:(?1845721->real^2)->bool)) /\
    (l:?1845721->real^2) IN (s:(?1845721->real^2)->bool) /\
    (is_bounded1:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)->((?1845721->real^2)->?1845721->real^2)->bool)
    ((s:(?1845721->real^2)->bool),
    (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2))
    ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2) (a:real^2)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [REWRITE_RULE [ETA_AX] SCALAR_BOUNDED; is_unbounded_linear_cop]),3,6;
    ?(s1:(?1845721->real^2)->bool).
    (cfun_lim1:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)->(?1845711->?1845721->real^2)->(?1845721->real^2)->(?1845711)net->bool)
    ((s:(?1845721->real^2)->bool),
    (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2))
    (f:?1845711->?1845721->real^2)
    (l:?1845721->real^2)
    (net:(?1845711)net) /\
    (is_unbounded_linear_cop:((?1845721->real^2)->bool)->((?1845721->real^2)->?1845721->real^2)->bool)
    (s1:(?1845721->real^2)->bool)
    ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2) (a:real^2)) /\
    (!(x:?1845721->real^2).
    (x:?1845721->real^2) IN (s1:(?1845721->real^2)->bool)
    ==> (x:?1845721->real^2) IN (s:(?1845721->real^2)->bool) /\
       (cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
       (a:real^2)
       (x:?1845721->real^2) IN
       (s:(?1845721->real^2)->bool)) /\
    (!(x:?1845711).
    (f:?1845711->?1845721->real^2) (x:?1845711) IN
    (s1:(?1845721->real^2)->bool)) /\
    (l:?1845721->real^2) IN (s1:(?1845721->real^2)->bool) /\
    (is_bounded1:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)->((?1845721->real^2)->?1845721->real^2)->bool)
    ((s:(?1845721->real^2)->bool),
    (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2))
    ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2) (a:real^2)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (Pa.EXISTS_TAC "s"),3,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC CFUN_LIM_ULINEAR),3,8;
  !(a:real^2) (net:(?1845711)net) (f:?1845711->?1845721->real^2) (l:?1845721->real^2) 
      (s:(?1845721->real^2)->bool) (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2).
      (cfun_lim1:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)->(?1845711->?1845721->real^2)->(?1845721->real^2)->(?1845711)net->bool)
      ((s:(?1845721->real^2)->bool),
       (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2))
      (f:?1845711->?1845721->real^2)
      (l:?1845721->real^2)
      (net:(?1845711)net)
      ==> (cfun_lim1:((?1845721->real^2)->bool)#((?1845721->real^2)->(?1845721->real^2)->real^2)->(?1845711->?1845721->real^2)->(?1845721->real^2)->(?1845711)net->bool)
          ((s:(?1845721->real^2)->bool),
           (inprod:(?1845721->real^2)->(?1845721->real^2)->real^2))
          (\(x:?1845711).
               (cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
               (a:real^2)
               ((f:?1845711->?1845721->real^2) (x:?1845711)))
          ((cfun_smul:real^2->(?1845721->real^2)->?1845721->real^2)
           (a:real^2)
          (l:?1845721->real^2))
          (net:(?1845711)net) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_INNER_SPACE_THM]),9;
|miz})
                  );;


let CFUN_LIM_NORM_UBOUND = Miz3_inline.prove
 (`!net:(A)net f l b s inprod.
      ~(trivial_limit net) /\
      cfun_lim1 (s,inprod) f l net /\
      eventually (\x. cfun_norm inprod (f x) <= b) net
      ==> cfun_norm inprod l <= b`,
  ("@binding:Functionspaces/cfunspace.ml:2526:4:CFUN_LIM_NORM_UBOUND:0", {miz|!net (f:A->?1845886->real^2) l b s inprod. (~trivial_limit net /\
cfun_lim1 (s,inprod) f l net /\
eventually (\x. cfun_norm inprod (f x) <= b) net
==> cfun_norm inprod l <= b)
proof
  let net be (A)net;
  let f be A->?1845886->real^2;
  let l be ?1845886->real^2;
  let b be real;
  let s be (?1845886->real^2)->bool;
  let inprod be (?1845886->real^2)->(?1845886->real^2)->real^2;
  now [sufficient]
    assume ~trivial_limit net [hyp];
    thus cfun_lim1 (s,inprod) f l net /\
    eventually (\x. cfun_norm inprod (f x) <= b) net
    ==> cfun_norm inprod l <= b
    proof
      &0 < cfun_norm inprod l - b
      ==> ~(cfun_lim1 (s,inprod) f l net /\
            eventually (\x. cfun_norm inprod (f x) <= b) net) [sufficient3]
      proof
        assume &0 < cfun_norm inprod l - b [hyp2];
        now [sufficient5]
          assume is_inner_space (s,inprod) [hyp3];
          assume l IN s [hyp4];
          assume forall x. f x IN s [hyp5];
          assume forall e. &0 < e ==> eventually (\x. cfun_dist inprod (f x) l < e) net [hyp6];
          thus eventually (\x. cfun_norm inprod (f x) <= b) net ==> false
          proof
            now [sufficient10]
              let x be A;
              thus cfun_dist inprod (f x) l < cfun_norm inprod l - b /\
              cfun_norm inprod (f x) <= b
              ==> false
              proof
                is_inner_space (s,inprod) /\ l IN s /\ f x IN s [sufficient12] by ASM_REWRITE_TAC [], hyp3, hyp4, hyp5;
                cfun_norm inprod l <= cfun_norm inprod (f x - l) + b \/
                ~(cfun_norm inprod (f x) <= b) [sufficient11] by exec_tactic "let STEP =\n  MESON\n    [CFUN_NORM_SUB_INEQ;\n    CFUN_NORM_SUB;\n    REAL_ARITH (parse_term \"z <= b /\\\\  x-z <= y ==> x  <= y+b\")]\n    (parse_term\n       \"is_inner_space (s,inprod) /\\\\ l IN s /\\\\ f IN s\\n    ==> cfun_norm inprod l <= cfun_norm inprod (f-l) + b \\\\/\\n         ~(cfun_norm inprod f <= b)\") in\nMATCH_MP_TAC STEP", hyp, hyp3, hyp4, hyp5, hyp6, sufficient12;
              qed by REWRITE_TAC
                [REAL_NOT_LT; REAL_LE_SUB_RADD; DE_MORGAN_THM; cfun_dist; GSYM cfun_norm], sufficient11;
            end;
            ~(exists x.
                  cfun_dist inprod (f x) l < cfun_norm inprod l - b /\
                  cfun_norm inprod (f x) <= b) [sufficient9] by DISCH_THEN (X_CHOOSE_THEN `x:A` MP_TAC), hyp, hyp3, hyp4, hyp5, hyp6, sufficient10;
            trivial_limit net \/
            (exists x.
                 (\x.
                      cfun_dist inprod (f x) l < cfun_norm inprod l - b /\
                      cfun_norm inprod (f x) <= b)
                 x)
            ==> false [sufficient8] by ASM_REWRITE_TAC [], hyp, hyp3, hyp4, hyp5, hyp6, sufficient9;
            ~eventually
             (\x.
                  cfun_dist inprod (f x) l < cfun_norm inprod l - b /\
                  cfun_norm inprod (f x) <= b)
             net [sufficient7] by DISCH_THEN ((o) MP_TAC (MATCH_MP EVENTUALLY_HAPPENS)), hyp, hyp3, hyp4, hyp5, hyp6, sufficient8;
            eventually (\x. cfun_dist inprod (f x) l < cfun_norm inprod l - b) net
            ==> eventually (\x. cfun_norm inprod (f x) <= b) net
            ==> false [sufficient6] by REWRITE_TAC
              [TAUT `p ==> q ==> F <=> ~(p /\ q)`; GSYM EVENTUALLY_AND], sufficient7;
          qed by FIRST_X_ASSUM (ANTE_RES_THEN MP_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient6;
        end;
        ~((is_inner_space (s,inprod) /\
           l IN s /\
           (forall x. f x IN s) /\
           (forall e.
                &0 < e ==> eventually (\x. cfun_dist inprod (f x) l < e) net)) /\
          eventually (\x. cfun_norm inprod (f x) <= b) net) [sufficient4] by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC), hyp, hyp2, sufficient5;
      qed by REWRITE_TAC [cfun_lim], sufficient4;
      ~(cfun_norm inprod l <= b)
      ==> ~(cfun_lim1 (s,inprod) f l net /\
            eventually (\x. cfun_norm inprod (f x) <= b) net) [sufficient2] by REWRITE_TAC [REAL_ARITH `~(l <= b) <=> &0 < l - b`], sufficient3;
    qed by GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM], hyp, sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz})
  );;


let CFUN_LIM_UNIQUE = Miz3_inline.prove
 (`!net:(A)net f l l' s inprod.
      ~(trivial_limit net) /\ cfun_lim1 (s,inprod) f l net
      /\ cfun_lim1 (s,inprod) f l' net ==> (l equv l') inprod`,
  ("@binding:Functionspaces/cfunspace.ml:2552:4:CFUN_LIM_UNIQUE:0", {miz|!net (f:A->?1845948->real^2) l l' s inprod. (~trivial_limit net /\
cfun_lim1 (s,inprod) f l net /\
cfun_lim1 (s,inprod) f l' net
==> (l equv l') inprod)
proof
  let net be (A)net;
  let f be A->?1845948->real^2;
  let l l' be ?1845948->real^2;
  let s be (?1845948->real^2)->bool;
  let inprod be (?1845948->real^2)->(?1845948->real^2)->real^2;
  now [sufficient]
    assume ~trivial_limit net [hyp];
    thus cfun_lim1 (s,inprod) f l net /\ cfun_lim1 (s,inprod) f l' net
    ==> (l equv l') inprod
    proof
      now [sufficient2]
        assume (is_inner_space (s,inprod) /\
         l IN s /\
         (forall x. f x IN s) /\
         (forall e.
              &0 < e ==> eventually (\x. cfun_dist inprod (f x) l < e) net)) /\
        is_inner_space (s,inprod) /\
        l' IN s /\
        (forall x. f x IN s) /\
        (forall e.
             &0 < e ==> eventually (\x. cfun_dist inprod (f x) l' < e) net) [hyp2];
        assume cfun_lim1 (s,inprod) (\x. cfun_zero) (l - l') net [hyp3];
        thus (l equv l') inprod
        proof
          forall e. &0 < e ==> cfun_norm inprod (l - l') <= e [first]
          proof
            let e be real;
            assume &0 < e [hyp4];
            eventually (\x. cfun_norm inprod cfun_zero <= e) net [sufficient5] by (IMP_REWRITE_TAC [CFUN_NORM_0; REAL_LT_IMP_LE] THEN ASM_MESON_TAC [eventually]), hyp, hyp2, hyp3, hyp4;
            ~trivial_limit net /\
            cfun_lim1 (s,inprod) (\x. cfun_zero) (l - l') net /\
            eventually (\x. cfun_norm inprod ((\x. cfun_zero) x) <= e) net [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient5;
            exists (net :(A)net) f s.
                ~trivial_limit (net :(A)net) /\
                cfun_lim1 (s,inprod) f (l - l') (net :(A)net) /\
                eventually (\x. cfun_norm inprod (f x) <= e) (net :(A)net) [sufficient3] by MAP_EVERY Pa.EXISTS_TAC ["net:(A)net"; "\\x:A. cfun_zero"; "s"], hyp, hyp2, hyp3, hyp4, sufficient4;
          qed by MATCH_MP_TAC CFUN_LIM_NORM_UBOUND, sufficient3;
          (forall e. &0 < e ==> cfun_norm inprod (l - l') <= e)
          ==> (l equv l') inprod [second]
          proof
            &0 < cfun_norm inprod (l - l')
            ==> &0 < cfun_norm inprod (l - l') / &2 /\
                ~(cfun_norm inprod (l - l') <= cfun_norm inprod (l - l') / &2) [sufficient10] by (ASM_SIMP_TAC [REAL_LT_RDIV_EQ; REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3;
            (forall s'.
                 is_inner_space (s',inprod) /\ l IN s' /\ l' IN s'
                 ==> &0 < cfun_norm inprod (l - l'))
            ==> &0 < cfun_norm inprod (l - l') / &2 /\
                ~(cfun_norm inprod (l - l') <= cfun_norm inprod (l - l') / &2) [sufficient9] by DISCH_THEN
              (fun thm ->
                 ASSUM_LIST (fun thms -> MP_TAC (REWRITE_RULE thms (Pa.SPECL ["s"] thm)))), hyp, hyp2, hyp3, sufficient10;
            (forall s'.
                 is_inner_space (s',inprod) /\ l IN s' /\ l' IN s'
                 ==> &0 < cfun_dist inprod l l')
            ==> &0 < cfun_norm inprod (l - l') / &2 /\
                ~(cfun_norm inprod (l - l') <= cfun_norm inprod (l - l') / &2) [sufficient8] by REWRITE_TAC [cfun_dist; GSYM cfun_norm], sufficient9;
            ~(l equv l') inprod
            ==> ~(&0 < cfun_norm inprod (l - l') / &2
                  ==> cfun_norm inprod (l - l') <= cfun_norm inprod (l - l') / &2) [sufficient7] by IMP_REWRITE_TAC [CFUN_DIST_NZ], hyp, hyp2, hyp3, sufficient8;
            (&0 < cfun_norm inprod (l - l') / &2
             ==> cfun_norm inprod (l - l') <= cfun_norm inprod (l - l') / &2)
            ==> (l equv l') inprod [sufficient6] by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient7;
          qed by DISCH_THEN ((o) MP_TAC (Pa.SPEC "cfun_norm inprod (l-l') / &2")), hyp, hyp2, hyp3, sufficient6;
        qed by Pa.SUBGOAL_THEN "!e. &0 < e ==> cfun_norm inprod (l-l') <= e" MP_TAC, hyp, hyp2, hyp3, first, second;
      end;
    qed by DISCH_THEN
      (fun thm ->
         then_ (ASSUME_TAC (REWRITE_RULE [cfun_lim] thm))
           (ASSUME_TAC (REWRITE_RULE [CFUN_SUB_REFL] (MATCH_MP CFUN_LIM_SUB thm)))), hyp, sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

let CFUN_SERIES_ADD = Miz3_inline.prove
 (`!f g l l' s innerspc. cfun_sums innerspc f l s /\ cfun_sums innerspc g l' s
   ==> cfun_sums innerspc (\n.f n + g n) (l+l') s`,
  ("@binding:Functionspaces/cfunspace.ml:2574:4:CFUN_SERIES_ADD:0", {miz|!(f:num->?1846079->real^2) g l l' s innerspc. (cfun_sums innerspc f l s /\ cfun_sums innerspc g l' s
==> cfun_sums innerspc (\n. f n + g n) (l + l') s) by SIMP_TAC [cfun_sums; FINITE_INTER_NUMSEG; CFUN_SUM_ADD; CFUN_LIM_ADD];
|miz}));;

let CFUN_SERIES_SUB = Miz3_inline.prove
 (`!f g l l' s innerspc. cfun_sums innerspc f l s /\ cfun_sums innerspc g l' s
   ==> cfun_sums innerspc (\n.f n - g n) (l-l') s`,
  ("@binding:Functionspaces/cfunspace.ml:2579:4:CFUN_SERIES_SUB:0", {miz|!(f:num->?1846145->real^2) g l l' s innerspc. (cfun_sums innerspc f l s /\ cfun_sums innerspc g l' s
==> cfun_sums innerspc (\n. f n - g n) (l - l') s) by SIMP_TAC [cfun_sums; FINITE_INTER_NUMSEG; CFUN_SUM_SUB; CFUN_LIM_SUB];
|miz}));;

let CFUN_SERIES_SMUL = Miz3_inline.prove
 (`!a f l s innerspc. cfun_sums innerspc f l s
   ==> cfun_sums innerspc (\n.a% (f n))  (a%l) s`,
  ("@binding:Functionspaces/cfunspace.ml:2584:4:CFUN_SERIES_SMUL:0", {miz|!a (f:num->?1846201->real^2) l s innerspc. (cfun_sums innerspc f l s ==> cfun_sums innerspc (\n. a % f n) (a % l) s) by SIMP_TAC [cfun_sums; FINITE_INTER_NUMSEG; CFUN_SUM_SMUL; CFUN_LIM_SMUL];
|miz}));;

let CFUN_SERIES_UNIQUE = Miz3_inline.prove
 (`!f l l' s s1 inprod. cfun_sums (s1,inprod) f l s /\ cfun_sums (s1,inprod) f l' s
                        ==> (l equv l') inprod`,
  ("@binding:Functionspaces/cfunspace.ml:2589:4:CFUN_SERIES_UNIQUE:0", {miz|!(f:num->?1846241->real^2) l l' s s1 inprod. (cfun_sums (s1,inprod) f l s /\ cfun_sums (s1,inprod) f l' s
==> (l equv l') inprod) by (REWRITE_TAC [cfun_sums] THEN MESON_TAC [TRIVIAL_LIMIT_SEQUENTIALLY; CFUN_LIM_UNIQUE]);
|miz}));;

let CFUN_INFSUM_UNIQUE = Miz3_inline.prove
 (`!f l s s1 inprod. cfun_sums (s1,inprod) f l s ==> (cfun_infsum (s1,inprod) s f equv l) inprod`,
  ("@binding:Functionspaces/cfunspace.ml:2595:4:CFUN_INFSUM_UNIQUE:0", {miz|!(f:num->?1846286->real^2) l s s1 inprod. (cfun_sums (s1,inprod) f l s
==> (cfun_infsum (s1,inprod) s f equv l) inprod) by MESON_TAC [CFUN_SERIES_UNIQUE; CFUN_SUMS_INFSUM; cfun_summable];
|miz}));;

let INFSUM_IN_SPC = Miz3_inline.prove
(`!spc inprod f l s. cfun_summable (spc,inprod) s f ==>
    (cfun_infsum (spc,inprod) s f) IN spc`,
        ("@binding:Functionspaces/cfunspace.ml:2599:4:INFSUM_IN_SPC:0", {miz|!(spc:(?1846329->real^2)->bool) inprod f (l:?1846319) s. (cfun_summable (spc,inprod) s f ==> cfun_infsum (spc,inprod) s f IN spc) by (REWRITE_TAC [cfun_summable; cfun_lim; cfun_infsum; cfun_sums] THEN MESON_TAC [CFUN_LIM_UNIQUE]);
|miz}));;

let CFUN_SERIES_0 = Miz3_inline.prove
 (`!s spc inprod. is_inner_space (spc,inprod) ==>
  cfun_sums (spc,inprod)  (\n. cfun_zero) (cfun_zero) s`,
  ("@binding:Functionspaces/cfunspace.ml:2605:4:CFUN_SERIES_0:0", {miz|!s (spc:(?1846378->real^2)->bool) inprod. (is_inner_space (spc,inprod)
==> cfun_sums (spc,inprod) (\n. cfun_zero) cfun_zero s) by IMP_REWRITE_TAC [cfun_sums; CFUN_SUM_0; CFUN_LIM_CONST; INNER_SPACE_ZERO];
|miz}));;

 let CFUN_SERIES_FINITE = Miz3_inline.prove
 (`!f s spc inprod. (!x. f x IN spc)  /\ is_inner_space (spc,inprod) /\
      FINITE s ==> cfun_sums (spc,inprod) f (cfun_sum s f) s`,
  ("@binding:Functionspaces/cfunspace.ml:2610:5:CFUN_SERIES_FINITE:0", {miz|!(f:num->?1846443->real^2) (s:num->bool) (spc:(?1846443->real^2)->bool) 
    (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2).
    (!(x:num).
         (f:num->?1846443->real^2) (x:num) IN
         (spc:(?1846443->real^2)->bool)) /\
    (is_inner_space:((?1846443->real^2)->bool)#((?1846443->real^2)->(?1846443->real^2)->real^2)->bool)
    ((spc:(?1846443->real^2)->bool),
     (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2)) /\
    (FINITE:(num->bool)->bool) (s:num->bool)
    ==> (cfun_sums:((?1846443->real^2)->bool)#((?1846443->real^2)->(?1846443->real^2)->real^2)->(num->?1846443->real^2)->(?1846443->real^2)->(num->bool)->bool)
        ((spc:(?1846443->real^2)->bool),
         (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2))
        (f:num->?1846443->real^2)
        ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
         (s:num->bool)
        (f:num->?1846443->real^2))
        (s:num->bool) [1]
proof
  !(spc:(?1846443->real^2)->bool) (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2) 
      (f:num->?1846443->real^2) (s:num->bool).
      (FINITE:(num->bool)->bool) (s:num->bool)
      ==> (is_inner_space:((?1846443->real^2)->bool)#((?1846443->real^2)->(?1846443->real^2)->real^2)->bool)
          ((spc:(?1846443->real^2)->bool),
           (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2))
      ==> (!(x:num).
               (f:num->?1846443->real^2) (x:num) IN
               (spc:(?1846443->real^2)->bool))
      ==> (cfun_sums:((?1846443->real^2)->bool)#((?1846443->real^2)->(?1846443->real^2)->real^2)->(num->?1846443->real^2)->(?1846443->real^2)->(num->bool)->bool)
          ((spc:(?1846443->real^2)->bool),
           (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2))
          (f:num->?1846443->real^2)
          ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
           (s:num->bool)
          (f:num->?1846443->real^2))
          (s:num->bool) [2]
  proof
    let spc be (?1846443->real^2)->bool;
    let inprod be (?1846443->real^2)->(?1846443->real^2)->real^2;
    let f be num->?1846443->real^2;
    let s be num->bool;
    assume (FINITE:(num->bool)->bool) (s:num->bool) [3];
    assume (is_inner_space:((?1846443->real^2)->bool)#((?1846443->real^2)->(?1846443->real^2)->real^2)->bool)
           ((spc:(?1846443->real^2)->bool),
            (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2)) [4];
    assume !(x:num).
               (f:num->?1846443->real^2) (x:num) IN
               (spc:(?1846443->real^2)->bool) [5];
    !(n:num).
    (!(x:num). (x:num) IN (s:num->bool) ==> (x:num) <= (n:num))
    ==> (cfun_sums:((?1846443->real^2)->bool)#((?1846443->real^2)->(?1846443->real^2)->real^2)->(num->?1846443->real^2)->(?1846443->real^2)->(num->bool)->bool)
    ((spc:(?1846443->real^2)->bool),
    (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2))
    (f:num->?1846443->real^2)
    ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
    (s:num->bool)
    (f:num->?1846443->real^2))
    (s:num->bool) [6]
    proof
      let n be num;
      (!(x:num). (x:num) IN (s:num->bool) ==> (x:num) <= (n:num))
      ==> (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> (?(N:num).
                        !(n:num).
                            (N:num) <= (n:num)
                            ==> (real_lt:real->real->bool)
                                ((cfun_dist:((?1846443->real^2)->(?1846443->real^2)->real^2)->(?1846443->real^2)->(?1846443->real^2)->real)
                                 (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2)
                                 ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                                  ((s:num->bool) INTER (0..(n:num)))
                                 (f:num->?1846443->real^2))
                                ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                                 (s:num->bool)
                                (f:num->?1846443->real^2)))
                                (e:real))) [7]
      proof
        assume !(x:num).
                   (x:num) IN (s:num->bool) ==> (x:num) <= (n:num) [8];
        !(e:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (e:real)
            ==> (?(N:num).
                     !(n:num).
                         (N:num) <= (n:num)
                         ==> (real_lt:real->real->bool)
                             ((cfun_dist:((?1846443->real^2)->(?1846443->real^2)->real^2)->(?1846443->real^2)->(?1846443->real^2)->real)
                              (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2)
                              ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                               ((s:num->bool) INTER (0..(n:num)))
                              (f:num->?1846443->real^2))
                             ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                              (s:num->bool)
                             (f:num->?1846443->real^2)))
                             (e:real)) [9]
        proof
          let e be real;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
          ==> (?(N:num).
                   !(n:num).
                       (N:num) <= (n:num)
                       ==> (real_lt:real->real->bool)
                           ((cfun_dist:((?1846443->real^2)->(?1846443->real^2)->real^2)->(?1846443->real^2)->(?1846443->real^2)->real)
                            (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2)
                            ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                             ((s:num->bool) INTER (0..(n:num)))
                            (f:num->?1846443->real^2))
                           ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                            (s:num->bool)
                           (f:num->?1846443->real^2)))
                           (e:real)) [10]
          proof
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e:real) [11];
            !(m:num).
                (n:num) <= (m:num)
                ==> (real_lt:real->real->bool)
                    ((cfun_dist:((?1846443->real^2)->(?1846443->real^2)->real^2)->(?1846443->real^2)->(?1846443->real^2)->real)
                     (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2)
                     ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                      ((s:num->bool) INTER (0..(m:num)))
                     (f:num->?1846443->real^2))
                    ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                     (s:num->bool)
                    (f:num->?1846443->real^2)))
                    (e:real) [12]
            proof
              let m be num;
              (n:num) <= (m:num)
              ==> (real_lt:real->real->bool)
                  ((cfun_dist:((?1846443->real^2)->(?1846443->real^2)->real^2)->(?1846443->real^2)->(?1846443->real^2)->real)
                   (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2)
                   ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                    ((s:num->bool) INTER (0..(m:num)))
                   (f:num->?1846443->real^2))
                  ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                   (s:num->bool)
                  (f:num->?1846443->real^2)))
                  (e:real) [13]
              proof
                assume (n:num) <= (m:num) [14];
                !(x:num).
                    ((x:num) IN (s:num->bool) /\ (x:num) <= (m:num)) =
                    ((x:num) IN (s:num->bool)) [15]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_TRANS; CFUN_DIST_REFL]),5,4,3,8,11,14;
                (s:num->bool) INTER (0..(m:num)) = (s:num->bool) [16]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INTER; IN_NUMSEG; LE_0]),5,4,3,8,11,14,15;
                (real_lt:real->real->bool)
                ((cfun_dist:((?1846443->real^2)->(?1846443->real^2)->real^2)->(?1846443->real^2)->(?1846443->real^2)->real)
                 (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2)
                 ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                  (s:num->bool)
                 (f:num->?1846443->real^2))
                ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                 (s:num->bool)
                (f:num->?1846443->real^2)))
                (e:real) [17]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_TRANS; CFUN_DIST_REFL]),5,4,3,8,11,14;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "s INTER (0..m) = s") (fun th -> ASM_SIMP_TAC [th])),5,4,3,8,11,14,16,17;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,8,11,13;
            !(n':num).
                (n:num) <= (n':num)
                ==> (real_lt:real->real->bool)
                    ((cfun_dist:((?1846443->real^2)->(?1846443->real^2)->real^2)->(?1846443->real^2)->(?1846443->real^2)->real)
                     (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2)
                     ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                      ((s:num->bool) INTER (0..(n':num)))
                     (f:num->?1846443->real^2))
                    ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                     (s:num->bool)
                    (f:num->?1846443->real^2)))
                    (e:real) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num")),5,4,3,8,11,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),5,4,3,8,11,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,8,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "e:real")),5,4,3,8,9;
      (!(x:num). (x:num) IN (s:num->bool) ==> (x:num) <= (n:num))
      ==> (cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
          (s:num->bool)
          (f:num->?1846443->real^2) IN
          (spc:(?1846443->real^2)->bool) /\
          (!(x:num).
               (cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
               ((s:num->bool) INTER (0..(x:num)))
               (f:num->?1846443->real^2) IN
               (spc:(?1846443->real^2)->bool)) /\
          (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> (?(N:num).
                        !(n:num).
                            (N:num) <= (n:num)
                            ==> (real_lt:real->real->bool)
                                ((cfun_dist:((?1846443->real^2)->(?1846443->real^2)->real^2)->(?1846443->real^2)->(?1846443->real^2)->real)
                                 (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2)
                                 ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                                  ((s:num->bool) INTER (0..(n:num)))
                                 (f:num->?1846443->real^2))
                                ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
                                 (s:num->bool)
                                (f:num->?1846443->real^2)))
                                (e:real))) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (IMP_REWRITE_TAC
  [CFUN_SUM_IN_SPC; FINITE_INTER_NUMSEG; INNER_SPACE_IS_SUBSPACE]),5,4,3,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [cfun_sums; CFUN_LIM_SEQUENTIALLY]),5,4,3,19;
    !(a:num).
    (!(x:num). (x:num) IN (s:num->bool) ==> (x:num) <= (a:num))
    ==> (cfun_sums:((?1846443->real^2)->bool)#((?1846443->real^2)->(?1846443->real^2)->real^2)->(num->?1846443->real^2)->(?1846443->real^2)->(num->bool)->bool)
    ((spc:(?1846443->real^2)->bool),
    (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2))
    (f:num->?1846443->real^2)
    ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
    (s:num->bool)
    (f:num->?1846443->real^2))
    (s:num->bool) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),5,4,3,6;
    (FINITE:(num->bool)->bool) (s:num->bool)
    ==> (cfun_sums:((?1846443->real^2)->bool)#((?1846443->real^2)->(?1846443->real^2)->real^2)->(num->?1846443->real^2)->(?1846443->real^2)->(num->bool)->bool)
    ((spc:(?1846443->real^2)->bool),
    (inprod:(?1846443->real^2)->(?1846443->real^2)->real^2))
    (f:num->?1846443->real^2)
    ((cfun_sum:(num->bool)->(num->?1846443->real^2)->?1846443->real^2)
    (s:num->bool)
    (f:num->?1846443->real^2))
    (s:num->bool) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [num_FINITE; LEFT_IMP_EXISTS_THM]),5,4,3,20;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM (fun thm -> then_ (MP_TAC thm) (ASSUME_TAC thm))),5,4,3,21;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CFUN_SERIES_SLINEAR = Miz3_inline.prove
 (`!f h l s s1 s2 inprod. cfun_sums (s2,inprod) f l s /\
     is_unbounded_linear_cop s1 h  /\ is_bounded1 (s2,inprod) h /\
         (!x. x IN s1 ==> x IN s2 /\ h x IN s2) /\
         (!n. f n IN s1) /\ l IN s1
       ==> cfun_sums (s2,inprod) (\n. h(f n)) (h l) s `,
           ("@binding:Functionspaces/cfunspace.ml:2625:4:CFUN_SERIES_SLINEAR:0", {miz|!(f:num->?1846491->real^2) h l s s1 s2 inprod. (cfun_sums (s2,inprod) f l s /\
is_unbounded_linear_cop s1 h /\
is_bounded1 (s2,inprod) h /\
(forall x. x IN s1 ==> x IN s2 /\ h x IN s2) /\
(forall n. f n IN s1) /\
l IN s1
==> cfun_sums (s2,inprod) (\n. h (f n)) (h l) s)
proof
  forall f h l s s1 (s2 :(?1846491->real^2)->bool) inprod.
      cfun_lim1 ((s2 :(?1846491->real^2)->bool),inprod)
      (\n. cfun_sum (s INTER (0..n)) f)
      l
      sequentially /\
      is_unbounded_linear_cop s1 h /\
      is_bounded1 ((s2 :(?1846491->real^2)->bool),inprod) h /\
      (forall x.
           x IN s1
           ==> x IN (s2 :(?1846491->real^2)->bool) /\
               h x IN (s2 :(?1846491->real^2)->bool)) /\
      (forall n. f n IN s1) /\
      l IN s1
      ==> cfun_lim1 ((s2 :(?1846491->real^2)->bool),inprod)
          (\n. cfun_sum (s INTER (0..n)) (\n. h (f n)))
          (h l)
          sequentially [sufficient]
  proof
    let f be num->?1846491->real^2;
    let h be (?1846491->real^2)->?1846491->real^2;
    let l be ?1846491->real^2;
    let s be num->bool;
    let s1 s2 be (?1846491->real^2)->bool;
    let inprod be (?1846491->real^2)->(?1846491->real^2)->real^2;
    assume cfun_lim1 (s2,inprod) (\n. cfun_sum (s INTER (0..n)) f) l sequentially /\
    is_unbounded_linear_cop s1 h /\
    is_bounded1 (s2,inprod) h /\
    (forall x. x IN s1 ==> x IN s2 /\ h x IN s2) /\
    (forall n. f n IN s1) /\
    l IN s1 [hyp];
    cfun_lim1 (s2,inprod) (\n. cfun_sum (s INTER (0..n)) f) l sequentially [part] by MESON_TAC, hyp;
    is_unbounded_linear_cop s1 h [part2] by MESON_TAC, hyp;
    is_bounded1 (s2,inprod) h [part3] by MESON_TAC, hyp;
    forall x. x IN s1 ==> x IN s2 /\ h x IN s2 [part4] by MESON_TAC, hyp;
    forall n. f n IN s1 [part5] by MESON_TAC, hyp;
    l IN s1 [part6] by MESON_TAC, hyp;
    forall n.
        cfun_sum (s INTER (0..n)) (\x. h (f x)) =
        h (cfun_sum (s INTER (0..n)) f) [fact]
    proof
      is_cfun_subspace s1 /\ is_set_linear_cop s1 h [sufficient4] by ASM_MESON_TAC
        [ULINCOP_SUBSPACE; ULINCOP_ADD; ULINCOP_SMUL; is_set_linear_cop], part, part2, part3, part4, part5, part6;
    qed by IMP_REWRITE_TAC
      [FINITE_INTER;
      FINITE_NUMSEG;
      GSYM (REWRITE_RULE [o_DEF] SLINEAR_CFUN_SUM_IMP)], part, part2, part3, part4, part5, part6, sufficient4;
    exists s1.
        cfun_lim1 (s2,inprod) (\n. cfun_sum (s INTER (0..n)) f) l
        sequentially /\
        is_unbounded_linear_cop s1 h /\
        (forall n. n IN s1 ==> n IN s2 /\ h n IN s2) /\
        (forall n. cfun_sum (s INTER (0..n)) f IN s1) /\
        l IN s1 /\
        is_bounded1 (s2,inprod) h [sufficient3] by (Pa.EXISTS_TAC "s1" THEN ASM_MESON_TAC
      [CFUN_SUM_IN_SPC; ULINCOP_SUBSPACE; FINITE_INTER; FINITE_NUMSEG]), part, part2, part3, part4, part5, part6, fact;
    cfun_lim1 (s2,inprod) (\n. h (cfun_sum (s INTER (0..n)) f)) (h l)
    sequentially [sufficient2] by MATCH_MP_TAC CFUN_LIM_ULINEAR, sufficient3;
  qed by ASM_SIMP_TAC [cfun_sums], part, part2, part3, part4, part5, part6, fact, sufficient2;
qed by REWRITE_TAC [cfun_sums], sufficient;
|miz}));;

let CFUN_INFSUM_0 = Miz3_inline.prove
 (`!spc inprod s. is_inner_space (spc,inprod) ==>
    (cfun_infsum (spc,inprod) s (\i. cfun_zero) equv cfun_zero) inprod`,
 ("@binding:Functionspaces/cfunspace.ml:2644:4:CFUN_INFSUM_0:0", {miz|!(spc:(?1846616->real^2)->bool) inprod s. (is_inner_space (spc,inprod)
==> (cfun_infsum (spc,inprod) s (\i. cfun_zero) equv cfun_zero) inprod)
proof
  let spc be (?1846616->real^2)->bool;
  let inprod be (?1846616->real^2)->(?1846616->real^2)->real^2;
  let s be num->bool;
  assume is_inner_space (spc,inprod) [hyp];
  cfun_sums (spc,inprod) (\i. cfun_zero) cfun_zero s [sufficient] by ASM_SIMP_TAC [CFUN_SERIES_0], hyp;
qed by MATCH_MP_TAC CFUN_INFSUM_UNIQUE, sufficient;
|miz}));;


let CFUN_INFSUM_SLINEAR = Miz3_inline.prove
 (`!f h l s s1 s2 inprod. cfun_summable (s2,inprod) s f /\
   is_unbounded_linear_cop s1 h  /\ is_bounded1 (s2,inprod) h /\
   (!x. x IN s1 ==> x IN s2 /\ h x IN s2) /\
     (!n. f n IN s1) /\  (cfun_infsum (s2,inprod) s f) IN s1
           ==> (cfun_infsum (s2,inprod) s (\n. h(f n)) equv
                       h (cfun_infsum (s2,inprod) s f)) inprod`,
        ("@binding:Functionspaces/cfunspace.ml:2651:4:CFUN_INFSUM_SLINEAR:0", {miz|!(f:num->?1846734->real^2) h (l:?1846629) s s1 s2 inprod. (cfun_summable (s2,inprod) s f /\
is_unbounded_linear_cop s1 h /\
is_bounded1 (s2,inprod) h /\
(forall x. x IN s1 ==> x IN s2 /\ h x IN s2) /\
(forall n. f n IN s1) /\
cfun_infsum (s2,inprod) s f IN s1
==> (cfun_infsum (s2,inprod) s (\n. h (f n)) equv
     h (cfun_infsum (s2,inprod) s f))
    inprod)
proof
  let f be num->?1846734->real^2;
  let h be (?1846734->real^2)->?1846734->real^2;
  let l be ?1846629;
  let s be num->bool;
  let s1 s2 be (?1846734->real^2)->bool;
  let inprod be (?1846734->real^2)->(?1846734->real^2)->real^2;
  assume cfun_summable (s2,inprod) s f /\
  is_unbounded_linear_cop s1 h /\
  is_bounded1 (s2,inprod) h /\
  (forall x. x IN s1 ==> x IN s2 /\ h x IN s2) /\
  (forall n. f n IN s1) /\
  cfun_infsum (s2,inprod) s f IN s1 [hyp];
  exists s1.
      cfun_sums (s2,inprod) f (cfun_infsum (s2,inprod) s f) s /\
      is_unbounded_linear_cop s1 h /\
      is_bounded1 (s2,inprod) h /\
      (forall x. x IN s1 ==> x IN s2 /\ h x IN s2) /\
      (forall n. f n IN s1) /\
      cfun_infsum (s2,inprod) s f IN s1 [sufficient2] by (Pa.EXISTS_TAC "s1" THEN ASM_SIMP_TAC [CFUN_SUMS_INFSUM]), hyp;
  cfun_sums (s2,inprod) (\n. h (f n)) (h (cfun_infsum (s2,inprod) s f)) s [sufficient] by MATCH_MP_TAC CFUN_SERIES_SLINEAR, sufficient2;
qed by MATCH_MP_TAC CFUN_INFSUM_UNIQUE, sufficient;
|miz}));;

 let CFUN_INFSUM_SMUL = Miz3_inline.prove
 (`!a f s s1 inprod. cfun_summable (s1,inprod) s f
   ==>  (cfun_infsum (s1,inprod) s (\n.a% (f n)) equv a % (cfun_infsum (s1,inprod) s f)) inprod`,
  ("@binding:Functionspaces/cfunspace.ml:2662:5:CFUN_INFSUM_SMUL:0", {miz|!a (f:num->?1846807->real^2) s s1 inprod. (cfun_summable (s1,inprod) s f
==> (cfun_infsum (s1,inprod) s (\n. a % f n) equv
     a % cfun_infsum (s1,inprod) s f)
    inprod)
proof
  let a be real^2;
  let f be num->?1846807->real^2;
  let s be num->bool;
  let s1 be (?1846807->real^2)->bool;
  let inprod be (?1846807->real^2)->(?1846807->real^2)->real^2;
  assume cfun_summable (s1,inprod) s f [hyp];
  cfun_sums (s1,inprod) f (cfun_infsum (s1,inprod) s f) s [sufficient2] by ASM_REWRITE_TAC [CFUN_SUMS_INFSUM], hyp;
  cfun_sums (s1,inprod) (\n. a % f n) (a % cfun_infsum (s1,inprod) s f) s [sufficient] by MATCH_MP_TAC CFUN_SERIES_SMUL, sufficient2;
qed by MATCH_MP_TAC CFUN_INFSUM_UNIQUE, sufficient;
|miz}));;

let CFUN_SERIES_RESTRICT = Miz3_inline.prove
 (`!f k l innerspc.
        cfun_sums innerspc (\n. if n IN k then f(n) else cfun_zero)  l (:num)
                        <=> cfun_sums innerspc f  l k`,
  ("@binding:Functionspaces/cfunspace.ml:2668:4:CFUN_SERIES_RESTRICT:0", {miz|!(f:num->?1846886->real^2) k l innerspc. (cfun_sums innerspc (\n. if n IN k then f n else cfun_zero) l (:num) <=>
cfun_sums innerspc f l k)
proof
  let f be num->?1846886->real^2;
  let k be num->bool;
  let l be ?1846886->real^2;
  let innerspc be ((?1846886->real^2)->bool)#((?1846886->real^2)->(?1846886->real^2)->real^2);
  forall x.
      cfun_sum (0..x) (\n. if n IN k then f n else cfun_zero) =
      cfun_sum (k INTER (0..x)) f [sufficient6]
  proof
    let x be num;
    cfun_sum (0..x) (\n. if n IN k then f n else cfun_zero) =
    cfun_sum (k INTER (0..x)) (\n. if n IN k then f n else cfun_zero) /\
    cfun_sum (k INTER (0..x)) (\n. if n IN k then f n else cfun_zero) =
    cfun_sum (k INTER (0..x)) f [sufficient7]
    proof
      thus cfun_sum (0..x) (\n. if n IN k then f n else cfun_zero) =
      cfun_sum (k INTER (0..x)) (\n. if n IN k then f n else cfun_zero)
      proof
        k INTER (0..x) SUBSET 0..x /\
        (forall x'.
             x' IN 0..x /\ ~(x' IN k INTER (0..x))
             ==> (\n. if n IN k then f n else cfun_zero) x' = cfun_zero) [sufficient9] by SET_TAC [];
      qed by MATCH_MP_TAC CFUN_SUM_SUPERSET, sufficient9;
      thus cfun_sum (k INTER (0..x)) (\n. if n IN k then f n else cfun_zero) =
      cfun_sum (k INTER (0..x)) f
      proof
        forall x'.
            x' IN k INTER (0..x)
            ==> (\n. if n IN k then f n else cfun_zero) x' = f x' [sufficient8] by SIMP_TAC [IN_INTER];
      qed by MATCH_MP_TAC CFUN_SUM_EQ, sufficient8;
    end;
  qed by MATCH_MP_TAC
    (MESON []
       `
    cfun_sum s f = cfun_sum t f /\ cfun_sum t f = cfun_sum t g
                          ==> cfun_sum s f = cfun_sum t g`), sufficient7;
  forall x.
      (\n.
           cfun_sum ((:num) INTER (0..n))
           (\n. if n IN k then f n else cfun_zero))
      x =
      (\n. cfun_sum (k INTER (0..n)) f) x [sufficient5] by REWRITE_TAC [INTER_UNIV], sufficient6;
  (\n.
       cfun_sum ((:num) INTER (0..n))
       (\n. if n IN k then f n else cfun_zero)) =
  (\n. cfun_sum (k INTER (0..n)) f) [sufficient4] by ONCE_REWRITE_TAC [FUN_EQ_THM], sufficient5;
  cfun_lim1 innerspc
  (\n.
       cfun_sum ((:num) INTER (0..n))
       (\n. if n IN k then f n else cfun_zero)) =
  cfun_lim1 innerspc (\n. cfun_sum (k INTER (0..n)) f) [sufficient3] by AP_TERM_TAC, sufficient4;
  cfun_lim1 innerspc
  (\n.
       cfun_sum ((:num) INTER (0..n))
       (\n. if n IN k then f n else cfun_zero))
  l =
  cfun_lim1 innerspc (\n. cfun_sum (k INTER (0..n)) f) l [sufficient2] by AP_THM_TAC, sufficient3;
  cfun_lim1 innerspc
  (\n.
       cfun_sum ((:num) INTER (0..n))
       (\n. if n IN k then f n else cfun_zero))
  l
  sequentially <=>
  cfun_lim1 innerspc (\n. cfun_sum (k INTER (0..n)) f) l sequentially [sufficient] by AP_THM_TAC, sufficient2;
qed by REWRITE_TAC [cfun_sums], sufficient;
|miz}));;

let CFUN_SUMS_FINITE_DIFF = Miz3_inline.prove
 (`!f l s t spc inpord.
        t SUBSET s /\ FINITE t /\ (!x. f x IN spc) /\
                cfun_sums (spc,inpord) f l s
        ==> cfun_sums (spc,inpord) f (l - cfun_sum t f)  (s DIFF t)`,
  ("@binding:Functionspaces/cfunspace.ml:2683:4:CFUN_SUMS_FINITE_DIFF:0", {miz|!(f:num->?1846994->real^2) l s t spc inpord. (t SUBSET s /\
FINITE t /\
(forall x. f x IN spc) /\
cfun_sums (spc,inpord) f l s
==> cfun_sums (spc,inpord) f (l - cfun_sum t f) (s DIFF t)) by exec_tactic "let lem =\n  MESON [] `(P /\\ Q /\\ E ==> C)<=> (E ==> P ==> Q ==>C)` in\nthen_\n  (then_\n     (then_\n        (then_\n           (then_\n              (then_\n                 (then_\n                    (then_\n                       (then_\n                          (then_\n                             (then_\n                                (then_\n                                   (then_\n                                      (then_\n                                         (then_\n                                            (then_\n                                               (then_\n                                                  (then_ (REPEAT STRIP_TAC)\n                                                     (FIRST_ASSUM\n                                                        ((o) ASSUME_TAC\n                                                           (MATCH_MP\n                                                              CFUN_SUMS_INNER_SPACE))))\n                                                  (ASSUME_TAC\n                                                     (REWRITE_RULE [lem]\n                                                        CFUN_SERIES_FINITE)))\n                                               (REPEAT\n                                                  (FIRST_X_ASSUM\n                                                     (fun thm1 ->\n                                                        POP_ASSUM\n                                                          (fun thm2 ->\n                                                             ASSUME_TAC\n                                                               (MATCH_MP thm2\n                                                                  thm1))))))\n                                            (POP_ASSUM MP_TAC))\n                                         (POP_ASSUM MP_TAC))\n                                      (ONCE_REWRITE_TAC\n                                         [GSYM CFUN_SERIES_RESTRICT]))\n                                   (REWRITE_TAC [IMP_IMP]))\n                                (DISCH_THEN\n                                   ((o) MP_TAC (MATCH_MP CFUN_SERIES_SUB))))\n                             (MATCH_MP_TAC EQ_IMP)) AP_THM_TAC) AP_THM_TAC)\n                    AP_TERM_TAC) (REWRITE_TAC [FUN_EQ_THM]))\n              (X_GEN_TAC `x:num`)) (REWRITE_TAC [IN_DIFF]))\n        (FIRST_ASSUM\n           ((o) ((o) MP_TAC (SPEC `x:num`))\n              (GEN_REWRITE_RULE I [SUBSET]))))\n     (MAP_EVERY ASM_CASES_TAC\n        [`(x:num) IN s`; `(x:num) IN t`]))\n  (ASM_REWRITE_TAC [CFUN_SUB_REFL; CFUN_SUB_RID])";
|miz}));;

let CFUN_SUMS_OFFSET = Miz3_inline.prove
 (`!f l m n s inprod.
      cfun_sums (s,inprod) f l (from m) /\ (!x. f x IN s) /\ m < n
        ==> cfun_sums (s,inprod) f (l - cfun_sum (m..(n-1)) f) (from n)`,
  ("@binding:Functionspaces/cfunspace.ml:2703:4:CFUN_SUMS_OFFSET:0", {miz|!f l m n s inprod. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((((cfun_sums :((?1847100->real^2)->bool)#((?1847100->real^2)->(?1847100->real^2)->real^2)->(num->?1847100->real^2)->(?1847100->real^2)->(num->bool)->bool)
        ((((,) :((?1847100->real^2)->bool)->((?1847100->real^2)->(?1847100->real^2)->real^2)->((?1847100->real^2)->bool)#((?1847100->real^2)->(?1847100->real^2)->real^2))
          (s :(?1847100->real^2)->bool))
         (inprod :(?1847100->real^2)->(?1847100->real^2)->real^2)))
       (f :num->?1847100->real^2)) (l :?1847100->real^2))
     ((from :num->num->bool) (m :num))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(x :num).
       ((((IN) :(?1847100->real^2)->((?1847100->real^2)->bool)->bool)
         ((f :num->?1847100->real^2) (x :num)))
        (s :(?1847100->real^2)->bool)))))
    ((((<) :num->num->bool) (m :num)) (n :num)))))
 (((((cfun_sums :((?1847100->real^2)->bool)#((?1847100->real^2)->(?1847100->real^2)->real^2)->(num->?1847100->real^2)->(?1847100->real^2)->(num->bool)->bool)
     ((((,) :((?1847100->real^2)->bool)->((?1847100->real^2)->(?1847100->real^2)->real^2)->((?1847100->real^2)->bool)#((?1847100->real^2)->(?1847100->real^2)->real^2))
       (s :(?1847100->real^2)->bool))
      (inprod :(?1847100->real^2)->(?1847100->real^2)->real^2)))
    (f :num->?1847100->real^2))
   (((cfun_sub :(?1847100->real^2)->(?1847100->real^2)->?1847100->real^2)
     (l :?1847100->real^2))
    (((cfun_sum :(num->bool)->(num->?1847100->real^2)->?1847100->real^2)
      ((((..) :num->num->num->bool) (m :num))
       ((((-) :num->num->num) (n :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     (f :num->?1847100->real^2)))) ((from :num->num->bool) (n :num)))))
proof
  let f be num->?1847100->real^2;
  let l be ?1847100->real^2;
  let m n be num;
  let s be (?1847100->real^2)->bool;
  let inprod be (?1847100->real^2)->(?1847100->real^2)->real^2;
  assume ((((/\) :bool->bool->bool)
    (((((cfun_sums :((?1847100->real^2)->bool)#((?1847100->real^2)->(?1847100->real^2)->real^2)->(num->?1847100->real^2)->(?1847100->real^2)->(num->bool)->bool)
        ((((,) :((?1847100->real^2)->bool)->((?1847100->real^2)->(?1847100->real^2)->real^2)->((?1847100->real^2)->bool)#((?1847100->real^2)->(?1847100->real^2)->real^2))
          (s :(?1847100->real^2)->bool))
         (inprod :(?1847100->real^2)->(?1847100->real^2)->real^2)))
       (f :num->?1847100->real^2)) (l :?1847100->real^2))
     ((from :num->num->bool) (m :num))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(x :num).
       ((((IN) :(?1847100->real^2)->((?1847100->real^2)->bool)->bool)
         ((f :num->?1847100->real^2) (x :num)))
        (s :(?1847100->real^2)->bool)))))
    ((((<) :num->num->bool) (m :num)) (n :num)))) [hyp];
  ((((=) :(num->bool)->(num->bool)->bool)
    ((from :num->num->bool) (n :num)))
   ((((DIFF) :(num->bool)->(num->bool)->num->bool)
     ((from :num->num->bool) (m :num)))
    ((((..) :num->num->num->bool) (m :num))
     ((((-) :num->num->num) (n :num))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [first] by (REWRITE_TAC [EXTENSION; IN_FROM; IN_DIFF; IN_NUMSEG] THEN ASM_ARITH_TAC), hyp;
  (((((cfun_sums :((?1847100->real^2)->bool)#((?1847100->real^2)->(?1847100->real^2)->real^2)->(num->?1847100->real^2)->(?1847100->real^2)->(num->bool)->bool)
      ((((,) :((?1847100->real^2)->bool)->((?1847100->real^2)->(?1847100->real^2)->real^2)->((?1847100->real^2)->bool)#((?1847100->real^2)->(?1847100->real^2)->real^2))
        (s :(?1847100->real^2)->bool))
       (inprod :(?1847100->real^2)->(?1847100->real^2)->real^2)))
     (f :num->?1847100->real^2))
    (((cfun_sub :(?1847100->real^2)->(?1847100->real^2)->?1847100->real^2)
      (l :?1847100->real^2))
     (((cfun_sum :(num->bool)->(num->?1847100->real^2)->?1847100->real^2)
       ((((..) :num->num->num->bool) (m :num))
        ((((-) :num->num->num) (n :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      (f :num->?1847100->real^2))))
   ((((DIFF) :(num->bool)->(num->bool)->num->bool)
     ((from :num->num->bool) (m :num)))
    ((((..) :num->num->num->bool) (m :num))
     ((((-) :num->num->num) (n :num))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [second]
  proof
    ((((/\) :bool->bool->bool)
      ((((SUBSET) :(num->bool)->(num->bool)->bool)
        ((((..) :num->num->num->bool) (m :num))
         ((((-) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((from :num->num->bool) (m :num))))
     ((((/\) :bool->bool->bool)
       ((FINITE :(num->bool)->bool)
        ((((..) :num->num->num->bool) (m :num))
         ((((-) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(x :num).
          ((((IN) :(?1847100->real^2)->((?1847100->real^2)->bool)->bool)
            ((f :num->?1847100->real^2) (x :num)))
           (s :(?1847100->real^2)->bool)))))
       (((((cfun_sums :((?1847100->real^2)->bool)#((?1847100->real^2)->(?1847100->real^2)->real^2)->(num->?1847100->real^2)->(?1847100->real^2)->(num->bool)->bool)
           ((((,) :((?1847100->real^2)->bool)->((?1847100->real^2)->(?1847100->real^2)->real^2)->((?1847100->real^2)->bool)#((?1847100->real^2)->(?1847100->real^2)->real^2))
             (s :(?1847100->real^2)->bool))
            (inprod :(?1847100->real^2)->(?1847100->real^2)->real^2)))
          (f :num->?1847100->real^2)) (l :?1847100->real^2))
        ((from :num->num->bool) (m :num)))))) [sufficient] by (ASM_REWRITE_TAC [FINITE_NUMSEG] THEN SIMP_TAC [SUBSET; IN_FROM; IN_NUMSEG]), hyp;
  qed by MATCH_MP_TAC CFUN_SUMS_FINITE_DIFF, sufficient;
qed by SUBGOAL_THEN (parse_term "from n = from m DIFF (m..(n-1))") SUBST1_TAC, hyp, first, second;
|miz}));;

let CFUN_SUMMABLE_OFFSET = Miz3_inline.prove
 (`!f s inprod n. cfun_summable (s,inprod) (from m)  f  /\ (!x. f x IN s)
                /\ m < n ==> cfun_summable (s,inprod) (from n)  f`,
   ("@binding:Functionspaces/cfunspace.ml:2713:4:CFUN_SUMMABLE_OFFSET:0", {miz|parameter m be num;
!f s inprod n. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    ((((cfun_summable :((?1847140->real^2)->bool)#((?1847140->real^2)->(?1847140->real^2)->real^2)->(num->bool)->(num->?1847140->real^2)->bool)
       ((((,) :((?1847140->real^2)->bool)->((?1847140->real^2)->(?1847140->real^2)->real^2)->((?1847140->real^2)->bool)#((?1847140->real^2)->(?1847140->real^2)->real^2))
         (s :(?1847140->real^2)->bool))
        (inprod :(?1847140->real^2)->(?1847140->real^2)->real^2)))
      ((from :num->num->bool) (m :num))) (f :num->?1847140->real^2)))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(x :num).
       ((((IN) :(?1847140->real^2)->((?1847140->real^2)->bool)->bool)
         ((f :num->?1847140->real^2) (x :num)))
        (s :(?1847140->real^2)->bool)))))
    ((((<) :num->num->bool) (m :num)) (n :num)))))
 ((((cfun_summable :((?1847140->real^2)->bool)#((?1847140->real^2)->(?1847140->real^2)->real^2)->(num->bool)->(num->?1847140->real^2)->bool)
    ((((,) :((?1847140->real^2)->bool)->((?1847140->real^2)->(?1847140->real^2)->real^2)->((?1847140->real^2)->bool)#((?1847140->real^2)->(?1847140->real^2)->real^2))
      (s :(?1847140->real^2)->bool))
     (inprod :(?1847140->real^2)->(?1847140->real^2)->real^2)))
   ((from :num->num->bool) (n :num))) (f :num->?1847140->real^2)))) by MESON_TAC [cfun_summable; CFUN_SUMS_OFFSET];
|miz}));;

let CFUN_INFSUM_OFFSET = Miz3_inline.prove
(`!f s inprod n m. cfun_summable (s,inprod) (from m) f
   /\ (!x. f x IN s) /\ m < n ==>
 (cfun_infsum (s,inprod) (from n) f equv
   ( cfun_infsum (s,inprod) (from m) f - cfun_sum (m..n-1) f))inprod`,
 ("@binding:Functionspaces/cfunspace.ml:2718:4:CFUN_INFSUM_OFFSET:0", {miz|!f s inprod n m. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    ((((cfun_summable :((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2)->(num->bool)->(num->?1847251->real^2)->bool)
       ((((,) :((?1847251->real^2)->bool)->((?1847251->real^2)->(?1847251->real^2)->real^2)->((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2))
         (s :(?1847251->real^2)->bool))
        (inprod :(?1847251->real^2)->(?1847251->real^2)->real^2)))
      ((from :num->num->bool) (m :num))) (f :num->?1847251->real^2)))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(x :num).
       ((((IN) :(?1847251->real^2)->((?1847251->real^2)->bool)->bool)
         ((f :num->?1847251->real^2) (x :num)))
        (s :(?1847251->real^2)->bool)))))
    ((((<) :num->num->bool) (m :num)) (n :num)))))
 (((((equv) :(?1847251->real^2)->(?1847251->real^2)->((?1847251->real^2)->(?1847251->real^2)->real^2)->bool)
    ((((cfun_infsum :((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2)->(num->bool)->(num->?1847251->real^2)->?1847251->real^2)
       ((((,) :((?1847251->real^2)->bool)->((?1847251->real^2)->(?1847251->real^2)->real^2)->((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2))
         (s :(?1847251->real^2)->bool))
        (inprod :(?1847251->real^2)->(?1847251->real^2)->real^2)))
      ((from :num->num->bool) (n :num))) (f :num->?1847251->real^2)))
   (((cfun_sub :(?1847251->real^2)->(?1847251->real^2)->?1847251->real^2)
     ((((cfun_infsum :((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2)->(num->bool)->(num->?1847251->real^2)->?1847251->real^2)
        ((((,) :((?1847251->real^2)->bool)->((?1847251->real^2)->(?1847251->real^2)->real^2)->((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2))
          (s :(?1847251->real^2)->bool))
         (inprod :(?1847251->real^2)->(?1847251->real^2)->real^2)))
       ((from :num->num->bool) (m :num))) (f :num->?1847251->real^2)))
    (((cfun_sum :(num->bool)->(num->?1847251->real^2)->?1847251->real^2)
      ((((..) :num->num->num->bool) (m :num))
       ((((-) :num->num->num) (n :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     (f :num->?1847251->real^2))))
  (inprod :(?1847251->real^2)->(?1847251->real^2)->real^2))))
proof
  let f be num->?1847251->real^2;
  let s be (?1847251->real^2)->bool;
  let inprod be (?1847251->real^2)->(?1847251->real^2)->real^2;
  let n m be num;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      (((((cfun_sums :((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2)->(num->?1847251->real^2)->(?1847251->real^2)->(num->bool)->bool)
          ((((,) :((?1847251->real^2)->bool)->((?1847251->real^2)->(?1847251->real^2)->real^2)->((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2))
            (s :(?1847251->real^2)->bool))
           (inprod :(?1847251->real^2)->(?1847251->real^2)->real^2)))
         (f :num->?1847251->real^2))
        ((((cfun_infsum :((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2)->(num->bool)->(num->?1847251->real^2)->?1847251->real^2)
           ((((,) :((?1847251->real^2)->bool)->((?1847251->real^2)->(?1847251->real^2)->real^2)->((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2))
             (s :(?1847251->real^2)->bool))
            (inprod :(?1847251->real^2)->(?1847251->real^2)->real^2)))
          ((from :num->num->bool) (m :num))) (f :num->?1847251->real^2)))
       ((from :num->num->bool) (m :num))))
     ((((/\) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(x :num).
         ((((IN) :(?1847251->real^2)->((?1847251->real^2)->bool)->bool)
           ((f :num->?1847251->real^2) (x :num)))
          (s :(?1847251->real^2)->bool)))))
      ((((<) :num->num->bool) (m :num)) (n :num)))))
   (((((equv) :(?1847251->real^2)->(?1847251->real^2)->((?1847251->real^2)->(?1847251->real^2)->real^2)->bool)
      ((((cfun_infsum :((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2)->(num->bool)->(num->?1847251->real^2)->?1847251->real^2)
         ((((,) :((?1847251->real^2)->bool)->((?1847251->real^2)->(?1847251->real^2)->real^2)->((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2))
           (s :(?1847251->real^2)->bool))
          (inprod :(?1847251->real^2)->(?1847251->real^2)->real^2)))
        ((from :num->num->bool) (n :num))) (f :num->?1847251->real^2)))
     (((cfun_sub :(?1847251->real^2)->(?1847251->real^2)->?1847251->real^2)
       ((((cfun_infsum :((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2)->(num->bool)->(num->?1847251->real^2)->?1847251->real^2)
          ((((,) :((?1847251->real^2)->bool)->((?1847251->real^2)->(?1847251->real^2)->real^2)->((?1847251->real^2)->bool)#((?1847251->real^2)->(?1847251->real^2)->real^2))
            (s :(?1847251->real^2)->bool))
           (inprod :(?1847251->real^2)->(?1847251->real^2)->real^2)))
         ((from :num->num->bool) (m :num))) (f :num->?1847251->real^2)))
      (((cfun_sum :(num->bool)->(num->?1847251->real^2)->?1847251->real^2)
        ((((..) :num->num->num->bool) (m :num))
         ((((-) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       (f :num->?1847251->real^2))))
    (inprod :(?1847251->real^2)->(?1847251->real^2)->real^2))) [sufficient] by (DISCH_THEN ((o) MP_TAC (MATCH_MP CFUN_SUMS_OFFSET)) THEN MESON_TAC [CFUN_INFSUM_UNIQUE]);
qed by REWRITE_TAC [GSYM CFUN_SUMS_INFSUM], sufficient;
|miz}));;

let CFUN_SUMS_REINDEX = Miz3_inline.prove
 (`!f innerspc n l k. cfun_sums innerspc (\x. f(x+k)) l (from n) <=>
     cfun_sums innerspc f l (from (n+k))`,
  ("@binding:Functionspaces/cfunspace.ml:2727:4:CFUN_SUMS_REINDEX:0", {miz|!f innerspc n l k. (((((=) :bool->bool->bool)
  (((((cfun_sums :((?1847407->real^2)->bool)#((?1847407->real^2)->(?1847407->real^2)->real^2)->(num->?1847407->real^2)->(?1847407->real^2)->(num->bool)->bool)
      (innerspc :((?1847407->real^2)->bool)#((?1847407->real^2)->(?1847407->real^2)->real^2)))
     (\(x :num).
      ((f :num->?1847407->real^2)
       ((((+) :num->num->num) (x :num)) (k :num)))))
    (l :?1847407->real^2)) ((from :num->num->bool) (n :num))))
 (((((cfun_sums :((?1847407->real^2)->bool)#((?1847407->real^2)->(?1847407->real^2)->real^2)->(num->?1847407->real^2)->(?1847407->real^2)->(num->bool)->bool)
     (innerspc :((?1847407->real^2)->bool)#((?1847407->real^2)->(?1847407->real^2)->real^2)))
    (f :num->?1847407->real^2)) (l :?1847407->real^2))
  ((from :num->num->bool) ((((+) :num->num->num) (n :num)) (k :num))))))
proof
  (((!) :((num->?1847407->real^2)->bool)->bool)
   (\(f :num->?1847407->real^2).
    (((!) :(((?1847407->real^2)->bool)->bool)->bool)
     (\(s :(?1847407->real^2)->bool).
      (((!) :(((?1847407->real^2)->(?1847407->real^2)->real^2)->bool)->bool)
       (\(inprod :(?1847407->real^2)->(?1847407->real^2)->real^2).
        (((!) :(num->bool)->bool)
         (\(n :num).
          (((!) :((?1847407->real^2)->bool)->bool)
           (\(l :?1847407->real^2).
            (((!) :(num->bool)->bool)
             (\(k :num).
              ((((=) :bool->bool->bool)
                (((((cfun_sums :((?1847407->real^2)->bool)#((?1847407->real^2)->(?1847407->real^2)->real^2)->(num->?1847407->real^2)->(?1847407->real^2)->(num->bool)->bool)
                    ((((,) :((?1847407->real^2)->bool)->((?1847407->real^2)->(?1847407->real^2)->real^2)->((?1847407->real^2)->bool)#((?1847407->real^2)->(?1847407->real^2)->real^2))
                      (s :(?1847407->real^2)->bool))
                     (inprod :(?1847407->real^2)->(?1847407->real^2)->real^2)))
                   (\(x :num).
                    ((f :num->?1847407->real^2)
                     ((((+) :num->num->num) (x :num)) (k :num)))))
                  (l :?1847407->real^2))
                 ((from :num->num->bool) (n :num))))
               (((((cfun_sums :((?1847407->real^2)->bool)#((?1847407->real^2)->(?1847407->real^2)->real^2)->(num->?1847407->real^2)->(?1847407->real^2)->(num->bool)->bool)
                   ((((,) :((?1847407->real^2)->bool)->((?1847407->real^2)->(?1847407->real^2)->real^2)->((?1847407->real^2)->bool)#((?1847407->real^2)->(?1847407->real^2)->real^2))
                     (s :(?1847407->real^2)->bool))
                    (inprod :(?1847407->real^2)->(?1847407->real^2)->real^2)))
                  (f :num->?1847407->real^2)) (l :?1847407->real^2))
                ((from :num->num->bool)
                 ((((+) :num->num->num) (n :num)) (k :num))))))))))))))))) [sufficient]
  proof
    let f be num->?1847407->real^2;
    let s be (?1847407->real^2)->bool;
    let inprod be (?1847407->real^2)->(?1847407->real^2)->real^2;
    let n be num;
    let l be ?1847407->real^2;
    let k be num;
    is_inner_space (s,inprod) /\
    l IN s /\
    (forall x. cfun_sum (n + k..x + k) f IN s) /\
    (forall e.
         &0 < e
         ==> (exists N.
                  forall n'.
                      N <= n'
                      ==> cfun_dist inprod (cfun_sum (n + k..n' + k) f) l <
                          e))
    ==> is_inner_space (s,inprod) /\
        l IN s /\
        (forall x. cfun_sum (n + k..x) f IN s) /\
        (forall e.
             &0 < e
             ==> (exists N.
                      forall n'.
                          N <= n'
                          ==> cfun_dist inprod (cfun_sum (n + k..n') f) l <
                              e)) [forward]
    proof
      now [first]
        let x be num;
        assume is_inner_space (s,inprod) [hyp];
        assume l IN s [hyp2];
        assume forall x. cfun_sum (n + k..x + k) f IN s [hyp3];
        assume forall e.
            &0 < e
            ==> (exists N.
                     forall n'.
                         N <= n'
                         ==> cfun_dist inprod (cfun_sum (n + k..n' + k) f) l <
                             e) [hyp4];
        thus cfun_sum (n + k..x) f IN s
        proof
          cases;
          suppose k <= x [case_hyp];
          qed by FIRST_ASSUM (fun th -> ASM_MESON_TAC [SUB_ADD; Pa.SPEC "x-k" th]), hyp, hyp2, hyp3, hyp4, case_hyp;
          suppose ~(k <= x) [case_hyp2];
            ~(k <= x) ==> x < n + k [sufficient7] by ARITH_TAC, hyp, hyp2, hyp3, hyp4;
            x < n + k [sufficient6] by MATCH_MP_TAC, sufficient7, case_hyp2;
          qed by IMP_REWRITE_TAC [CFUN_SUM_TRIV_NUMSEG; INNER_SPACE_ZERO], hyp, hyp2, hyp3, hyp4, case_hyp2, sufficient6;
        end;
      end;
      now [second]
        let e be real;
        assume is_inner_space (s,inprod) [hyp5];
        assume l IN s [hyp6];
        assume forall x. cfun_sum (n + k..x + k) f IN s [hyp7];
        assume forall e.
            &0 < e
            ==> (exists N.
                     forall n'.
                         N <= n'
                         ==> cfun_dist inprod (cfun_sum (n + k..n' + k) f) l <
                             e) [hyp8];
        assume &0 < e [hyp9];
        thus exists N.
            forall n'.
                N <= n' ==> cfun_dist inprod (cfun_sum (n + k..n') f) l < e by ASM_MESON_TAC
          [ARITH_RULE
             `N + k:num <= n ==> n = (n - k) + k /\ N <= n - k`;
          ARITH_RULE `N + k:num <= n ==> N <= n + k`], hyp5, hyp6, hyp7, hyp8, hyp9;
      end;
      is_inner_space (s,inprod) /\
      l IN s /\
      (forall x. cfun_sum (n + k..x + k) f IN s) /\
      (forall e.
           &0 < e
           ==> (exists N.
                    forall n'.
                        N <= n'
                        ==> cfun_dist inprod (cfun_sum (n + k..n' + k) f) l <
                            e))
      ==> (forall x. cfun_sum (n + k..x) f IN s) /\
          (forall e.
               &0 < e
               ==> (exists N.
                        forall n'.
                            N <= n'
                            ==> cfun_dist inprod (cfun_sum (n + k..n') f) l <
                                e)) [sufficient5] by REPEAT STRIP_TAC, first, second;
    qed by SIMP_TAC [], sufficient5;
    is_inner_space (s,inprod) /\
    l IN s /\
    (forall x. cfun_sum (n + k..x) f IN s) /\
    (forall e.
         &0 < e
         ==> (exists N.
                  forall n'.
                      N <= n'
                      ==> cfun_dist inprod (cfun_sum (n + k..n') f) l < e))
    ==> is_inner_space (s,inprod) /\
        l IN s /\
        (forall x. cfun_sum (n + k..x + k) f IN s) /\
        (forall e.
             &0 < e
             ==> (exists N.
                      forall n'.
                          N <= n'
                          ==> cfun_dist inprod (cfun_sum (n + k..n' + k) f)
                              l <
                              e)) [backward]
    proof
      is_inner_space (s,inprod) /\
      l IN s /\
      (forall x. cfun_sum (n + k..x) f IN s) /\
      (forall e.
           &0 < e
           ==> (exists N.
                    forall n'.
                        N <= n'
                        ==> cfun_dist inprod (cfun_sum (n + k..n') f) l < e))
      ==> (forall e.
               &0 < e
               ==> (exists N.
                        forall n'.
                            N <= n'
                            ==> cfun_dist inprod (cfun_sum (n + k..n' + k) f)
                                l <
                                e)) [sufficient8]
      proof
        assume is_inner_space (s,inprod) /\
        l IN s /\
        (forall x. cfun_sum (n + k..x) f IN s) /\
        (forall e.
             &0 < e
             ==> (exists N.
                      forall n'.
                          N <= n'
                          ==> cfun_dist inprod (cfun_sum (n + k..n') f) l < e)) [hyp10];
        let e be real;
        assume &0 < e [hyp11];
      qed by ASM_MESON_TAC
        [ARITH_RULE
           `N + k:num <= n ==> n = (n - k) + k /\ N <= n - k`;
        ARITH_RULE `N + k:num <= n ==> N <= n + k`], hyp10, hyp11;
    qed by SIMP_TAC [], sufficient8;
    is_inner_space (s,inprod) /\
    l IN s /\
    (forall x. cfun_sum (n + k..x + k) f IN s) /\
    (forall e.
         &0 < e
         ==> (exists N.
                  forall n'.
                      N <= n'
                      ==> cfun_dist inprod (cfun_sum (n + k..n' + k) f) l <
                          e)) <=>
    is_inner_space (s,inprod) /\
    l IN s /\
    (forall x. cfun_sum (n + k..x) f IN s) /\
    (forall e.
         &0 < e
         ==> (exists N.
                  forall n'.
                      N <= n'
                      ==> cfun_dist inprod (cfun_sum (n + k..n') f) l < e)) [sufficient4] by EQ_TAC, forward, backward;
    cfun_lim1 (s,inprod) (\n'. cfun_sum (n + k..n' + k) f) l sequentially <=>
    cfun_lim1 (s,inprod) (\n'. cfun_sum (n + k..n') f) l sequentially [sufficient3] by REWRITE_TAC [CFUN_LIM_SEQUENTIALLY], sufficient4;
    cfun_lim1 (s,inprod) (\n'. cfun_sum (n..n') (\x. f (x + k))) l
    sequentially <=>
    cfun_lim1 (s,inprod) (\n'. cfun_sum (n + k..n') f) l sequentially [sufficient2] by REWRITE_TAC [GSYM CFUN_SUM_OFFSET], sufficient3;
  qed by REWRITE_TAC [cfun_sums; FROM_INTER_NUMSEG], sufficient2;
qed by REWRITE_TAC [FORALL_INNER_SPACE_THM], sufficient;
|miz}));;

let CFUN_SUMMABLE_REINDEX = Miz3_inline.prove
(`!f innerspc n  k. cfun_summable innerspc (from n) (\x. f(x+k))  <=>
     cfun_summable innerspc (from (n+k)) f`,
         ("@binding:Functionspaces/cfunspace.ml:2742:4:CFUN_SUMMABLE_REINDEX:0", {miz|!f innerspc n k. (((((=) :bool->bool->bool)
  ((((cfun_summable :((?1847494->real^2)->bool)#((?1847494->real^2)->(?1847494->real^2)->real^2)->(num->bool)->(num->?1847494->real^2)->bool)
     (innerspc :((?1847494->real^2)->bool)#((?1847494->real^2)->(?1847494->real^2)->real^2)))
    ((from :num->num->bool) (n :num)))
   (\(x :num).
    ((f :num->?1847494->real^2)
     ((((+) :num->num->num) (x :num)) (k :num))))))
 ((((cfun_summable :((?1847494->real^2)->bool)#((?1847494->real^2)->(?1847494->real^2)->real^2)->(num->bool)->(num->?1847494->real^2)->bool)
    (innerspc :((?1847494->real^2)->bool)#((?1847494->real^2)->(?1847494->real^2)->real^2)))
   ((from :num->num->bool) ((((+) :num->num->num) (n :num)) (k :num))))
  (f :num->?1847494->real^2)))) by MESON_TAC [cfun_summable; CFUN_SUMS_REINDEX];
|miz}));;

let CFUN_INFSUM_REINDEX = Miz3_inline.prove
   (`!f s inprod n k.  cfun_summable  (s,inprod) (from n) (\x. f (x + k)) ==>
       (cfun_infsum (s,inprod) (from (n+k)) f equv
                        cfun_infsum (s,inprod) (from n) (\x. f(x+k))) inprod `,
   ("@binding:Functionspaces/cfunspace.ml:2747:4:CFUN_INFSUM_REINDEX:0", {miz|!f s inprod n k. (((((==>) :bool->bool->bool)
  ((((cfun_summable :((?1847591->real^2)->bool)#((?1847591->real^2)->(?1847591->real^2)->real^2)->(num->bool)->(num->?1847591->real^2)->bool)
     ((((,) :((?1847591->real^2)->bool)->((?1847591->real^2)->(?1847591->real^2)->real^2)->((?1847591->real^2)->bool)#((?1847591->real^2)->(?1847591->real^2)->real^2))
       (s :(?1847591->real^2)->bool))
      (inprod :(?1847591->real^2)->(?1847591->real^2)->real^2)))
    ((from :num->num->bool) (n :num)))
   (\(x :num).
    ((f :num->?1847591->real^2)
     ((((+) :num->num->num) (x :num)) (k :num))))))
 (((((equv) :(?1847591->real^2)->(?1847591->real^2)->((?1847591->real^2)->(?1847591->real^2)->real^2)->bool)
    ((((cfun_infsum :((?1847591->real^2)->bool)#((?1847591->real^2)->(?1847591->real^2)->real^2)->(num->bool)->(num->?1847591->real^2)->?1847591->real^2)
       ((((,) :((?1847591->real^2)->bool)->((?1847591->real^2)->(?1847591->real^2)->real^2)->((?1847591->real^2)->bool)#((?1847591->real^2)->(?1847591->real^2)->real^2))
         (s :(?1847591->real^2)->bool))
        (inprod :(?1847591->real^2)->(?1847591->real^2)->real^2)))
      ((from :num->num->bool)
       ((((+) :num->num->num) (n :num)) (k :num))))
     (f :num->?1847591->real^2)))
   ((((cfun_infsum :((?1847591->real^2)->bool)#((?1847591->real^2)->(?1847591->real^2)->real^2)->(num->bool)->(num->?1847591->real^2)->?1847591->real^2)
      ((((,) :((?1847591->real^2)->bool)->((?1847591->real^2)->(?1847591->real^2)->real^2)->((?1847591->real^2)->bool)#((?1847591->real^2)->(?1847591->real^2)->real^2))
        (s :(?1847591->real^2)->bool))
       (inprod :(?1847591->real^2)->(?1847591->real^2)->real^2)))
     ((from :num->num->bool) (n :num)))
    (\(x :num).
     ((f :num->?1847591->real^2)
      ((((+) :num->num->num) (x :num)) (k :num))))))
  (inprod :(?1847591->real^2)->(?1847591->real^2)->real^2))))
proof
  let f be num->?1847591->real^2;
  let s be (?1847591->real^2)->bool;
  let inprod be (?1847591->real^2)->(?1847591->real^2)->real^2;
  let n k be num;
  assume ((((cfun_summable :((?1847591->real^2)->bool)#((?1847591->real^2)->(?1847591->real^2)->real^2)->(num->bool)->(num->?1847591->real^2)->bool)
     ((((,) :((?1847591->real^2)->bool)->((?1847591->real^2)->(?1847591->real^2)->real^2)->((?1847591->real^2)->bool)#((?1847591->real^2)->(?1847591->real^2)->real^2))
       (s :(?1847591->real^2)->bool))
      (inprod :(?1847591->real^2)->(?1847591->real^2)->real^2)))
    ((from :num->num->bool) (n :num)))
   (\(x :num).
    ((f :num->?1847591->real^2)
     ((((+) :num->num->num) (x :num)) (k :num))))) [hyp];
  (((((cfun_sums :((?1847591->real^2)->bool)#((?1847591->real^2)->(?1847591->real^2)->real^2)->(num->?1847591->real^2)->(?1847591->real^2)->(num->bool)->bool)
      ((((,) :((?1847591->real^2)->bool)->((?1847591->real^2)->(?1847591->real^2)->real^2)->((?1847591->real^2)->bool)#((?1847591->real^2)->(?1847591->real^2)->real^2))
        (s :(?1847591->real^2)->bool))
       (inprod :(?1847591->real^2)->(?1847591->real^2)->real^2)))
     (f :num->?1847591->real^2))
    ((((cfun_infsum :((?1847591->real^2)->bool)#((?1847591->real^2)->(?1847591->real^2)->real^2)->(num->bool)->(num->?1847591->real^2)->?1847591->real^2)
       ((((,) :((?1847591->real^2)->bool)->((?1847591->real^2)->(?1847591->real^2)->real^2)->((?1847591->real^2)->bool)#((?1847591->real^2)->(?1847591->real^2)->real^2))
         (s :(?1847591->real^2)->bool))
        (inprod :(?1847591->real^2)->(?1847591->real^2)->real^2)))
      ((from :num->num->bool) (n :num)))
     (\(x :num).
      ((f :num->?1847591->real^2)
       ((((+) :num->num->num) (x :num)) (k :num))))))
   ((from :num->num->bool) ((((+) :num->num->num) (n :num)) (k :num)))) [sufficient] by ASM_SIMP_TAC [GSYM CFUN_SUMS_REINDEX; CFUN_SUMS_INFSUM], hyp;
qed by MATCH_MP_TAC CFUN_INFSUM_UNIQUE, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* FINITE           summation of cop                                         *)
(* ------------------------------------------------------------------------- *)
let cop_sum = new_definition`cop_sum s f = \x. cfun_sum s (\n.(f n) x)`;;

let COP_BINOMIAL_THEOREM = Miz3_inline.prove
 (`!n op1 op2.
        op1 ** op2 = op2 ** op1 /\ is_linear_cop op1 /\ is_linear_cop op2
        ==> (op1 + op2) pow n =
            cop_sum (0..n)
            (\k. Cx (&(binom (n,k))) % (op1 pow k ** op2 pow (n - k)))`,
          ("@binding:Functionspaces/cfunspace.ml:2759:4:COP_BINOMIAL_THEOREM:0", {miz|!(n:num) (op1:(?1847894->real^2)->?1847894->real^2) (op2:(?1847894->real^2)->?1847894->real^2).
    (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
    (op1:(?1847894->real^2)->?1847894->real^2)
    (op2:(?1847894->real^2)->?1847894->real^2) =
    (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
    (op2:(?1847894->real^2)->?1847894->real^2)
    (op1:(?1847894->real^2)->?1847894->real^2) /\
    (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
    (op1:(?1847894->real^2)->?1847894->real^2) /\
    (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
    (op2:(?1847894->real^2)->?1847894->real^2)
    ==> (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
        ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
         (op1:(?1847894->real^2)->?1847894->real^2)
        (op2:(?1847894->real^2)->?1847894->real^2))
        (n:num) =
        (cop_sum:(num->bool)->(num->(?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
        (0..(n:num))
        (\(k:num).
             (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
             ((Cx:real->real^2)
             ((real_of_num:num->real)((binom:num#num->num)
                                     ((n:num),(k:num)))))
             ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
              ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
               (op1:(?1847894->real^2)->?1847894->real^2)
              (k:num))
             ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
              (op2:(?1847894->real^2)->?1847894->real^2)
             ((n:num) - (k:num))))) [1]
proof
  !(op1:(?1847894->real^2)->?1847894->real^2) (op2:(?1847894->real^2)->?1847894->real^2).
      (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
      (op2:(?1847894->real^2)->?1847894->real^2)
      ==> (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
          (op1:(?1847894->real^2)->?1847894->real^2)
      ==> (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
          (op1:(?1847894->real^2)->?1847894->real^2)
          (op2:(?1847894->real^2)->?1847894->real^2) =
          (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
          (op2:(?1847894->real^2)->?1847894->real^2)
          (op1:(?1847894->real^2)->?1847894->real^2)
      ==> (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
          ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
           (op1:(?1847894->real^2)->?1847894->real^2)
          (op2:(?1847894->real^2)->?1847894->real^2))
          0 =
          (cop_sum:(num->bool)->(num->(?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
          (0..0)
          (\(k:num).
               (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
               ((Cx:real->real^2)
               ((real_of_num:num->real)((binom:num#num->num)
                                       (0,(k:num)))))
               ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op1:(?1847894->real^2)->?1847894->real^2)
                (k:num))
               ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                (op2:(?1847894->real^2)->?1847894->real^2)
               (0 - (k:num))))) [2]
  proof
    let op1 op2 be (?1847894->real^2)->?1847894->real^2;
    assume (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
           (op2:(?1847894->real^2)->?1847894->real^2) [3];
    assume (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
           (op1:(?1847894->real^2)->?1847894->real^2) [4];
    assume (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
           (op1:(?1847894->real^2)->?1847894->real^2)
           (op2:(?1847894->real^2)->?1847894->real^2) =
           (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
           (op2:(?1847894->real^2)->?1847894->real^2)
           (op1:(?1847894->real^2)->?1847894->real^2) [5];
    (I:(?1847894->real^2)->?1847894->real^2) =
    (\(x:?1847894->real^2).
    (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2) (0..0)
    (\(n:num).
    (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
    ((Cx:real->real^2)
    ((real_of_num:num->real)((binom:num#num->num) (0,(n:num)))))
    ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
      (op1:(?1847894->real^2)->?1847894->real^2)
     (n:num))
    ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
     (op2:(?1847894->real^2)->?1847894->real^2)
    (0 - (n:num))))
    (x:?1847894->real^2))) [6] by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC
  [CFUN_SUM_SING_NUMSEG;
  binom;
  SUB_REFL;
  cop_pow;
  COP_MUL_LID;
  I_THM;
  GSYM I_DEF;
  COP_SMUL_LID]),5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [cop_pow; cop_sum]),5,4,3,6;
  !(op1:(?1847894->real^2)->?1847894->real^2) (op2:(?1847894->real^2)->?1847894->real^2).
      (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      (op1:(?1847894->real^2)->?1847894->real^2)
      (op2:(?1847894->real^2)->?1847894->real^2) =
      (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      (op2:(?1847894->real^2)->?1847894->real^2)
      (op1:(?1847894->real^2)->?1847894->real^2) /\
      (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
      (op1:(?1847894->real^2)->?1847894->real^2) /\
      (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
      (op2:(?1847894->real^2)->?1847894->real^2)
      ==> (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
          ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
           (op1:(?1847894->real^2)->?1847894->real^2)
          (op2:(?1847894->real^2)->?1847894->real^2))
          0 =
          (cop_sum:(num->bool)->(num->(?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
          (0..0)
          (\(k:num).
               (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
               ((Cx:real->real^2)
               ((real_of_num:num->real)((binom:num#num->num)
                                       (0,(k:num)))))
               ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op1:(?1847894->real^2)->?1847894->real^2)
                (k:num))
               ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                (op2:(?1847894->real^2)->?1847894->real^2)
               (0 - (k:num))))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !(n:num).
      (!(op1:(?1847894->real^2)->?1847894->real^2) (op2:(?1847894->real^2)->?1847894->real^2).
           (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
           (op1:(?1847894->real^2)->?1847894->real^2)
           (op2:(?1847894->real^2)->?1847894->real^2) =
           (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
           (op2:(?1847894->real^2)->?1847894->real^2)
           (op1:(?1847894->real^2)->?1847894->real^2) /\
           (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
           (op1:(?1847894->real^2)->?1847894->real^2) /\
           (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
           (op2:(?1847894->real^2)->?1847894->real^2)
           ==> (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
               ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                (op1:(?1847894->real^2)->?1847894->real^2)
               (op2:(?1847894->real^2)->?1847894->real^2))
               (n:num) =
               (cop_sum:(num->bool)->(num->(?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
               (0..(n:num))
               (\(k:num).
                    (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                    ((Cx:real->real^2)
                    ((real_of_num:num->real)((binom:num#num->num)
                                            ((n:num),(k:num)))))
                    ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                     (k:num))
                    ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                     (op2:(?1847894->real^2)->?1847894->real^2)
                    ((n:num) - (k:num))))))
      ==> (!(op1:(?1847894->real^2)->?1847894->real^2) (op2:(?1847894->real^2)->?1847894->real^2).
               (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
               (op1:(?1847894->real^2)->?1847894->real^2)
               (op2:(?1847894->real^2)->?1847894->real^2) =
               (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
               (op2:(?1847894->real^2)->?1847894->real^2)
               (op1:(?1847894->real^2)->?1847894->real^2) /\
               (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
               (op1:(?1847894->real^2)->?1847894->real^2) /\
               (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
               (op2:(?1847894->real^2)->?1847894->real^2)
               ==> (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                   ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                    (op1:(?1847894->real^2)->?1847894->real^2)
                   (op2:(?1847894->real^2)->?1847894->real^2))
                   ((SUC:num->num) (n:num)) =
                   (cop_sum:(num->bool)->(num->(?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                   (0..(SUC:num->num) (n:num))
                   (\(k:num).
                        (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                        ((Cx:real->real^2)
                        ((real_of_num:num->real)((binom:num#num->num)
                                                ((SUC:num->num) (n:num),
                                                 (k:num)))))
                        ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                         ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                          (op1:(?1847894->real^2)->?1847894->real^2)
                         (k:num))
                        ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                         (op2:(?1847894->real^2)->?1847894->real^2)
                        ((SUC:num->num) (n:num) - (k:num)))))) [8]
  proof
    let n be num;
    assume !(op1:(?1847894->real^2)->?1847894->real^2) (op2:(?1847894->real^2)->?1847894->real^2).
               (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
               (op1:(?1847894->real^2)->?1847894->real^2)
               (op2:(?1847894->real^2)->?1847894->real^2) =
               (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
               (op2:(?1847894->real^2)->?1847894->real^2)
               (op1:(?1847894->real^2)->?1847894->real^2) /\
               (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
               (op1:(?1847894->real^2)->?1847894->real^2) /\
               (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
               (op2:(?1847894->real^2)->?1847894->real^2)
               ==> (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                   ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                    (op1:(?1847894->real^2)->?1847894->real^2)
                   (op2:(?1847894->real^2)->?1847894->real^2))
                   (n:num) =
                   (cop_sum:(num->bool)->(num->(?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                   (0..(n:num))
                   (\(k:num).
                        (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                        ((Cx:real->real^2)
                        ((real_of_num:num->real)((binom:num#num->num)
                                                ((n:num),(k:num)))))
                        ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                         ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                          (op1:(?1847894->real^2)->?1847894->real^2)
                         (k:num))
                        ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                         (op2:(?1847894->real^2)->?1847894->real^2)
                        ((n:num) - (k:num))))) [9];
    !(op1:(?1847894->real^2)->?1847894->real^2) (op2:(?1847894->real^2)->?1847894->real^2).
    (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
    (op2:(?1847894->real^2)->?1847894->real^2)
    ==> (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
    (op1:(?1847894->real^2)->?1847894->real^2)
    ==> (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
    (op1:(?1847894->real^2)->?1847894->real^2)
    (op2:(?1847894->real^2)->?1847894->real^2) =
    (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
    (op2:(?1847894->real^2)->?1847894->real^2)
    (op1:(?1847894->real^2)->?1847894->real^2)
    ==> (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
    ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
    (op1:(?1847894->real^2)->?1847894->real^2)
    (op2:(?1847894->real^2)->?1847894->real^2))
    ((SUC:num->num) (n:num)) =
    (cop_sum:(num->bool)->(num->(?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
    (0..(SUC:num->num) (n:num))
    (\(k:num).
       (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
       ((Cx:real->real^2)
       ((real_of_num:num->real)((binom:num#num->num)
                               ((SUC:num->num) (n:num),(k:num)))))
       ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
        ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
         (op1:(?1847894->real^2)->?1847894->real^2)
        (k:num))
       ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
        (op2:(?1847894->real^2)->?1847894->real^2)
       ((SUC:num->num) (n:num) - (k:num))))) [10]
    proof
      let op1 op2 be (?1847894->real^2)->?1847894->real^2;
      assume (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
             (op2:(?1847894->real^2)->?1847894->real^2) [11];
      assume (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
             (op1:(?1847894->real^2)->?1847894->real^2) [12];
      assume (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
             (op1:(?1847894->real^2)->?1847894->real^2)
             (op2:(?1847894->real^2)->?1847894->real^2) =
             (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
             (op2:(?1847894->real^2)->?1847894->real^2)
             (op1:(?1847894->real^2)->?1847894->real^2) [13];
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(x':num).
                (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                (op1:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (x':num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((n:num) - (x':num)))))
                (x:?1847894->real^2))) =
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),(i:num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 (op1:(?1847894->real^2)->?1847894->real^2)
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (i:num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((SUC:num->num) (n:num) - (SUC:num->num) (i:num)))))
                (x:?1847894->real^2))) [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [GSYM LINCOP_MUL_RMUL; SUB_SUC; COP_MUL]),9,13,12,11;
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(x':num).
                (op1:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                 (\(x:?1847894->real^2).
                      (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (x':num)
                      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                       (op2:(?1847894->real^2)->?1847894->real^2)
                       ((n:num) - (x':num))
                      (x:?1847894->real^2)))
                (x:?1847894->real^2)))) =
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),(i:num)))))
                (\(x:?1847894->real^2).
                     (op1:(?1847894->real^2)->?1847894->real^2)
                     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (i:num)
                     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op2:(?1847894->real^2)->?1847894->real^2)
                      ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))
                     (x:?1847894->real^2))))
                (x:?1847894->real^2))) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM COP_MUL; GSYM COP_MUL_THM; GSYM I_DEF; COP_MUL_RID]),9,13,12,11,14;
      !(x:?1847894->real^2).
          (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
          (1..(n:num))
          (\(x':num).
               (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
               ((Cx:real->real^2)
               ((real_of_num:num->real)((binom:num#num->num)
                                       ((n:num),(x':num)))))
               ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op1:(?1847894->real^2)->?1847894->real^2)
                (x':num)))
               ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                (op2:(?1847894->real^2)->?1847894->real^2)
               ((n:num) - (x':num))))
               (x:?1847894->real^2)) =
          (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
          (1..(n:num))
          (\(i:num).
               (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
               ((Cx:real->real^2)
               ((real_of_num:num->real)((binom:num#num->num)
                                       ((n:num),(i:num)))))
               ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op1:(?1847894->real^2)->?1847894->real^2)
                (i:num))
               ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                (op2:(?1847894->real^2)->?1847894->real^2)
               ((SUC:num->num) (n:num) - (i:num))))
               (x:?1847894->real^2)) [16]
      proof
        let x be ?1847894->real^2;
        (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
        (op2:(?1847894->real^2)->?1847894->real^2)
        ==> (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
            (op1:(?1847894->real^2)->?1847894->real^2)
        ==> (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
            (op2:(?1847894->real^2)->?1847894->real^2)
            (op1:(?1847894->real^2)->?1847894->real^2) =
            (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
            (op1:(?1847894->real^2)->?1847894->real^2)
            (op2:(?1847894->real^2)->?1847894->real^2)
        ==> (!(op1:(?1847894->real^2)->?1847894->real^2) (op2:(?1847894->real^2)->?1847894->real^2).
                 (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                 (op1:(?1847894->real^2)->?1847894->real^2) =
                 (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 (op1:(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2) /\
                 (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
                 (op1:(?1847894->real^2)->?1847894->real^2) /\
                 (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                 ==> (cop_sum:(num->bool)->(num->(?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                     (0..(n:num))
                     (\(k:num).
                          (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                          ((Cx:real->real^2)
                          ((real_of_num:num->real)((binom:num#num->num)
                                                  ((n:num),(k:num)))))
                          ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                           ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                            (op1:(?1847894->real^2)->?1847894->real^2)
                           (k:num))
                          ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                           (op2:(?1847894->real^2)->?1847894->real^2)
                          ((n:num) - (k:num))))) =
                     (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                     ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                     (op2:(?1847894->real^2)->?1847894->real^2))
                     (n:num))
        ==> (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
            (1..(n:num))
            (\(x':num).
                 (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                 ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                  ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                   (op2:(?1847894->real^2)->?1847894->real^2)
                  ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                   (op1:(?1847894->real^2)->?1847894->real^2)
                  (x':num)))
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op2:(?1847894->real^2)->?1847894->real^2)
                 ((n:num) - (x':num))))
                 (x:?1847894->real^2)) =
            (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
            (1..(n:num))
            (\(i:num).
                 (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(i:num)))))
                 ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                  ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                   (op1:(?1847894->real^2)->?1847894->real^2)
                  (i:num))
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op2:(?1847894->real^2)->?1847894->real^2)
                 ((SUC:num->num) (n:num) - (i:num))))
                 (x:?1847894->real^2)) [17]
        proof
          assume (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
                 (op2:(?1847894->real^2)->?1847894->real^2) [18];
          assume (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
                 (op1:(?1847894->real^2)->?1847894->real^2) [19];
          assume (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                 (op1:(?1847894->real^2)->?1847894->real^2) =
                 (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 (op1:(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2) [20];
          assume !(op1:(?1847894->real^2)->?1847894->real^2) (op2:(?1847894->real^2)->?1847894->real^2).
                     (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                     (op2:(?1847894->real^2)->?1847894->real^2)
                     (op1:(?1847894->real^2)->?1847894->real^2) =
                     (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                     (op1:(?1847894->real^2)->?1847894->real^2)
                     (op2:(?1847894->real^2)->?1847894->real^2) /\
                     (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
                     (op1:(?1847894->real^2)->?1847894->real^2) /\
                     (is_linear_cop:((?1847894->real^2)->?1847894->real^2)->bool)
                     (op2:(?1847894->real^2)->?1847894->real^2)
                     ==> (cop_sum:(num->bool)->(num->(?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                         (0..(n:num))
                         (\(k:num).
                              (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                              ((Cx:real->real^2)
                              ((real_of_num:num->real)((binom:num#num->num)
                                                      ((n:num),(k:num)))))
                              ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                               ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                                (op1:(?1847894->real^2)->?1847894->real^2)
                               (k:num))
                              ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                               (op2:(?1847894->real^2)->?1847894->real^2)
                              ((n:num) - (k:num))))) =
                         (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                         ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                          (op1:(?1847894->real^2)->?1847894->real^2)
                         (op2:(?1847894->real^2)->?1847894->real^2))
                         (n:num) [21];
          !(i:num).
              1 <= (i:num) /\ (i:num) <= (n:num)
              ==> (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                  ((Cx:real->real^2)
                  ((real_of_num:num->real)((binom:num#num->num)
                                          ((n:num),(i:num)))))
                  ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                   ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                    ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                     (op1:(?1847894->real^2)->?1847894->real^2)
                    (i:num))
                   (op2:(?1847894->real^2)->?1847894->real^2))
                  ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                   (op2:(?1847894->real^2)->?1847894->real^2)
                  ((n:num) - (i:num))))
                  (x:?1847894->real^2) =
                  (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                  ((Cx:real->real^2)
                  ((real_of_num:num->real)((binom:num#num->num)
                                          ((n:num),(i:num)))))
                  ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                   ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                    (op1:(?1847894->real^2)->?1847894->real^2)
                   (i:num))
                  ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                   ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                    (op2:(?1847894->real^2)->?1847894->real^2)
                   ((n:num) - (i:num)))
                  (op2:(?1847894->real^2)->?1847894->real^2)))
                  (x:?1847894->real^2) [22]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [COP_POW_COMMUTE_N; COP_MUL_ASSOC]),21,20,19,18;
          !(i:num).
              1 <= (i:num) /\ (i:num) <= (n:num)
              ==> (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                  ((Cx:real->real^2)
                  ((real_of_num:num->real)((binom:num#num->num)
                                          ((n:num),(i:num)))))
                  ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                   ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                    (op2:(?1847894->real^2)->?1847894->real^2)
                   ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                    (op1:(?1847894->real^2)->?1847894->real^2)
                   (i:num)))
                  ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                   (op2:(?1847894->real^2)->?1847894->real^2)
                  ((n:num) - (i:num))))
                  (x:?1847894->real^2) =
                  (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                  ((Cx:real->real^2)
                  ((real_of_num:num->real)((binom:num#num->num)
                                          ((n:num),(i:num)))))
                  ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                   ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                    (op1:(?1847894->real^2)->?1847894->real^2)
                   (i:num))
                  ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                   (op2:(?1847894->real^2)->?1847894->real^2)
                  ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                   (op2:(?1847894->real^2)->?1847894->real^2)
                  ((n:num) - (i:num)))))
                  (x:?1847894->real^2) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [COP_POW_COMMUTE_N]),21,20,19,18,22;
          !(i:num).
              1 <= (i:num) /\ (i:num) <= (n:num)
              ==> (\(x':num).
                       (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                       ((Cx:real->real^2)
                       ((real_of_num:num->real)((binom:num#num->num)
                                               ((n:num),(x':num)))))
                       ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                        ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                         (op2:(?1847894->real^2)->?1847894->real^2)
                        ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                         (op1:(?1847894->real^2)->?1847894->real^2)
                        (x':num)))
                       ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                        (op2:(?1847894->real^2)->?1847894->real^2)
                       ((n:num) - (x':num))))
                       (x:?1847894->real^2))
                  (i:num) =
                  (\(i:num).
                       (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                       ((Cx:real->real^2)
                       ((real_of_num:num->real)((binom:num#num->num)
                                               ((n:num),(i:num)))))
                       ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                        ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                         (op1:(?1847894->real^2)->?1847894->real^2)
                        (i:num))
                       ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                        (op2:(?1847894->real^2)->?1847894->real^2)
                       ((SUC:num->num) (n:num) - (i:num))))
                       (x:?1847894->real^2))
                  (i:num) [24]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC
  [ARITH_RULE (parse_term "k <= n ==> SUC n - k = SUC(n - k)"); cop_pow])),21,20,19,18,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CFUN_SUM_EQ_NUMSEG),21,20,19,18,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC GSYM),9,13,12,11,17;
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (1..(n:num))
           (\(x':num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),(x':num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                  (op2:(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (x':num)))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((n:num) - (x':num))))
                (x:?1847894->real^2))) =
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (1..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),(i:num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (i:num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((SUC:num->num) (n:num) - (i:num))))
                (x:?1847894->real^2))) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABS_TAC),9,13,12,11,16;
      (\(x:?1847894->real^2).
           (cfun_add:(?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
           ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
            (op2:(?1847894->real^2)->?1847894->real^2)
            ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
             (op2:(?1847894->real^2)->?1847894->real^2)
            (n:num))
           (x:?1847894->real^2))
           ((cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
            (0 + 1..(n:num))
           (\(x':num).
                (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                (op2:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (x':num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((n:num) - (x':num)))))
                (x:?1847894->real^2)))) =
      (cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
       (op2:(?1847894->real^2)->?1847894->real^2)
      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
       (op2:(?1847894->real^2)->?1847894->real^2)
      (n:num)))
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           ((SUC:num->num) 0..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),(i:num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (i:num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((SUC:num->num) (n:num) - (i:num))))
                (x:?1847894->real^2))) [26] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM COP_ADD;
  COP_MUL_RID;
  COP_EQ_ADD_LCANCEL;
  LINCOP_MUL_RMUL;
  ARITH;
  ETA_AX;
  GSYM COP_MUL_ASSOC]),9,13,12,11,25;
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(x':num).
                (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                (op2:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (x':num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((n:num) - (x':num)))))
                (x:?1847894->real^2))) =
      (cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
       (op2:(?1847894->real^2)->?1847894->real^2)
      ((SUC:num->num) (n:num)))
      (\(x:?1847894->real^2).
           (cfun_add:(?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
           ((cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
            ((SUC:num->num) 0..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),(i:num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (i:num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((SUC:num->num) (n:num) - (i:num))))
                (x:?1847894->real^2)))
           ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
            ((Cx:real->real^2)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(SUC:num->num) (n:num)))))
            ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
             ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
              (op1:(?1847894->real^2)->?1847894->real^2)
             ((SUC:num->num) (n:num)))
            ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
             (op2:(?1847894->real^2)->?1847894->real^2)
            ((SUC:num->num) (n:num) - (SUC:num->num) (n:num))))
           (x:?1847894->real^2))) [27] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC
  [CFUN_SUM_CLAUSES_LEFT;
  LE_0;
  BINOM_LT;
  LT;
  COP_SMUL_LID;
  SUB_0;
  cop_pow;
  binom;
  COP_SMUL_LZERO;
  COP_ZERO;
  CFUN_ADD_RID;
  COP_MUL_LID]),9,13,12,11,26;
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(x':num).
                (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                (op2:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (x':num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((n:num) - (x':num)))))
                (x:?1847894->real^2))) =
      (cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
       (op2:(?1847894->real^2)->?1847894->real^2)
      ((n:num) + 1))
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0 + 1..(n:num) + 1)
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),(i:num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (i:num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                (((n:num) + 1) - (i:num))))
                (x:?1847894->real^2))) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [CFUN_SUM_CLAUSES_NUMSEG; GSYM ADD1; LE_SUC; LE_0]),9,13,12,11,27;
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(x':num).
                (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                (op2:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (x':num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((n:num) - (x':num)))))
                (x:?1847894->real^2))) =
      (cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
       (op2:(?1847894->real^2)->?1847894->real^2)
      ((SUC:num->num) (n:num)))
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),
                                         (SUC:num->num) (i:num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 ((SUC:num->num) (i:num)))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))))
                (x:?1847894->real^2))) [29] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC
  [ADD1;
  SYM
    (REWRITE_CONV [CFUN_SUM_OFFSET]
       (parse_term "cfun_sum(m+1..n+1) (\\i. f i)"))]),9,13,12,11,28;
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(x':num).
                (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                (op2:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (x':num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((n:num) - (x':num)))))
                (x:?1847894->real^2))) =
      (cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
       (op2:(?1847894->real^2)->?1847894->real^2)
      ((SUC:num->num) (n:num)))
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),
                                         (SUC:num->num) (i:num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 (op1:(?1847894->real^2)->?1847894->real^2)
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (i:num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((SUC:num->num) (n:num) - (SUC:num->num) (i:num)))))
                (x:?1847894->real^2))) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [GSYM cop_pow; GSYM COP_MUL_ASSOC]),9,13,12,11,29;
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(x':num).
                (op2:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                 (\(x:?1847894->real^2).
                      (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (x':num)
                      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                       (op2:(?1847894->real^2)->?1847894->real^2)
                       ((n:num) - (x':num))
                      (x:?1847894->real^2)))
                (x:?1847894->real^2)))) =
      (cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      (\(x:?1847894->real^2).
           (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
           (op2:(?1847894->real^2)->?1847894->real^2)
           ((SUC:num->num) (n:num))
           (x:?1847894->real^2))
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),
                                         (SUC:num->num) (i:num)))))
                (\(x:?1847894->real^2).
                     (op1:(?1847894->real^2)->?1847894->real^2)
                     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (i:num)
                     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op2:(?1847894->real^2)->?1847894->real^2)
                      ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))
                     (x:?1847894->real^2))))
                (x:?1847894->real^2))) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM COP_MUL; GSYM COP_MUL_THM; GSYM I_DEF; COP_MUL_RID]),9,13,12,11,30;
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(x':num).
                (op1:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                 (\(x:?1847894->real^2).
                      (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (x':num)
                      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                       (op2:(?1847894->real^2)->?1847894->real^2)
                       ((n:num) - (x':num))
                      (x:?1847894->real^2)))
                (x:?1847894->real^2)))) =
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),(i:num)))))
                (\(x:?1847894->real^2).
                     (op1:(?1847894->real^2)->?1847894->real^2)
                     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (i:num)
                     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op2:(?1847894->real^2)->?1847894->real^2)
                      ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))
                     (x:?1847894->real^2))))
                (x:?1847894->real^2))) /\
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(x':num).
                (op2:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                 (\(x:?1847894->real^2).
                      (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (x':num)
                      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                       (op2:(?1847894->real^2)->?1847894->real^2)
                       ((n:num) - (x':num))
                      (x:?1847894->real^2)))
                (x:?1847894->real^2)))) =
      (cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      (\(x:?1847894->real^2).
           (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
           (op2:(?1847894->real^2)->?1847894->real^2)
           ((SUC:num->num) (n:num))
           (x:?1847894->real^2))
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),
                                         (SUC:num->num) (i:num)))))
                (\(x:?1847894->real^2).
                     (op1:(?1847894->real^2)->?1847894->real^2)
                     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (i:num)
                     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op2:(?1847894->real^2)->?1847894->real^2)
                      ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))
                     (x:?1847894->real^2))))
                (x:?1847894->real^2))) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),9,13,12,11,15,31;
      (cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(x':num).
                (op1:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                 (\(x:?1847894->real^2).
                      (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (x':num)
                      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                       (op2:(?1847894->real^2)->?1847894->real^2)
                       ((n:num) - (x':num))
                      (x:?1847894->real^2)))
                (x:?1847894->real^2))))
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(x':num).
                (op2:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                 (\(x:?1847894->real^2).
                      (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (x':num)
                      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                       (op2:(?1847894->real^2)->?1847894->real^2)
                       ((n:num) - (x':num))
                      (x:?1847894->real^2)))
                (x:?1847894->real^2)))) =
      (cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      (\(x:?1847894->real^2).
           (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
           (op2:(?1847894->real^2)->?1847894->real^2)
           ((SUC:num->num) (n:num))
           (x:?1847894->real^2))
      ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
       (\(x:?1847894->real^2).
            (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
            (0..(n:num))
            (\(i:num).
                 (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),
                                          (SUC:num->num) (i:num)))))
                 (\(x:?1847894->real^2).
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                       (op1:(?1847894->real^2)->?1847894->real^2)
                       (i:num)
                      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                       (op2:(?1847894->real^2)->?1847894->real^2)
                       ((SUC:num->num) (n:num) -
                        (SUC:num->num) (i:num))
                      (x:?1847894->real^2))))
                 (x:?1847894->real^2)))
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),(i:num)))))
                (\(x:?1847894->real^2).
                     (op1:(?1847894->real^2)->?1847894->real^2)
                     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (i:num)
                     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op2:(?1847894->real^2)->?1847894->real^2)
                      ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))
                     (x:?1847894->real^2))))
                (x:?1847894->real^2)))) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [COP_ADD_AC]
     (parse_term "a = e /\\ b = c + d ==> a + b = c + d + e"))),9,13,12,11,32;
      (cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(x':num).
                (op1:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                 (\(x:?1847894->real^2).
                      (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (x':num)
                      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                       (op2:(?1847894->real^2)->?1847894->real^2)
                       ((n:num) - (x':num))
                      (x:?1847894->real^2)))
                (x:?1847894->real^2))))
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(x':num).
                (op2:(?1847894->real^2)->?1847894->real^2)
                ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((Cx:real->real^2)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),(x':num)))))
                 (\(x:?1847894->real^2).
                      (cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (x':num)
                      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                       (op2:(?1847894->real^2)->?1847894->real^2)
                       ((n:num) - (x':num))
                      (x:?1847894->real^2)))
                (x:?1847894->real^2)))) =
      (\(x:?1847894->real^2).
           (cfun_add:(?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
           ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
            (op2:(?1847894->real^2)->?1847894->real^2)
            ((SUC:num->num) (n:num) - 0)
           (x:?1847894->real^2))
           ((cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
            (0..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),
                                          (SUC:num->num) (i:num)) +
                                         (binom:num#num->num)
                                         ((n:num),(i:num)))))
                (\(x:?1847894->real^2).
                     (op1:(?1847894->real^2)->?1847894->real^2)
                     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op1:(?1847894->real^2)->?1847894->real^2)
                      (i:num)
                     ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                      (op2:(?1847894->real^2)->?1847894->real^2)
                      ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))
                     (x:?1847894->real^2))))
                (x:?1847894->real^2)))) [34] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM REAL_OF_NUM_ADD;
  CX_ADD;
  COP_ADD_RDISTRIB;
  CUN_SUM_ADD_NUMSEG;
  SUB_0;
  GSYM COP_ADD;
  COP_ADD_THM]),9,13,12,11,33;
      (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
       (op1:(?1847894->real^2)->?1847894->real^2)
      (op2:(?1847894->real^2)->?1847894->real^2))
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(n:num))
           (\(n':num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),(n':num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (n':num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((n:num) - (n':num))))
                (x:?1847894->real^2))) =
      (\(x:?1847894->real^2).
           (cfun_add:(?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
           ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
            (op2:(?1847894->real^2)->?1847894->real^2)
            ((SUC:num->num) (n:num) - 0)
           (x:?1847894->real^2))
           ((cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
            (0..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                         ((n:num),
                                          (SUC:num->num) (i:num)) +
                                         (binom:num#num->num)
                                         ((n:num),(i:num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (i:num)))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))))
                (x:?1847894->real^2)))) [35] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LINEAR_CFUN_SUM;
  ADD_LINCOP;
  COP_MUL;
  FINITE_NUMSEG;
  o_DEF;
  COP_ADD_MUL_RDISTRIB]),9,13,12,11,34;
      (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
       (op1:(?1847894->real^2)->?1847894->real^2)
      (op2:(?1847894->real^2)->?1847894->real^2))
      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
       ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
        (op1:(?1847894->real^2)->?1847894->real^2)
       (op2:(?1847894->real^2)->?1847894->real^2))
      (n:num)) =
      (\(x:?1847894->real^2).
           (cfun_add:(?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
           ((cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
            ((Cx:real->real^2)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num) + 1,0))))
            ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
             ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
              (op1:(?1847894->real^2)->?1847894->real^2)
             0)
            ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
             (op2:(?1847894->real^2)->?1847894->real^2)
            (((n:num) + 1) - 0)))
           (x:?1847894->real^2))
           ((cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
            (0..(n:num))
           (\(i:num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num) + 1,(i:num) + 1))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 ((i:num) + 1))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                (((n:num) + 1) - ((i:num) + 1))))
                (x:?1847894->real^2)))) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [cop_pow; binom; GSYM ADD1; COP_MUL_LID; COP_SMUL_LID; cop_sum]),9,13,12,11,35;
      (cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
      ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
       (op1:(?1847894->real^2)->?1847894->real^2)
      (op2:(?1847894->real^2)->?1847894->real^2))
      ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
       ((cop_add:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
        (op1:(?1847894->real^2)->?1847894->real^2)
       (op2:(?1847894->real^2)->?1847894->real^2))
      (n:num)) =
      (\(x:?1847894->real^2).
           (cfun_sum:(num->bool)->(num->?1847894->real^2)->?1847894->real^2)
           (0..(SUC:num->num) (n:num))
           (\(n':num).
                (cop_smul:real^2->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                ((Cx:real->real^2)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((SUC:num->num) (n:num),
                                         (n':num)))))
                ((cop_mul:((?1847894->real^2)->?1847894->real^2)->((?1847894->real^2)->?1847894->real^2)->(?1847894->real^2)->?1847894->real^2)
                 ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                  (op1:(?1847894->real^2)->?1847894->real^2)
                 (n':num))
                ((cop_pow:((?1847894->real^2)->?1847894->real^2)->num->(?1847894->real^2)->?1847894->real^2)
                 (op2:(?1847894->real^2)->?1847894->real^2)
                ((SUC:num->num) (n:num) - (n':num))))
                (x:?1847894->real^2))) [37] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC
  [CFUN_SUM_CLAUSES_LEFT;
  ADD1;
  ARITH_RULE (parse_term "0 <= n + 1");
  CFUN_SUM_OFFSET]),9,13,12,11,36;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [cop_pow; cop_sum]),9,13,12,11,37;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),9,10;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),7,8;
|miz}));;

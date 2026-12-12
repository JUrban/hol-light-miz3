(* ========================================================================= *)
(* Alternative axiomatization of the modal provability logic GL.             *)
(*                                                                           *)
(* (c) Copyright, Marco Maggesi, Cosimo Perini Brogi 2020-2022.              *)
(* ========================================================================= *)

let K4LRaxiom_RULES,K4LRaxiom_INDUCT,K4LRaxiom_CASES = new_inductive_definition
  `(!p q. K4LRaxiom (p --> (q --> p))) /\
   (!p q r. K4LRaxiom ((p --> q --> r) --> (p --> q) --> (p --> r))) /\
   (!p. K4LRaxiom (((p --> False) --> False) --> p)) /\
   (!p q. K4LRaxiom ((p <-> q) --> p --> q)) /\
   (!p q. K4LRaxiom ((p <-> q) --> q --> p)) /\
   (!p q. K4LRaxiom ((p --> q) --> (q --> p) --> (p <-> q))) /\
   K4LRaxiom (True <-> False --> False) /\
   (!p. K4LRaxiom (Not p <-> p --> False)) /\
   (!p q. K4LRaxiom (p && q <-> (p --> q --> False) --> False)) /\
   (!p q. K4LRaxiom (p || q <-> Not(Not p && Not q))) /\
   (!p q. K4LRaxiom (Box (p --> q) --> Box p --> Box q)) /\
   (!p. K4LRaxiom (Box p --> Box (Box p)))`;;

(* ------------------------------------------------------------------------- *)
(* Rules.                                                                    *)
(* ------------------------------------------------------------------------- *)

let K4LRproves_RULES,K4LRproves_INDUCT,K4LRproves_CASES =
  new_inductive_definition
  `(!p. K4LRaxiom p ==> |~ p) /\
   (!p q. |~ (p --> q) /\ |~ p ==> |~ q) /\
   (!p. |~ p ==> |~ (Box p)) /\
   (!p . |~ (Box p --> p) ==> |~ p)`;;

(* ------------------------------------------------------------------------- *)
(* Propositional lemmas.                                                     *)
(* ------------------------------------------------------------------------- *)

let K4LR_axiom_addimp = Miz3_inline.prove
 (`!p q. |~ (p --> (q --> p))`,
  ("@binding:GL/k4lr.ml:36:4:K4LR_axiom_addimp:0", {miz|forall p q. |~ (p --> q --> p) by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_distribimp = Miz3_inline.prove
 (`!p q r. |~ ((p --> q --> r) --> (p --> q) --> (p --> r))`,
  ("@binding:GL/k4lr.ml:40:4:K4LR_axiom_distribimp:0", {miz|forall p q r. |~ ((p --> q --> r) --> (p --> q) --> p --> r) by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_doubleneg = Miz3_inline.prove
 (`!p. |~ (((p --> False) --> False) --> p)`,
  ("@binding:GL/k4lr.ml:44:4:K4LR_axiom_doubleneg:0", {miz|forall p. |~ (((p --> False) --> False) --> p) by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_iffimp1 = Miz3_inline.prove
 (`!p q. |~ ((p <-> q) --> p --> q)`,
  ("@binding:GL/k4lr.ml:48:4:K4LR_axiom_iffimp1:0", {miz|forall p q. |~ ((p <-> q) --> p --> q) by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_iffimp2 = Miz3_inline.prove
 (`!p q. |~ ((p <-> q) --> q --> p)`,
  ("@binding:GL/k4lr.ml:52:4:K4LR_axiom_iffimp2:0", {miz|forall p q. |~ ((p <-> q) --> q --> p) by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_impiff = Miz3_inline.prove
 (`!p q. |~ ((p --> q) --> (q --> p) --> (p <-> q))`,
  ("@binding:GL/k4lr.ml:56:4:K4LR_axiom_impiff:0", {miz|forall p q. |~ ((p --> q) --> (q --> p) --> (p <-> q)) by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_true = Miz3_inline.prove
 (`|~ (True <-> (False --> False))`,
  ("@binding:GL/k4lr.ml:60:4:K4LR_axiom_true:0", {miz||~ (True <-> False --> False) by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_not = Miz3_inline.prove
 (`!p. |~ (Not p <-> (p --> False))`,
  ("@binding:GL/k4lr.ml:64:4:K4LR_axiom_not:0", {miz|forall p. |~ (Not p <-> p --> False) by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_and = Miz3_inline.prove
 (`!p q. |~ ((p && q) <-> (p --> q --> False) --> False)`,
  ("@binding:GL/k4lr.ml:68:4:K4LR_axiom_and:0", {miz|forall p q. |~ (p && q <-> (p --> q --> False) --> False) by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_or = Miz3_inline.prove
 (`!p q. |~ ((p || q) <-> Not(Not p && Not q))`,
  ("@binding:GL/k4lr.ml:72:4:K4LR_axiom_or:0", {miz|forall p q. |~ (p || q <-> Not (Not p && Not q)) by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_boximp = Miz3_inline.prove
 (`!p q. |~ (Box (p --> q) --> Box p --> Box q)`,
  ("@binding:GL/k4lr.ml:76:4:K4LR_axiom_boximp:0", {miz|forall p q. |~ (Box (p --> q) --> Box p --> Box q) by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_4 = Miz3_inline.prove
 (`!p. |~ (Box p --> Box (Box p))`,
  ("@binding:GL/k4lr.ml:80:4:K4LR_axiom_4:0", {miz|forall p. |~ (Box p --> Box Box p) by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_modusponens = Miz3_inline.prove
 (`!p. |~ (p --> q) /\ |~ p ==> |~ q`,
  ("@binding:GL/k4lr.ml:84:4:K4LR_modusponens:0", {miz|parameter q be form;
forall p. |~ (p --> q) /\ |~ p ==> |~ q by MESON_TAC [K4LRproves_RULES];
|miz}));;

let K4LR_necessitation = Miz3_inline.prove
 (`!p. |~ p ==> |~ (Box p)`,
  ("@binding:GL/k4lr.ml:88:4:K4LR_necessitation:0", {miz|forall p. |~ p ==> |~ (Box p) by MESON_TAC [K4LRproves_RULES];
|miz}));;

let K4LR_lobrule = Miz3_inline.prove
 (`!p. |~ (Box p --> p) ==> |~ p`,
 ("@binding:GL/k4lr.ml:92:4:K4LR_lobrule:0", {miz|forall p. |~ (Box p --> p) ==> |~ p by MESON_TAC [K4LRproves_RULES];
|miz}));;

let K4LR_iff_imp1 = Miz3_inline.prove
 (`!p q. |~ (p <-> q) ==> |~ (p --> q)`,
  ("@binding:GL/k4lr.ml:96:4:K4LR_iff_imp1:0", {miz|forall p q. |~ (p <-> q) ==> |~ (p --> q) by MESON_TAC [K4LR_modusponens; K4LR_axiom_iffimp1];
|miz}));;

let K4LR_iff_imp2 = Miz3_inline.prove
 (`!p q. |~ (p <-> q) ==> |~ (q --> p)`,
  ("@binding:GL/k4lr.ml:100:4:K4LR_iff_imp2:0", {miz|forall p q. |~ (p <-> q) ==> |~ (q --> p) by MESON_TAC [K4LR_modusponens; K4LR_axiom_iffimp2];
|miz}));;

let K4LR_imp_antisym = Miz3_inline.prove
 (`!p q. |~ (p --> q) /\ |~ (q --> p) ==> |~ (p <-> q)`,
  ("@binding:GL/k4lr.ml:104:4:K4LR_imp_antisym:0", {miz|forall p q. |~ (p --> q) /\ |~ (q --> p) ==> |~ (p <-> q) by MESON_TAC [K4LR_modusponens; K4LR_axiom_impiff];
|miz}));;

let K4LR_add_assum = Miz3_inline.prove
 (`!p q. |~ q ==> |~ (p --> q)`,
  ("@binding:GL/k4lr.ml:108:4:K4LR_add_assum:0", {miz|forall p q. |~ q ==> |~ (p --> q) by MESON_TAC [K4LR_modusponens; K4LR_axiom_addimp];
|miz}));;

let K4LR_imp_refl_th = Miz3_inline.prove
 (`!p. |~ (p --> p)`,
  ("@binding:GL/k4lr.ml:112:4:K4LR_imp_refl_th:0", {miz|forall p. |~ (p --> p) by MESON_TAC [K4LR_modusponens; K4LR_axiom_distribimp; K4LR_axiom_addimp];
|miz}));;

let K4LR_imp_add_assum = Miz3_inline.prove
 (`!p q r. |~ (q --> r) ==> |~ ((p --> q) --> (p --> r))`,
  ("@binding:GL/k4lr.ml:116:4:K4LR_imp_add_assum:0", {miz|forall p q r. |~ (q --> r) ==> |~ ((p --> q) --> p --> r) by MESON_TAC [K4LR_modusponens; K4LR_axiom_distribimp; K4LR_add_assum];
|miz}));;

let K4LR_imp_unduplicate = Miz3_inline.prove
 (`!p q. |~ (p --> p --> q) ==> |~ (p --> q)`,
  ("@binding:GL/k4lr.ml:120:4:K4LR_imp_unduplicate:0", {miz|forall p q. |~ (p --> p --> q) ==> |~ (p --> q) by MESON_TAC [K4LR_modusponens; K4LR_axiom_distribimp; K4LR_imp_refl_th];
|miz}));;

let K4LR_imp_trans = Miz3_inline.prove
 (`!p q. |~ (p --> q) /\ |~ (q --> r) ==> |~ (p --> r)`,
  ("@binding:GL/k4lr.ml:124:4:K4LR_imp_trans:0", {miz|parameter r be form;
forall p q. |~ (p --> q) /\ |~ (q --> r) ==> |~ (p --> r) by MESON_TAC [K4LR_modusponens; K4LR_imp_add_assum];
|miz}));;

let K4LR_imp_swap = Miz3_inline.prove
 (`!p q r. |~ (p --> q --> r) ==> |~ (q --> p --> r)`,
  ("@binding:GL/k4lr.ml:128:4:K4LR_imp_swap:0", {miz|forall p q r. |~ (p --> q --> r) ==> |~ (q --> p --> r) by MESON_TAC
  [K4LR_imp_trans;
  K4LR_axiom_addimp;
  K4LR_modusponens;
  K4LR_axiom_distribimp];
|miz}));;

let K4LR_imp_trans_chain_2 = Miz3_inline.prove
 (`!p q1 q2 r. |~ (p --> q1) /\ |~ (p --> q2) /\ |~ (q1 --> q2 --> r)
               ==> |~ (p --> r)`,
  ("@binding:GL/k4lr.ml:133:4:K4LR_imp_trans_chain_2:0", {miz|forall p q1 q2 r.
    |~ (p --> q1) /\ |~ (p --> q2) /\ |~ (q1 --> q2 --> r)
    ==> |~ (p --> r) by ASM_MESON_TAC [K4LR_imp_trans; K4LR_imp_swap; K4LR_imp_unduplicate];
|miz}));;

let K4LR_imp_trans_th = Miz3_inline.prove
 (`!p q r. |~ ((q --> r) --> (p --> q) --> (p --> r))`,
  ("@binding:GL/k4lr.ml:138:4:K4LR_imp_trans_th:0", {miz|forall p q r. |~ ((q --> r) --> (p --> q) --> p --> r) by MESON_TAC [K4LR_imp_trans; K4LR_axiom_addimp; K4LR_axiom_distribimp];
|miz}));;

let K4LR_imp_add_concl = Miz3_inline.prove
 (`!p q r. |~ (p --> q) ==> |~ ((q --> r) --> (p --> r))`,
  ("@binding:GL/k4lr.ml:142:4:K4LR_imp_add_concl:0", {miz|forall p q r. |~ (p --> q) ==> |~ ((q --> r) --> p --> r) by MESON_TAC [K4LR_modusponens; K4LR_imp_swap; K4LR_imp_trans_th];
|miz}));;

let K4LR_imp_trans2 = Miz3_inline.prove
 (`!p q r s. |~ (p --> q --> r) /\ |~ (r --> s) ==> |~ (p --> q --> s)`,
  ("@binding:GL/k4lr.ml:146:4:K4LR_imp_trans2:0", {miz|forall p q r s.
    |~ (p --> q --> r) /\ |~ (r --> s) ==> |~ (p --> q --> s) by MESON_TAC [K4LR_imp_add_assum; K4LR_modusponens; K4LR_imp_trans_th];
|miz}));;

let K4LR_imp_swap_th = Miz3_inline.prove
 (`!p q r. |~ ((p --> q --> r) --> (q --> p --> r))`,
  ("@binding:GL/k4lr.ml:150:4:K4LR_imp_swap_th:0", {miz|forall p q r. |~ ((p --> q --> r) --> q --> p --> r) by MESON_TAC
  [K4LR_imp_trans;
  K4LR_axiom_distribimp;
  K4LR_imp_add_concl;
  K4LR_axiom_addimp];
|miz}));;

let K4LR_contrapos = Miz3_inline.prove
 (`!p q. |~ (p --> q) ==> |~ (Not q --> Not p)`,
  ("@binding:GL/k4lr.ml:155:4:K4LR_contrapos:0", {miz|forall p q. |~ (p --> q) ==> |~ (Not q --> Not p) by MESON_TAC
  [K4LR_imp_trans;
  K4LR_iff_imp1;
  K4LR_axiom_not;
  K4LR_imp_add_concl;
  K4LR_iff_imp2];
|miz}));;

let K4LR_imp_truefalse_th = Miz3_inline.prove
 (`!p q. |~ ((q --> False) --> p --> (p --> q) --> False)`,
  ("@binding:GL/k4lr.ml:160:4:K4LR_imp_truefalse_th:0", {miz|forall p q. |~ ((q --> False) --> p --> (p --> q) --> False) by MESON_TAC [K4LR_imp_trans; K4LR_imp_trans_th; K4LR_imp_swap_th];
|miz}));;

let K4LR_imp_insert = Miz3_inline.prove
 (`!p q r. |~ (p --> r) ==> |~ (p --> q --> r)`,
  ("@binding:GL/k4lr.ml:164:4:K4LR_imp_insert:0", {miz|forall p q r. |~ (p --> r) ==> |~ (p --> q --> r) by MESON_TAC [K4LR_imp_trans; K4LR_axiom_addimp];
|miz}));;

let K4LR_imp_mono_th = Miz3_inline.prove
 (`|~ ((p' --> p) --> (q --> q') --> (p --> q) --> (p' --> q'))`,
  ("@binding:GL/k4lr.ml:168:4:K4LR_imp_mono_th:0", {miz|parameter p q p' q' be form;
|~ ((p' --> p) --> (q --> q') --> (p --> q) --> p' --> q') by MESON_TAC [K4LR_imp_trans; K4LR_imp_swap; K4LR_imp_trans_th];
|miz}));;

let K4LR_ex_falso_th = Miz3_inline.prove
 (`!p. |~ (False --> p)`,
  ("@binding:GL/k4lr.ml:172:4:K4LR_ex_falso_th:0", {miz|forall p. |~ (False --> p) by MESON_TAC [K4LR_imp_trans; K4LR_axiom_addimp; K4LR_axiom_doubleneg];
|miz}));;

let K4LR_ex_falso = Miz3_inline.prove
 (`!p. |~ False ==> |~ p`,
  ("@binding:GL/k4lr.ml:176:4:K4LR_ex_falso:0", {miz|forall p. |~ False ==> |~ p by MESON_TAC [K4LR_ex_falso_th; K4LR_modusponens];
|miz}));;

let K4LR_imp_contr_th = Miz3_inline.prove
 (`!p q. |~ ((p --> False) --> (p --> q))`,
  ("@binding:GL/k4lr.ml:180:4:K4LR_imp_contr_th:0", {miz|forall p q. |~ ((p --> False) --> p --> q) by MESON_TAC [K4LR_imp_add_assum; K4LR_ex_falso_th];
|miz}));;

let K4LR_contrad = Miz3_inline.prove
 (`!p. |~ ((p --> False) --> p) ==> |~ p`,
  ("@binding:GL/k4lr.ml:184:4:K4LR_contrad:0", {miz|forall p. |~ ((p --> False) --> p) ==> |~ p by MESON_TAC
  [K4LR_modusponens;
  K4LR_axiom_distribimp;
  K4LR_imp_refl_th;
  K4LR_axiom_doubleneg];
|miz}));;

let K4LR_bool_cases = Miz3_inline.prove
 (`!p q. |~ (p --> q) /\ |~ ((p --> False) --> q) ==> |~ q`,
  ("@binding:GL/k4lr.ml:189:4:K4LR_bool_cases:0", {miz|forall p q. |~ (p --> q) /\ |~ ((p --> False) --> q) ==> |~ q by MESON_TAC [K4LR_contrad; K4LR_imp_trans; K4LR_imp_add_concl];
|miz}));;

let K4LR_imp_false_rule = Miz3_inline.prove
 (`!p q r. |~ ((q --> False) --> p --> r)
           ==> |~ (((p --> q) --> False) --> r)`,
  ("@binding:GL/k4lr.ml:193:4:K4LR_imp_false_rule:0", {miz|!p q r.
    |~ ((q --> False) --> p --> r) ==> |~ (((p --> q) --> False) --> r) [1] by MESON_TAC
  [K4LR_imp_add_concl;
  K4LR_imp_add_assum;
  K4LR_ex_falso_th;
  K4LR_axiom_addimp;
  K4LR_imp_swap;
  K4LR_imp_trans;
  K4LR_axiom_doubleneg;
  K4LR_imp_unduplicate];
|miz}));;

let K4LR_imp_true_rule = Miz3_inline.prove
 (`!p q r. |~ ((p --> False) --> r) /\ |~ (q --> r)
           ==> |~ ((p --> q) --> r)`,
  ("@binding:GL/k4lr.ml:200:4:K4LR_imp_true_rule:0", {miz|forall p q r.
    |~ ((p --> False) --> r) /\ |~ (q --> r) ==> |~ ((p --> q) --> r) by MESON_TAC
  [K4LR_imp_insert;
  K4LR_imp_swap;
  K4LR_modusponens;
  K4LR_imp_trans_th;
  K4LR_bool_cases];
|miz}));;

let K4LR_truth_th = Miz3_inline.prove
 (`|~ True`,
  ("@binding:GL/k4lr.ml:206:4:K4LR_truth_th:0", {miz||~ True by MESON_TAC
  [K4LR_modusponens; K4LR_axiom_true; K4LR_imp_refl_th; K4LR_iff_imp2];
|miz}));;

let K4LR_and_left_th = Miz3_inline.prove
 (`!p q. |~ (p && q --> p)`,
  ("@binding:GL/k4lr.ml:211:4:K4LR_and_left_th:0", {miz|forall p q. |~ (p && q --> p) by MESON_TAC
  [K4LR_imp_add_assum;
  K4LR_axiom_addimp;
  K4LR_imp_trans;
  K4LR_imp_add_concl;
  K4LR_axiom_doubleneg;
  K4LR_imp_trans;
  K4LR_iff_imp1;
  K4LR_axiom_and];
|miz}));;

let K4LR_and_right_th = Miz3_inline.prove
 (`!p q. |~ (p && q --> q)`,
  ("@binding:GL/k4lr.ml:217:4:K4LR_and_right_th:0", {miz|forall p q. |~ (p && q --> q) by MESON_TAC
  [K4LR_axiom_addimp;
  K4LR_imp_trans;
  K4LR_imp_add_concl;
  K4LR_axiom_doubleneg;
  K4LR_iff_imp1;
  K4LR_axiom_and];
|miz}));;

let K4LR_and_pair_th = Miz3_inline.prove
 (`!p q. |~ (p --> q --> p && q)`,
  ("@binding:GL/k4lr.ml:222:4:K4LR_and_pair_th:0", {miz|forall p q. |~ (p --> q --> p && q) by MESON_TAC
  [K4LR_iff_imp2;
  K4LR_axiom_and;
  K4LR_imp_swap_th;
  K4LR_imp_add_assum;
  K4LR_imp_trans2;
  K4LR_modusponens;
  K4LR_imp_swap;
  K4LR_imp_refl_th];
|miz}));;

let K4LR_and = Miz3_inline.prove
 (`!p q. |~ (p && q) <=> |~ p /\ |~ q`,
  ("@binding:GL/k4lr.ml:228:4:K4LR_and:0", {miz|forall p q. |~ (p && q) <=> |~ p /\ |~ q by MESON_TAC
  [K4LR_and_left_th; K4LR_and_right_th; K4LR_and_pair_th; K4LR_modusponens];
|miz}));;

let K4LR_and_elim = Miz3_inline.prove
 (`!p q r. |~ (r --> p && q) ==> |~ (r --> q)  /\ |~ (r --> p)`,
  ("@binding:GL/k4lr.ml:233:4:K4LR_and_elim:0", {miz|forall p q r. |~ (r --> p && q) ==> |~ (r --> q) /\ |~ (r --> p) by MESON_TAC [K4LR_and_left_th; K4LR_and_right_th; K4LR_imp_trans];
|miz}));;

let K4LR_shunt = Miz3_inline.prove
 (`!p q r. |~ (p && q --> r) ==> |~ (p --> q --> r)`,
  ("@binding:GL/k4lr.ml:237:4:K4LR_shunt:0", {miz|forall p q r. |~ (p && q --> r) ==> |~ (p --> q --> r) by MESON_TAC [K4LR_modusponens; K4LR_imp_add_assum; K4LR_and_pair_th];
|miz}));;

let K4LR_ante_conj = Miz3_inline.prove
 (`!p q r. |~ (p --> q --> r) ==> |~ (p && q --> r)`,
  ("@binding:GL/k4lr.ml:241:4:K4LR_ante_conj:0", {miz|forall p q r. |~ (p --> q --> r) ==> |~ (p && q --> r) by MESON_TAC [K4LR_imp_trans_chain_2; K4LR_and_left_th; K4LR_and_right_th];
|miz}));;

let K4LR_modusponens_th = Miz3_inline.prove
 (`!p q. |~ ((p --> q) && p --> q)`,
  ("@binding:GL/k4lr.ml:245:4:K4LR_modusponens_th:0", {miz|forall p q. |~ ((p --> q) && p --> q) by MESON_TAC [K4LR_imp_refl_th; K4LR_ante_conj];
|miz}));;

let K4LR_not_not_false_th = Miz3_inline.prove
 (`!p. |~ ((p --> False) --> False <-> p)`,
  ("@binding:GL/k4lr.ml:249:4:K4LR_not_not_false_th:0", {miz|forall p. |~ ((p --> False) --> False <-> p) by MESON_TAC
  [K4LR_imp_antisym; K4LR_axiom_doubleneg; K4LR_imp_swap; K4LR_imp_refl_th];
|miz}));;

let K4LR_iff_sym = Miz3_inline.prove
 (`!p q. |~ (p <-> q) <=> |~ (q <-> p)`,
  ("@binding:GL/k4lr.ml:254:4:K4LR_iff_sym:0", {miz|forall p q. |~ (p <-> q) <=> |~ (q <-> p) by MESON_TAC [K4LR_iff_imp1; K4LR_iff_imp2; K4LR_imp_antisym];
|miz}));;

let K4LR_iff_trans = Miz3_inline.prove
 (`!p q r. |~ (p <-> q) /\ |~ (q <-> r) ==> |~ (p <-> r)`,
  ("@binding:GL/k4lr.ml:258:4:K4LR_iff_trans:0", {miz|forall p q r. |~ (p <-> q) /\ |~ (q <-> r) ==> |~ (p <-> r) by MESON_TAC [K4LR_iff_imp1; K4LR_iff_imp2; K4LR_imp_trans; K4LR_imp_antisym];
|miz}));;

let K4LR_not_not_th = Miz3_inline.prove
 (`!p. |~ (Not (Not p) <-> p)`,
  ("@binding:GL/k4lr.ml:262:4:K4LR_not_not_th:0", {miz|forall p. |~ (Not Not p <-> p) by MESON_TAC
  [K4LR_iff_trans;
  K4LR_not_not_false_th;
  K4LR_axiom_not;
  K4LR_imp_antisym;
  K4LR_imp_add_concl;
  K4LR_iff_imp1;
  K4LR_iff_imp2];
|miz}));;

let K4LR_contrapos_eq = Miz3_inline.prove
 (`!p q. |~ (Not p --> Not q) <=> |~ (q --> p)`,
  ("@binding:GL/k4lr.ml:268:4:K4LR_contrapos_eq:0", {miz|forall p q. |~ (Not p --> Not q) <=> |~ (q --> p) by MESON_TAC
  [K4LR_contrapos;
  K4LR_not_not_th;
  K4LR_iff_imp1;
  K4LR_iff_imp2;
  K4LR_imp_trans];
|miz}));;

let K4LR_or_left_th = Miz3_inline.prove
 (`!p q. |~ (q --> p || q)`,
  ("@binding:GL/k4lr.ml:273:4:K4LR_or_left_th:0", {miz|forall p q. |~ (q --> p || q) by MESON_TAC
  [K4LR_imp_trans;
  K4LR_not_not_th;
  K4LR_iff_imp2;
  K4LR_and_right_th;
  K4LR_contrapos;
  K4LR_axiom_or];
|miz}));;

let K4LR_or_right_th = Miz3_inline.prove
 (`!p q. |~ (p --> p || q)`,
  ("@binding:GL/k4lr.ml:278:4:K4LR_or_right_th:0", {miz|forall p q. |~ (p --> p || q) by MESON_TAC
  [K4LR_imp_trans;
  K4LR_not_not_th;
  K4LR_iff_imp2;
  K4LR_and_left_th;
  K4LR_contrapos;
  K4LR_axiom_or];
|miz}));;

let K4LR_ante_disj = Miz3_inline.prove
 (`!p q r. |~ (p --> r) /\ |~ (q --> r) ==> |~ (p || q --> r)`,
  ("@binding:GL/k4lr.ml:283:4:K4LR_ante_disj:0", {miz|forall p q r. |~ (p --> r) /\ |~ (q --> r) ==> |~ (p || q --> r)
proof
  let p q r be form;
  |~ (Not r --> Not p) /\ |~ (Not r --> Not q)
  ==> |~ (Not r --> Not (p || q)) [sufficient] by MESON_TAC
    [K4LR_imp_trans;
    K4LR_imp_trans_chain_2;
    K4LR_and_pair_th;
    K4LR_contrapos_eq;
    K4LR_not_not_th;
    K4LR_axiom_or;
    K4LR_iff_imp1;
    K4LR_iff_imp2;
    K4LR_imp_trans];
qed by ONCE_REWRITE_TAC [GSYM K4LR_contrapos_eq], sufficient;
|miz}));;

let K4LR_iff_def_th = Miz3_inline.prove
 (`!p q. |~ ((p <-> q) <-> (p --> q) && (q --> p))`,
  ("@binding:GL/k4lr.ml:290:4:K4LR_iff_def_th:0", {miz|forall p q. |~ ((p <-> q) <-> (p --> q) && (q --> p)) by MESON_TAC
  [K4LR_imp_antisym;
  K4LR_imp_trans_chain_2;
  K4LR_axiom_iffimp1;
  K4LR_axiom_iffimp2;
  K4LR_and_pair_th;
  K4LR_axiom_impiff;
  K4LR_imp_trans_chain_2;
  K4LR_and_left_th;
  K4LR_and_right_th];
|miz}));;

let K4LR_iff_refl_th = Miz3_inline.prove
 (`!p. |~ (p <-> p)`,
  ("@binding:GL/k4lr.ml:296:4:K4LR_iff_refl_th:0", {miz|forall p. |~ (p <-> p) by MESON_TAC [K4LR_imp_antisym; K4LR_imp_refl_th];
|miz}));;

let K4LR_imp_box = Miz3_inline.prove
 (`!p q. |~ (p --> q) ==> |~ (Box p --> Box q)`,
  ("@binding:GL/k4lr.ml:300:4:K4LR_imp_box:0", {miz|forall p q. |~ (p --> q) ==> |~ (Box p --> Box q) by MESON_TAC [K4LR_modusponens; K4LR_necessitation; K4LR_axiom_boximp];
|miz}));;

let K4LR_box_moduspones = Miz3_inline.prove
 (`!p q. |~ (p --> q) /\ |~ (Box p) ==> |~ (Box q)`,
  ("@binding:GL/k4lr.ml:304:4:K4LR_box_moduspones:0", {miz|forall p q. |~ (p --> q) /\ |~ (Box p) ==> |~ (Box q) by MESON_TAC [K4LR_imp_box; K4LR_modusponens];
|miz}));;

let K4LR_box_and = Miz3_inline.prove
 (`!p q. |~ (Box(p && q)) ==> |~ (Box p && Box q)`,
  ("@binding:GL/k4lr.ml:308:4:K4LR_box_and:0", {miz|forall p q. |~ (Box (p && q)) ==> |~ (Box p && Box q) by MESON_TAC
  [K4LR_and_left_th;
  K4LR_and_right_th;
  K4LR_imp_box;
  K4LR_box_moduspones;
  K4LR_and];
|miz}));;

 let K4LR_box_and_inv = Miz3_inline.prove
  (`!p q. |~ (Box p && Box q) ==> |~ (Box (p && q))`,
   ("@binding:GL/k4lr.ml:313:5:K4LR_box_and_inv:0", {miz|forall p q. |~ (Box p && Box q) ==> |~ (Box (p && q)) by MESON_TAC
  [K4LR_and_pair_th;
  K4LR_imp_box;
  K4LR_axiom_boximp;
  K4LR_imp_trans;
  K4LR_ante_conj;
  K4LR_modusponens];
|miz}));;

let K4LR_and_comm = Miz3_inline.prove
 (`!p q . |~ (p && q) <=> |~ (q && p)`,
  ("@binding:GL/k4lr.ml:318:4:K4LR_and_comm:0", {miz|forall p q. |~ (p && q) <=> |~ (q && p) by MESON_TAC [K4LR_and];
|miz}));;

let K4LR_and_assoc = Miz3_inline.prove
 (`!p q r. |~ ((p && q) && r) <=> |~ (p && (q && r))`,
  ("@binding:GL/k4lr.ml:322:4:K4LR_and_assoc:0", {miz|forall p q r. |~ ((p && q) && r) <=> |~ (p && q && r) by MESON_TAC [K4LR_and];
|miz}));;

let K4LR_disj_imp = Miz3_inline.prove
 (`!p q r. |~ (p || q --> r) <=> |~ (p --> r) /\ |~ (q --> r)`,
  ("@binding:GL/k4lr.ml:326:4:K4LR_disj_imp:0", {miz|forall p q r. |~ (p || q --> r) <=> |~ (p --> r) /\ |~ (q --> r) by MESON_TAC [K4LR_ante_disj; K4LR_or_right_th; K4LR_or_left_th; K4LR_imp_trans];
|miz}));;

let K4LR_or_elim = Miz3_inline.prove
 (`!p q r. |~ (p || q) /\ |~ (p --> r) /\ |~ (q --> r) ==> |~ r`,
  ("@binding:GL/k4lr.ml:331:4:K4LR_or_elim:0", {miz|forall p q r. |~ (p || q) /\ |~ (p --> r) /\ |~ (q --> r) ==> |~ r by MESON_TAC [K4LR_disj_imp; K4LR_modusponens];
|miz}));;

let K4LR_or_comm = Miz3_inline.prove
 (`!p q . |~ (p || q) <=> |~ (q || p)`,
  ("@binding:GL/k4lr.ml:335:4:K4LR_or_comm:0", {miz|forall p q. |~ (p || q) <=> |~ (q || p) by MESON_TAC
  [K4LR_or_right_th; K4LR_or_left_th; K4LR_modusponens; K4LR_disj_imp];
|miz}));;

let K4LR_or_assoc = Miz3_inline.prove
 (`!p q r. |~ ((p || q) || r) <=> |~ (p || (q || r))`,
  ("@binding:GL/k4lr.ml:340:4:K4LR_or_assoc:0", {miz|forall p q r. |~ ((p || q) || r) <=> |~ (p || q || r) by MESON_TAC
  [K4LR_or_right_th; K4LR_or_left_th; K4LR_modusponens; K4LR_disj_imp];
|miz}));;

let K4LR_or_intror = Miz3_inline.prove
 (`!p q. |~ q ==> |~ (p || q)`,
  ("@binding:GL/k4lr.ml:345:4:K4LR_or_intror:0", {miz|forall p q. |~ q ==> |~ (p || q) by MESON_TAC [K4LR_or_left_th; K4LR_modusponens];
|miz}));;

let K4LR_or_introl = Miz3_inline.prove
 (`!p q. |~ p ==> |~ (p || q)`,
  ("@binding:GL/k4lr.ml:349:4:K4LR_or_introl:0", {miz|forall p q. |~ p ==> |~ (p || q) by MESON_TAC [K4LR_or_right_th; K4LR_modusponens];
|miz}));;

let K4LR_or_transl = Miz3_inline.prove
 (`!p q r. |~ (p --> q) ==> |~ (p --> q || r)`,
  ("@binding:GL/k4lr.ml:353:4:K4LR_or_transl:0", {miz|forall p q r. |~ (p --> q) ==> |~ (p --> q || r) by MESON_TAC [K4LR_or_right_th; K4LR_imp_trans];
|miz}));;

let K4LR_or_transr = Miz3_inline.prove
 (`!p q r. |~ (p --> r) ==> |~ (p --> q || r)`,
  ("@binding:GL/k4lr.ml:357:4:K4LR_or_transr:0", {miz|forall p q r. |~ (p --> r) ==> |~ (p --> q || r) by MESON_TAC [K4LR_or_left_th; K4LR_imp_trans];
|miz}));;

let K4LR_frege = Miz3_inline.prove
 (`!p q r. |~ (p --> q --> r) /\ |~ (p --> q) ==> |~ (p --> r)`,
  ("@binding:GL/k4lr.ml:361:4:K4LR_frege:0", {miz|forall p q r. |~ (p --> q --> r) /\ |~ (p --> q) ==> |~ (p --> r) by MESON_TAC
  [K4LR_axiom_distribimp; K4LR_modusponens; K4LR_shunt; K4LR_ante_conj];
|miz}));;

let K4LR_and_intro = Miz3_inline.prove
 (`!p q r. |~ (p --> q) /\ |~ (p --> r) ==> |~ (p --> q && r)`,
  ("@binding:GL/k4lr.ml:366:4:K4LR_and_intro:0", {miz|forall p q r. |~ (p --> q) /\ |~ (p --> r) ==> |~ (p --> q && r) by MESON_TAC [K4LR_and_pair_th; K4LR_imp_trans_chain_2];
|miz}));;

let K4LR_not_def = Miz3_inline.prove
 (`!p. |~ (Not p) <=> |~ (p --> False)`,
   ("@binding:GL/k4lr.ml:370:4:K4LR_not_def:0", {miz|forall p. |~ (Not p) <=> |~ (p --> False) by MESON_TAC [K4LR_axiom_not; K4LR_modusponens; K4LR_iff_imp1; K4LR_iff_imp2];
|miz}));;

let K4LR_NC = Miz3_inline.prove
 (`!p. |~ (p  && Not p) <=> |~ False`,
  ("@binding:GL/k4lr.ml:375:4:K4LR_NC:0", {miz|forall p. |~ (p && Not p) <=> |~ False by MESON_TAC [K4LR_not_def; K4LR_modusponens; K4LR_and; K4LR_ex_falso];
|miz}));;

  let K4LR_nc_th = Miz3_inline.prove
   (`!p. |~ (p && Not p --> False)`,
    ("@binding:GL/k4lr.ml:379:6:K4LR_nc_th:0", {miz|forall p. |~ (p && Not p --> False) by MESON_TAC
  [K4LR_ante_conj;
  K4LR_imp_swap;
  K4LR_axiom_not;
  K4LR_axiom_iffimp1;
  K4LR_modusponens];
|miz}));;

let K4LR_imp_clauses = Miz3_inline.prove
 (`(!p. |~ (p --> True)) /\
   (!p. |~ (p --> False) <=> |~ (Not p)) /\
   (!p. |~ (True --> p) <=> |~ p) /\
   (!p. |~ (False --> p))`,
  ("@binding:GL/k4lr.ml:384:4:K4LR_imp_clauses:0", {miz|(forall p. |~ (p --> True)) /\
(forall p. |~ (p --> False) <=> |~ (Not p)) /\
(forall p. |~ (True --> p) <=> |~ p) /\
(forall p. |~ (False --> p))
proof
  forall p. |~ (True --> p) <=> |~ p [sufficient]
  proof
    let p be form;
    |~ (True --> p) ==> |~ p [forward] by MESON_TAC [K4LR_modusponens; K4LR_truth_th];
    |~ p ==> |~ (True --> p) [backward] by MESON_TAC [K4LR_add_assum];
  qed by EQ_TAC, forward, backward;
qed by SIMP_TAC [K4LR_truth_th; K4LR_add_assum; K4LR_not_def; K4LR_ex_falso_th], sufficient;
|miz}));;

let K4LR_and_left_true_th = Miz3_inline.prove
 (`!p. |~ (True && p <-> p)`,
  ("@binding:GL/k4lr.ml:394:4:K4LR_and_left_true_th:0", {miz|forall p. |~ (True && p <-> p)
proof
  let p be form;
  |~ (True && p --> p) /\ |~ (p --> True && p) [sufficient]
  proof
    thus |~ (True && p --> p) by MATCH_ACCEPT_TAC K4LR_and_right_th;
    thus |~ (p --> True && p)
    proof
      |~ (p --> True) /\ |~ (p --> p) [sufficient2] by REWRITE_TAC [K4LR_imp_refl_th; K4LR_imp_clauses];
    qed by MATCH_MP_TAC K4LR_and_intro, sufficient2;
  end;
qed by MATCH_MP_TAC K4LR_imp_antisym, sufficient;
|miz}));;

let K4LR_or_and_distr = Miz3_inline.prove
 (`!p q r. |~ ((p || q) && r) ==> |~ ((p && r) || (q && r))`,
  ("@binding:GL/k4lr.ml:401:4:K4LR_or_and_distr:0", {miz|forall p q r. |~ ((p || q) && r) ==> |~ (p && r || q && r)
proof
  let p q r be form;
  |~ (p || q) /\ |~ r ==> |~ (p && r || q && r) [sufficient]
  proof
    assume |~ (p || q) /\ |~ r [hyp];
    exists p' q'.
        |~ (p' || q') /\
        |~ (p' --> p && r || q && r) /\
        |~ (q' --> p && r || q && r) [sufficient2]
    proof
      take p;
      take q;
      |~ (p --> p && r || q && r) /\ |~ (q --> p && r || q && r) [sufficient3]
      proof
        thus |~ (p --> p && r || q && r)
        proof
          |~ (p --> p) /\ |~ (p --> r) [sufficient7] by (REWRITE_TAC [K4LR_imp_refl_th] THEN ASM_SIMP_TAC [K4LR_add_assum]), hyp;
          |~ (p --> p && r) [sufficient6] by MATCH_MP_TAC K4LR_and_intro, sufficient7;
        qed by MATCH_MP_TAC K4LR_or_transl, sufficient6;
        thus |~ (q --> p && r || q && r)
        proof
          |~ (q --> q) /\ |~ (q --> r) [sufficient5] by (REWRITE_TAC [K4LR_imp_refl_th] THEN ASM_SIMP_TAC [K4LR_add_assum]), hyp;
          |~ (q --> q && r) [sufficient4] by MATCH_MP_TAC K4LR_and_intro, sufficient5;
        qed by MATCH_MP_TAC K4LR_or_transr, sufficient4;
      end;
    qed by ASM_REWRITE_TAC [], hyp, sufficient3;
  qed by MATCH_MP_TAC K4LR_or_elim, sufficient2;
qed by ONCE_REWRITE_TAC [K4LR_and], sufficient;
|miz}));;

let K4LR_and_or_distr = Miz3_inline.prove
 (`!p q r. |~ ((p && q) || r) ==> |~ ((p || r) && (q || r))`,
  ("@binding:GL/k4lr.ml:411:4:K4LR_and_or_distr:0", {miz|forall p q r. |~ (p && q || r) ==> |~ ((p || r) && (q || r))
proof
  let p q r be form;
  |~ (p && q || r) ==> |~ (p || r) /\ |~ (q || r) [sufficient]
  proof
    assume |~ (p && q || r) [hyp];
    thus |~ (p || r)
    proof
      |~ (p && q --> p) [sufficient9] by ASM_REWRITE_TAC [K4LR_and_left_th; K4LR_and_right_th];
      |~ (p && q --> p || r) [sufficient8] by MATCH_MP_TAC K4LR_or_transl, sufficient9;
      |~ (p && q || r) /\ |~ (p && q --> p || r) /\ |~ (r --> p || r) [sufficient7] by ASM_REWRITE_TAC [K4LR_or_left_th], hyp, sufficient8;
      exists p' q. |~ (p' || q) /\ |~ (p' --> p || r) /\ |~ (q --> p || r) [sufficient6] by MAP_EVERY EXISTS_TAC [`p && q`; `r:form`], hyp, sufficient7;
    qed by MATCH_MP_TAC K4LR_or_elim, sufficient6;
    thus |~ (q || r)
    proof
      |~ (p && q --> q) [sufficient5] by ASM_REWRITE_TAC [K4LR_and_left_th; K4LR_and_right_th];
      |~ (p && q --> q || r) [sufficient4] by MATCH_MP_TAC K4LR_or_transl, sufficient5;
      |~ (p && q || r) /\ |~ (p && q --> q || r) /\ |~ (r --> q || r) [sufficient3] by ASM_REWRITE_TAC [K4LR_or_left_th], hyp, sufficient4;
      exists p q'. |~ (p || q') /\ |~ (p --> q || r) /\ |~ (q' --> q || r) [sufficient2] by MAP_EVERY EXISTS_TAC [`p && q`; `r:form`], hyp, sufficient3;
    qed by MATCH_MP_TAC K4LR_or_elim, sufficient2;
  end;
qed by ONCE_REWRITE_TAC [K4LR_and], sufficient;
|miz}));;

let K4LR_or_and_distr_inv = Miz3_inline.prove
 (`!p q r. |~ ((p && r) || (q && r)) ==> |~ ((p || q) && r)`,
  ("@binding:GL/k4lr.ml:419:4:K4LR_or_and_distr_inv:0", {miz|forall p q r. |~ (p && r || q && r) ==> |~ ((p || q) && r)
proof
  let p q r be form;
  assume |~ (p && r || q && r) [hyp];
  |~ (p && r --> (p || q) && r) /\ |~ (q && r --> (p || q) && r) [sufficient4]
  proof
    thus |~ (p && r --> (p || q) && r)
    proof
      |~ (p && r --> p || q) /\ |~ (p && r --> r) [sufficient7]
      proof
        thus |~ (p && r --> p || q)
        proof
          |~ (p && r --> p) [sufficient8] by MATCH_ACCEPT_TAC K4LR_and_left_th;
        qed by MATCH_MP_TAC K4LR_or_transl, sufficient8;
        thus |~ (p && r --> r) by REWRITE_TAC [K4LR_and_left_th; K4LR_and_right_th];
      end;
    qed by MATCH_MP_TAC K4LR_and_intro, sufficient7;
    thus |~ (q && r --> (p || q) && r)
    proof
      |~ (q && r --> p || q) /\ |~ (q && r --> r) [sufficient5]
      proof
        thus |~ (q && r --> p || q)
        proof
          |~ (q && r --> q) [sufficient6] by MATCH_ACCEPT_TAC K4LR_and_left_th;
        qed by MATCH_MP_TAC K4LR_or_transr, sufficient6;
        thus |~ (q && r --> r) by REWRITE_TAC [K4LR_and_left_th; K4LR_and_right_th];
      end;
    qed by MATCH_MP_TAC K4LR_and_intro, sufficient5;
  end;
  |~ (p && r --> (p || q) && r) /\ |~ (q && r --> (p || q) && r) [sufficient3] by POP_ASSUM (K ALL_TAC), hyp, sufficient4;
  |~ (p && r || q && r) /\
  |~ (p && r --> (p || q) && r) /\
  |~ (q && r --> (p || q) && r) [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
  exists p' q'.
      |~ (p' || q') /\
      |~ (p' --> (p || q) && r) /\
      |~ (q' --> (p || q) && r) [sufficient] by MAP_EVERY EXISTS_TAC [`p && r`; `q && r`], hyp, sufficient2;
qed by MATCH_MP_TAC K4LR_or_elim, sufficient;
|miz}));;

let K4LR_or_and_distr_equiv = Miz3_inline.prove
 (`!p q r. |~ ((p || q) && r) <=> |~ ((p && r) || (q && r))`,
  ("@binding:GL/k4lr.ml:428:4:K4LR_or_and_distr_equiv:0", {miz|forall p q r. |~ ((p || q) && r) <=> |~ (p && r || q && r) by MESON_TAC [K4LR_or_and_distr; K4LR_or_and_distr_inv];
|miz}));;

let K4LR_and_or_distr_inv_prelim = Miz3_inline.prove
 (`!p q r. |~ ((p || r) && (q || r)) ==> |~ (q --> (p && q) || r)`,
  ("@binding:GL/k4lr.ml:432:4:K4LR_and_or_distr_inv_prelim:0", {miz|!p q r. |~ ((p || r) && (q || r)) ==> |~ (q --> p && q || r) [1]
proof
  let p q r be form;
  |~ (q || r) ==> |~ (p || r) ==> |~ (q --> p && q || r) [2]
  proof
    assume |~ (q || r) [3];
    assume |~ (p || r) [4];
    |~ (p && q --> p && q || r) [5]
      by MIZ3_HOL_CONTEXT ["qr"] (MATCH_ACCEPT_TAC K4LR_or_right_th),3;
    |~ (p --> q --> p && q || r) [6]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (MATCH_MP_TAC K4LR_shunt),3,5;
    |~ (r --> p && q || r) [7]
      by MIZ3_HOL_CONTEXT ["qr"] (MATCH_ACCEPT_TAC K4LR_or_left_th),3;
    |~ (r --> q --> p && q || r) [8]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (MATCH_MP_TAC K4LR_imp_insert),3,7;
    |~ (p --> q --> p && q || r) /\ |~ (r --> q --> p && q || r) [9]
      by MIZ3_HOL_BRANCHES ["qr"] 2 (CONJ_TAC),3,6,8;
    |~ (p || r) /\ |~ (p --> q --> p && q || r) /\ |~ (r --> q --> p && q || r) [10]
      by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (ASM_REWRITE_TAC []),4,3,9;
  qed
    by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (MATCH_MP_TAC (SPECL [parse_term "p:form"; parse_term "r:form"] K4LR_or_elim)),4,3,10;
  |~ (p || r) /\ |~ (q || r) ==> |~ (q --> p && q || r) [11]
    by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "pr qr"),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_and]),11;
|miz}));;

let K4LR_and_or_distr_inv = Miz3_inline.prove
 (`!p q r. |~ ((p || r) && (q || r)) ==> |~ ((p && q) || r)`,
  ("@binding:GL/k4lr.ml:441:4:K4LR_and_or_distr_inv:0", {miz|!p q r. |~ ((p || r) && (q || r)) ==> |~ (p && q || r) [1]
proof
  let p q r be form;
  |~ (q || r) ==> |~ (p || r) ==> |~ (p && q || r) [2]
  proof
    assume |~ (q || r) [3];
    assume |~ (p || r) [4];
    |~ (p && q --> p && q || r) [5]
      from MATCH_ACCEPT_TAC K4LR_or_right_th;
    |~ (p --> q --> p && q || r) [6]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_shunt),5;
    |~ (q --> p --> p && q || r) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_swap),6;
    |~ (r --> p && q || r) [8] from MATCH_ACCEPT_TAC K4LR_or_left_th;
    |~ (r --> p --> p && q || r) [9]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_insert),8;
    |~ (q --> p --> p && q || r) /\ |~ (r --> p --> p && q || r) [10]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),7,9;
    |~ (q || r) /\ |~ (q --> p --> p && q || r) /\ |~ (r --> p --> p && q || r) [11]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (ASM_REWRITE_TAC []),3,10;
    |~ (p --> p && q || r) [12]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (MATCH_MP_TAC (SPECL [parse_term "q:form"; parse_term "r:form"] K4LR_or_elim)),3,11;
    |~ (p --> p && q || r) /\ |~ (r --> p && q || r) [13]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (REWRITE_TAC [K4LR_or_left_th]),3,12;
    |~ (p || r) /\ |~ (p --> p && q || r) /\ |~ (r --> p && q || r) [14]
      by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (ASM_REWRITE_TAC []),4,3,13;
  qed
    by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (MATCH_MP_TAC (SPECL [parse_term "p:form"; parse_term "r:form"] K4LR_or_elim)),4,3,14;
  |~ (p || r) /\ |~ (q || r) ==> |~ (p && q || r) [15]
    by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "pr qr"),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_and]),15;
|miz}));;

let K4LR_and_or_distr_equiv = Miz3_inline.prove
 (`!p q r. |~ ((p && q) || r) <=> |~ ((p || r) && (q || r))`,
  ("@binding:GL/k4lr.ml:453:4:K4LR_and_or_distr_equiv:0", {miz|forall p q r. |~ (p && q || r) <=> |~ ((p || r) && (q || r)) by MESON_TAC [K4LR_and_or_distr; K4LR_and_or_distr_inv];
|miz}));;

let K4LR_DOUBLENEG_CL = Miz3_inline.prove
 (`!p. |~ (Not(Not p)) ==> |~ p`,
 ("@binding:GL/k4lr.ml:457:4:K4LR_DOUBLENEG_CL:0", {miz|forall p. |~ (Not Not p) ==> |~ p by MESON_TAC [K4LR_not_not_th; K4LR_modusponens; K4LR_iff_imp1; K4LR_iff_imp2];
|miz}));;

let K4LR_DOUBLENEG = Miz3_inline.prove
 (`!p. |~ p ==> |~ (Not(Not p))`,
  ("@binding:GL/k4lr.ml:461:4:K4LR_DOUBLENEG:0", {miz|forall p. |~ p ==> |~ (Not Not p) by MESON_TAC [K4LR_not_not_th; K4LR_modusponens; K4LR_iff_imp1; K4LR_iff_imp2];
|miz}));;

let K4LR_and_eq_or = Miz3_inline.prove
 (`!p q. |~ (p || q) <=> |~ (Not(Not p && Not q))`,
  ("@binding:GL/k4lr.ml:465:4:K4LR_and_eq_or:0", {miz|forall p q. |~ (p || q) <=> |~ (Not (Not p && Not q)) by MESON_TAC [K4LR_modusponens; K4LR_axiom_or; K4LR_iff_imp1; K4LR_iff_imp2];
|miz}));;

let K4LR_tnd_th = Miz3_inline.prove
 (`!p. |~ (p || Not p)`,
  ("@binding:GL/k4lr.ml:469:4:K4LR_tnd_th:0", {miz|forall p. |~ (p || Not p)
proof
  let p be form;
  |~ (Not (Not p && Not Not p)) [sufficient] by (REWRITE_TAC [K4LR_not_def] THEN MESON_TAC [K4LR_nc_th]);
qed by REWRITE_TAC [K4LR_and_eq_or], sufficient;
|miz}));;

let K4LR_iff_mp = Miz3_inline.prove
 (`!p q. |~ (p <-> q) /\ |~ p ==> |~ q`,
  ("@binding:GL/k4lr.ml:474:4:K4LR_iff_mp:0", {miz|forall p q. |~ (p <-> q) /\ |~ p ==> |~ q by MESON_TAC [K4LR_iff_imp1; K4LR_modusponens];
|miz}));;

let K4LR_and_subst = Miz3_inline.prove
 (`!p p' q q'. |~ (p <-> p') /\ |~ (q <-> q')
               ==> (|~ (p && q) <=> |~ (p' && q'))`,
  ("@binding:GL/k4lr.ml:478:4:K4LR_and_subst:0", {miz|forall p p' q q'.
    |~ (p <-> p') /\ |~ (q <-> q') ==> (|~ (p && q) <=> |~ (p' && q'))
proof
  let p p' q q' be form;
  assume |~ (p <-> p') /\ |~ (q <-> q') [hyp];
qed by (REWRITE_TAC [K4LR_and] THEN ASM_MESON_TAC [K4LR_iff_mp; K4LR_iff_sym]), hyp;
|miz}));;

let K4LR_imp_mono_th = Miz3_inline.prove
 (`!p p' q q'. |~ ((p' --> p) && (q --> q') --> (p --> q) --> (p' --> q'))`,
  ("@binding:GL/k4lr.ml:484:4:K4LR_imp_mono_th:0", {miz|forall p p' q q'.
    |~ ((p' --> p) && (q --> q') --> (p --> q) --> p' --> q')
proof
  let p p' q q' be form;
  |~ ((p' --> p) --> (q --> q') --> (p --> q) --> p' --> q') [sufficient] by MATCH_ACCEPT_TAC
    (Miz3_import_facts.get "@binding:GL/k4lr.ml:168:4:K4LR_imp_mono_th:0");
qed by MATCH_MP_TAC K4LR_ante_conj, sufficient;
|miz}));;

let K4LR_imp_mono = Miz3_inline.prove
 (`!p p' q q'. |~ (p' --> p) /\ |~ (q --> q')
               ==> |~ ((p --> q) --> (p' --> q'))`,
  ("@binding:GL/k4lr.ml:489:4:K4LR_imp_mono:0", {miz|forall p p' q q'.
    |~ (p' --> p) /\ |~ (q --> q') ==> |~ ((p --> q) --> p' --> q') by (REWRITE_TAC [GSYM K4LR_and] THEN MESON_TAC [K4LR_modusponens; K4LR_imp_mono_th]);
|miz}));;

let K4LR_iff = Miz3_inline.prove
 (`!p q. |~ (p <-> q) ==> (|~ p <=> |~ q)`,
  ("@binding:GL/k4lr.ml:495:4:K4LR_iff:0", {miz|forall p q. |~ (p <-> q) ==> (|~ p <=> |~ q) by MESON_TAC [K4LR_iff_imp1; K4LR_iff_imp2; K4LR_modusponens];
|miz}));;

let K4LR_iff_def = Miz3_inline.prove
 (`!p q. |~ (p <-> q) <=> |~ (p --> q) /\ |~ (q --> p)`,
  ("@binding:GL/k4lr.ml:499:4:K4LR_iff_def:0", {miz|forall p q. |~ (p <-> q) <=> |~ (p --> q) /\ |~ (q --> p)
proof
  let p q be form;
  |~ (p <-> q) ==> |~ (p --> q) /\ |~ (q --> p) [forward] by MESON_TAC [K4LR_iff_imp1; K4LR_iff_imp2];
  |~ (p --> q) /\ |~ (q --> p) ==> |~ (p <-> q) [backward] by MATCH_ACCEPT_TAC K4LR_imp_antisym;
qed by EQ_TAC, forward, backward;
|miz}));;

let K4LR_not_subst = Miz3_inline.prove
 (`!p q. |~ (p <-> q) ==> |~ (Not p <-> Not q)`,
  ("@binding:GL/k4lr.ml:505:4:K4LR_not_subst:0", {miz|forall p q. |~ (p <-> q) ==> |~ (Not p <-> Not q) by MESON_TAC [K4LR_iff_def; K4LR_iff_imp2; K4LR_contrapos];
|miz}));;

let K4LR_and_rigth_true_th = Miz3_inline.prove
 (`!p. |~ (p && True <-> p)`,
  ("@binding:GL/k4lr.ml:509:4:K4LR_and_rigth_true_th:0", {miz|forall p. |~ (p && True <-> p)
proof
  let p be form;
  |~ (p && True --> p) /\ |~ (p --> p && True) [sufficient]
  proof
    thus |~ (p && True --> p) by MATCH_ACCEPT_TAC K4LR_and_left_th;
    thus |~ (p --> p && True)
    proof
      |~ True [sufficient4] by MATCH_ACCEPT_TAC K4LR_truth_th;
      |~ (p --> True) [sufficient3] by MATCH_MP_TAC K4LR_add_assum, sufficient4;
      |~ (p --> p) /\ |~ (p --> True) [sufficient2] by REWRITE_TAC [K4LR_imp_refl_th], sufficient3;
    qed by MATCH_MP_TAC K4LR_and_intro, sufficient2;
  end;
qed by REWRITE_TAC [K4LR_iff_def], sufficient;
|miz}));;

let K4LR_and_comm_th = Miz3_inline.prove
 (`!p q. |~ (p && q <-> q && p)`,
  ("@binding:GL/k4lr.ml:516:4:K4LR_and_comm_th:0", {miz|forall p q. |~ (p && q <-> q && p)
proof
  forall p q. |~ (p && q --> q && p) [sufficient] by MESON_TAC [K4LR_and_intro; K4LR_and_left_th; K4LR_and_right_th];
qed by SUBGOAL_THEN `!p q. |~ (p && q --> q && p)`
  (fun th -> MESON_TAC [th; K4LR_iff_def]), sufficient;
|miz}));;

let K4LR_and_assoc_th = Miz3_inline.prove
 (`!p q r. |~ ((p && q) && r <-> p && (q && r))`,
  ("@binding:GL/k4lr.ml:522:4:K4LR_and_assoc_th:0", {miz|forall p q r. |~ ((p && q) && r <-> p && q && r)
proof
  let p q r be form;
  |~ ((p && q) && r --> p && q && r) /\
  |~ (p && q && r --> (p && q) && r) [sufficient]
  proof
    thus |~ ((p && q) && r --> p && q && r)
    proof
      |~ ((p && q) && r --> p) /\ |~ ((p && q) && r --> q && r) [sufficient3] by MESON_TAC
        [K4LR_and_left_th; K4LR_and_right_th; K4LR_imp_trans; K4LR_and_intro];
    qed by MATCH_MP_TAC K4LR_and_intro, sufficient3;
    thus |~ (p && q && r --> (p && q) && r)
    proof
      |~ (p && q && r --> p && q) /\ |~ (p && q && r --> r) [sufficient2] by MESON_TAC
        [K4LR_and_left_th; K4LR_and_right_th; K4LR_imp_trans; K4LR_and_intro];
    qed by MATCH_MP_TAC K4LR_and_intro, sufficient2;
  end;
qed by MATCH_MP_TAC K4LR_imp_antisym, sufficient;
|miz}));;

let K4LR_and_subst_th = Miz3_inline.prove
 (`!p p' q q'. |~ (p <-> p') /\ |~ (q <-> q')
               ==> |~ (p && q <-> p' && q')`,
  ("@binding:GL/k4lr.ml:529:4:K4LR_and_subst_th:0", {miz|forall p p' q q'.
    |~ (p <-> p') /\ |~ (q <-> q') ==> |~ (p && q <-> p' && q')
proof
  forall p p' q q'.
      |~ (p <-> p') /\ |~ (q <-> q') ==> |~ (p && q --> p' && q') [sufficient]
  proof
    let p p' q q' be form;
    assume |~ (p <-> p') /\ |~ (q <-> q') [hyp];
    |~ (p && q --> p') /\ |~ (p && q --> q') [sufficient2]
    proof
      thus |~ (p && q --> p')
      proof
        exists q'. |~ (p && q --> q') /\ |~ (q' --> p') [sufficient4]
        proof
          take p;
        qed by (REWRITE_TAC [K4LR_and_left_th] THEN ASM_SIMP_TAC [K4LR_iff_imp1]), hyp;
      qed by MATCH_MP_TAC K4LR_imp_trans, sufficient4;
      thus |~ (p && q --> q')
      proof
        exists q''. |~ (p && q --> q'') /\ |~ (q'' --> q') [sufficient3]
        proof
          take q;
        qed by (REWRITE_TAC [K4LR_and_right_th] THEN ASM_SIMP_TAC [K4LR_iff_imp1]), hyp;
      qed by MATCH_MP_TAC K4LR_imp_trans, sufficient3;
    end;
  qed by MATCH_MP_TAC K4LR_and_intro, sufficient2;
qed by SUBGOAL_THEN
  `!p p' q q'. |~ (p <-> p') /\ |~ (q <-> q')
                 ==> |~ (p && q --> p' && q')`
  (fun th -> MESON_TAC [th; K4LR_iff_def]), sufficient;
|miz}));;

let K4LR_imp_subst = Miz3_inline.prove
 (`!p p' q q'. |~ (p <-> p') /\ |~ (q <-> q')
               ==> |~ ((p --> q) <-> (p' --> q'))`,
  ("@binding:GL/k4lr.ml:542:4:K4LR_imp_subst:0", {miz|forall p p' q q'.
    |~ (p <-> p') /\ |~ (q <-> q') ==> |~ (p --> q <-> p' --> q') by then_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_ (then_ (REPEAT GEN_TAC) STRIP_TAC)
                    (REWRITE_TAC [K4LR_iff_def]))
                 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))))
              (SUBGOAL_THEN
                 `!p q p' q'.
                  |~ (p <-> p') /\ |~ (q <-> q')
                  ==> |~ ((p --> q) --> (p' --> q'))`
                 (fun th -> MESON_TAC [th; K4LR_iff_sym]))) (REPEAT GEN_TAC))
        STRIP_TAC) (MATCH_MP_TAC K4LR_imp_mono))
  (ASM_MESON_TAC [K4LR_iff_imp1; K4LR_iff_sym]);
|miz}));;

let K4LR_de_morgan_and_th = Miz3_inline.prove
 (`!p q. |~ (Not (p && q) <-> Not p || Not q)`,
  ("@binding:GL/k4lr.ml:554:4:K4LR_de_morgan_and_th:0", {miz|forall p q. |~ (Not (p && q) <-> Not p || Not q)
proof
  let p q be form;
  exists q'. |~ (Not (p && q) <-> q') /\ |~ (q' <-> Not p || Not q) [sufficient]
  proof
    take Not (Not Not p && Not Not q);
    thus |~ (Not (p && q) <-> Not (Not Not p && Not Not q))
    proof
      |~ (Not Not p <-> p) /\ |~ (Not Not q <-> q) [sufficient4]
      proof
        thus |~ (Not Not p <-> p) by MATCH_ACCEPT_TAC K4LR_not_not_th;
        thus |~ (Not Not q <-> q) by MATCH_ACCEPT_TAC K4LR_not_not_th;
      end;
      |~ (Not Not p && Not Not q <-> p && q) [sufficient3] by MATCH_MP_TAC K4LR_and_subst_th, sufficient4;
      |~ (p && q <-> Not Not p && Not Not q) [sufficient2] by ONCE_REWRITE_TAC [K4LR_iff_sym], sufficient3;
    qed by MATCH_MP_TAC K4LR_not_subst, sufficient2;
    thus |~ (Not (Not Not p && Not Not q) <-> Not p || Not q) by (ONCE_REWRITE_TAC [K4LR_iff_sym] THEN MATCH_ACCEPT_TAC K4LR_axiom_or);
  end;
qed by MATCH_MP_TAC K4LR_iff_trans, sufficient;
|miz}));;

let K4LR_iff_sym_th = Miz3_inline.prove
 (`!p q. |~ ((p <-> q) <-> (q <-> p))`,
  ("@binding:GL/k4lr.ml:563:4:K4LR_iff_sym_th:0", {miz|forall p q. |~ ((p <-> q) <-> q <-> p)
proof
  let p q be form;
  exists q'. |~ ((p <-> q) <-> q') /\ |~ (q' <-> q <-> p) [sufficient]
  proof
    take (p --> q) && (q --> p);
    exists q'. |~ ((q <-> p) <-> q') /\ |~ (q' <-> (p --> q) && (q --> p)) [sufficient4]
    proof
      take (q --> p) && (p --> q);
    qed by REWRITE_TAC [K4LR_iff_def_th; K4LR_and_comm_th];
    |~ ((q <-> p) <-> (p --> q) && (q --> p)) [sufficient3] by MATCH_MP_TAC K4LR_iff_trans, sufficient4;
    |~ ((p --> q) && (q --> p) <-> q <-> p) [sufficient2] by ONCE_REWRITE_TAC [K4LR_iff_sym], sufficient3;
  qed by ASM_REWRITE_TAC [K4LR_iff_def_th], sufficient2;
qed by MATCH_MP_TAC K4LR_iff_trans, sufficient;
|miz}));;

let K4LR_iff_true_th = Miz3_inline.prove
 (`(!p. |~ ((p <-> True) <-> p)) /\
   (!p. |~ ((True <-> p) <-> p))`,
  ("@binding:GL/k4lr.ml:572:4:K4LR_iff_true_th:0", {miz|(forall p. |~ ((p <-> True) <-> p)) /\
(forall p. |~ ((True <-> p) <-> p))
proof
  forall p. |~ ((p <-> True) <-> p) [fact]
  proof
    let p be form;
    |~ ((p <-> True) --> p) /\ |~ (p --> (p <-> True)) [sufficient3]
    proof
      thus |~ ((p <-> True) --> p)
      proof
        exists q. |~ ((p <-> True) --> q) /\ |~ (q --> p) [sufficient6]
        proof
          take True --> p;
          thus |~ ((p <-> True) --> True --> p) by MATCH_ACCEPT_TAC K4LR_axiom_iffimp2;
          thus |~ ((True --> p) --> p)
          proof
            exists q. |~ ((True --> p) --> q) /\ |~ (q --> p) [sufficient7]
            proof
              take (True --> p) && True;
              |~ True [sufficient11] by MATCH_ACCEPT_TAC K4LR_truth_th;
              |~ ((True --> p) --> True) [sufficient10] by MATCH_MP_TAC K4LR_add_assum, sufficient11;
              |~ ((True --> p) --> True --> p) /\ |~ ((True --> p) --> True) [sufficient9] by REWRITE_TAC [K4LR_imp_refl_th], sufficient10;
              |~ ((True --> p) --> (True --> p) && True) [sufficient8] by MATCH_MP_TAC K4LR_and_intro, sufficient9;
            qed by REWRITE_TAC [K4LR_modusponens_th], sufficient8;
          qed by MATCH_MP_TAC K4LR_imp_trans, sufficient7;
        end;
      qed by MATCH_MP_TAC K4LR_imp_trans, sufficient6;
      thus |~ (p --> (p <-> True))
      proof
        exists q. |~ (p --> q) /\ |~ (q --> (p <-> True)) [sufficient4]
        proof
          take (p --> True) && (True --> p);
          thus |~ (p --> (p --> True) && (True --> p))
          proof
            |~ (p --> p --> True) /\ |~ (p --> True --> p) [sufficient5] by (REWRITE_TAC [K4LR_axiom_addimp] THEN SIMP_TAC [K4LR_add_assum; K4LR_truth_th]);
          qed by MATCH_MP_TAC K4LR_and_intro, sufficient5;
          thus |~ ((p --> True) && (True --> p) --> (p <-> True)) by MESON_TAC [K4LR_iff_def_th; K4LR_iff_imp2];
        end;
      qed by MATCH_MP_TAC K4LR_imp_trans, sufficient4;
    end;
  qed by MATCH_MP_TAC K4LR_imp_antisym, sufficient3;
  forall p. |~ ((True <-> p) <-> p) [sufficient]
  proof
    let p be form;
    exists q. |~ ((True <-> p) <-> q) /\ |~ (q <-> p) [sufficient2]
    proof
      take p <-> True;
    qed by ASM_REWRITE_TAC
      [Miz3_import_facts.get "@binding:GL/k4lr.ml:563:4:K4LR_iff_sym_th:0"], fact;
  qed by MATCH_MP_TAC K4LR_iff_trans, sufficient2;
qed by ASM_REWRITE_TAC [], fact, sufficient;
|miz}));;

let K4LR_or_subst_th = Miz3_inline.prove
 (`!p p' q q'. |~ (p <-> p') /\ |~ (q <-> q')
               ==> |~ (p || q <-> p' || q')`,
  ("@binding:GL/k4lr.ml:594:4:K4LR_or_subst_th:0", {miz|forall p p' q q'.
    |~ (p <-> p') /\ |~ (q <-> q') ==> |~ (p || q <-> p' || q')
proof
  forall p p' q q'.
      |~ (p <-> p') /\ |~ (q <-> q') ==> |~ (p || q --> p' || q') [sufficient]
  proof
    let p p' q q' be form;
    assume |~ (p <-> p') /\ |~ (q <-> q') [hyp];
    |~ (p --> p' || q') /\ |~ (q --> p' || q') [sufficient2]
    proof
      thus |~ (p --> p' || q')
      proof
        exists q. |~ (p --> q --> p' || q') /\ |~ (p --> q) [sufficient5]
        proof
          take p';
          thus |~ (p --> p' --> p' || q')
          proof
            |~ (p' --> p' || q') [sufficient6] by MATCH_ACCEPT_TAC K4LR_or_right_th, hyp;
          qed by MATCH_MP_TAC K4LR_add_assum, sufficient6;
          thus |~ (p --> p') by ASM_SIMP_TAC [K4LR_iff_imp1], hyp;
        end;
      qed by MATCH_MP_TAC K4LR_frege, sufficient5;
      thus |~ (q --> p' || q')
      proof
        exists q''. |~ (q --> q'' --> p' || q') /\ |~ (q --> q'') [sufficient3]
        proof
          take q';
          thus |~ (q --> q' --> p' || q')
          proof
            |~ (q' --> p' || q') [sufficient4] by MATCH_ACCEPT_TAC K4LR_or_left_th, hyp;
          qed by MATCH_MP_TAC K4LR_add_assum, sufficient4;
          thus |~ (q --> q') by ASM_SIMP_TAC [K4LR_iff_imp1], hyp;
        end;
      qed by MATCH_MP_TAC K4LR_frege, sufficient3;
    end;
  qed by REWRITE_TAC [K4LR_disj_imp], sufficient2;
qed by SUBGOAL_THEN
  `!p p' q q'. |~ (p <-> p') /\ |~ (q <-> q')
                 ==> |~ (p || q --> p' || q')`
  (fun th -> MESON_TAC [th; K4LR_iff_sym; K4LR_iff_def]), sufficient;
|miz}));;

let K4LR_or_subst_right = Miz3_inline.prove
 (`!p q1 q2. |~ (q1 <-> q2) ==> |~ (p || q1 <-> p || q2)`,
  ("@binding:GL/k4lr.ml:610:4:K4LR_or_subst_right:0", {miz|forall p q1 q2. |~ (q1 <-> q2) ==> |~ (p || q1 <-> p || q2)
proof
  let p q1 q2 be form;
  assume |~ (q1 <-> q2) [hyp];
  |~ (p <-> p) /\ |~ (q1 <-> q2) [sufficient] by ASM_REWRITE_TAC [K4LR_iff_refl_th], hyp;
qed by MATCH_MP_TAC K4LR_or_subst_th, sufficient;
|miz}));;

let K4LR_or_rid_th = Miz3_inline.prove
 (`!p. |~ (p || False <-> p)`,
  ("@binding:GL/k4lr.ml:615:4:K4LR_or_rid_th:0", {miz|forall p. |~ (p || False <-> p)
proof
  let p be form;
  |~ (p || False --> p) /\ |~ (p --> p || False) [sufficient]
  proof
    thus |~ (p || False --> p) by REWRITE_TAC [K4LR_disj_imp; K4LR_imp_refl_th; K4LR_ex_falso_th];
    thus |~ (p --> p || False) by MATCH_ACCEPT_TAC K4LR_or_right_th;
  end;
qed by REWRITE_TAC [K4LR_iff_def], sufficient;
|miz}));;

let K4LR_or_lid_th = Miz3_inline.prove
 (`!p. |~ (False || p <-> p)`,
  ("@binding:GL/k4lr.ml:621:4:K4LR_or_lid_th:0", {miz|forall p. |~ (False || p <-> p)
proof
  let p be form;
  |~ (False || p --> p) /\ |~ (p --> False || p) [sufficient]
  proof
    thus |~ (False || p --> p) by REWRITE_TAC [K4LR_disj_imp; K4LR_imp_refl_th; K4LR_ex_falso_th];
    thus |~ (p --> False || p) by MATCH_ACCEPT_TAC K4LR_or_left_th;
  end;
qed by REWRITE_TAC [K4LR_iff_def], sufficient;
|miz}));;

let K4LR_or_assoc_left_th = Miz3_inline.prove
 (`!p q r. |~ (p || (q || r) --> (p || q) || r)`,
  ("@binding:GL/k4lr.ml:627:4:K4LR_or_assoc_left_th:0", {miz|forall p q r. |~ (p || q || r --> (p || q) || r)
proof
  let p q r be form;
qed by (REWRITE_TAC [K4LR_disj_imp] THEN MESON_TAC [K4LR_or_left_th; K4LR_or_right_th; K4LR_imp_trans]);
|miz}));;

let K4LR_or_assoc_right_th = Miz3_inline.prove
 (`!p q r. |~ ((p || q) || r --> p || (q || r))`,
  ("@binding:GL/k4lr.ml:632:4:K4LR_or_assoc_right_th:0", {miz|forall p q r. |~ ((p || q) || r --> p || q || r)
proof
  let p q r be form;
qed by (REWRITE_TAC [K4LR_disj_imp] THEN MESON_TAC [K4LR_or_left_th; K4LR_or_right_th; K4LR_imp_trans]);
|miz}));;

let K4LR_or_assoc_th = Miz3_inline.prove
 (`!p q r. |~ (p || (q || r) <-> (p || q) || r)`,
  ("@binding:GL/k4lr.ml:637:4:K4LR_or_assoc_th:0", {miz|forall p q r. |~ (p || q || r <-> (p || q) || r) by REWRITE_TAC [K4LR_iff_def; K4LR_or_assoc_left_th; K4LR_or_assoc_right_th];
|miz}));;

let K4LR_and_or_ldistrib_th = Miz3_inline.prove
 (`!p q r. |~ (p && (q || r) <-> p && q || p && r)`,
  ("@binding:GL/k4lr.ml:641:4:K4LR_and_or_ldistrib_th:0", {miz|forall p q r. |~ (p && (q || r) <-> p && q || p && r)
proof
  let p q r be form;
  |~ (p && (q || r) --> p && q || p && r) [branch]
  proof
    |~ (q --> p --> p && q || p && r) /\ |~ (r --> p --> p && q || p && r) [sufficient4]
    proof
      thus |~ (q --> p --> p && q || p && r)
      proof
        |~ (p && q --> p && q || p && r) [sufficient8] by MATCH_ACCEPT_TAC K4LR_or_right_th;
        |~ (p --> q --> p && q || p && r) [sufficient7] by MATCH_MP_TAC K4LR_shunt, sufficient8;
      qed by MATCH_MP_TAC K4LR_imp_swap, sufficient7;
      thus |~ (r --> p --> p && q || p && r)
      proof
        |~ (p && r --> p && q || p && r) [sufficient6] by MATCH_ACCEPT_TAC K4LR_or_left_th;
        |~ (p --> r --> p && q || p && r) [sufficient5] by MATCH_MP_TAC K4LR_shunt, sufficient6;
      qed by MATCH_MP_TAC K4LR_imp_swap, sufficient5;
    end;
    |~ (q || r --> p --> p && q || p && r) [sufficient3] by REWRITE_TAC [K4LR_disj_imp], sufficient4;
    |~ (p --> q || r --> p && q || p && r) [sufficient2] by MATCH_MP_TAC K4LR_imp_swap, sufficient3;
  qed by MATCH_MP_TAC K4LR_ante_conj, sufficient2;
  |~ (p && q --> p && (q || r)) [branch2]
  proof
    |~ (p && q --> p) /\ |~ (p && q --> q || r) [sufficient9]
    proof
      thus |~ (p && q --> p)
      proof
        |~ (p --> q --> p) [sufficient12] by MATCH_ACCEPT_TAC K4LR_axiom_addimp;
      qed by MATCH_MP_TAC K4LR_ante_conj, sufficient12;
      thus |~ (p && q --> q || r)
      proof
        |~ (q --> q || r) [sufficient11] by MATCH_ACCEPT_TAC K4LR_or_right_th;
        |~ (p --> q --> q || r) [sufficient10] by MATCH_MP_TAC K4LR_add_assum, sufficient11;
      qed by MATCH_MP_TAC K4LR_ante_conj, sufficient10;
    end;
  qed by TRY (MATCH_MP_TAC K4LR_and_intro), sufficient9;
  |~ (p && r --> p && (q || r)) [branch3]
  proof
    |~ (p && r --> p) /\ |~ (p && r --> q || r) [sufficient13]
    proof
      thus |~ (p && r --> p)
      proof
        |~ (p --> r --> p) [sufficient16] by MATCH_ACCEPT_TAC K4LR_axiom_addimp;
      qed by MATCH_MP_TAC K4LR_ante_conj, sufficient16;
      thus |~ (p && r --> q || r)
      proof
        |~ (r --> q || r) [sufficient15] by MATCH_ACCEPT_TAC K4LR_or_left_th;
        |~ (p --> r --> q || r) [sufficient14] by MATCH_MP_TAC K4LR_add_assum, sufficient15;
      qed by MATCH_MP_TAC K4LR_ante_conj, sufficient14;
    end;
  qed by TRY (MATCH_MP_TAC K4LR_and_intro), sufficient13;
  |~ (p && (q || r) --> p && q || p && r) /\
  |~ (p && q --> p && (q || r)) /\
  |~ (p && r --> p && (q || r)) [sufficient] by REPEAT CONJ_TAC, branch, branch2, branch3;
qed by REWRITE_TAC [K4LR_iff_def; K4LR_disj_imp], sufficient;
|miz}));;

let K4LR_not_true_th = Miz3_inline.prove
 (`|~ (Not True <-> False)`,
  ("@binding:GL/k4lr.ml:654:4:K4LR_not_true_th:0", {miz||~ (Not True <-> False)
proof
  exists p. |~ (p <-> Not Not True) /\ |~ p [sufficient2]
  proof
    take True;
    |~ (True <-> Not Not True) [sufficient3] by (ONCE_REWRITE_TAC [K4LR_iff_sym] THEN MATCH_ACCEPT_TAC K4LR_not_not_th);
  qed by REWRITE_TAC [K4LR_truth_th], sufficient3;
  |~ (Not Not True) [sufficient] by MATCH_MP_TAC K4LR_iff_mp, sufficient2;
qed by REWRITE_TAC [K4LR_iff_def; K4LR_ex_falso_th; GSYM K4LR_not_def], sufficient;
|miz}));;

let K4LR_and_subst_right_th = Miz3_inline.prove
 (`!p q1 q2. |~ ((q1 <-> q2) --> (p && q1 <-> p && q2))`,
  ("@binding:GL/k4lr.ml:661:4:K4LR_and_subst_right_th:0", {miz|forall p q1 q2. |~ ((q1 <-> q2) --> (p && q1 <-> p && q2))
proof
  let p q1 q2 be form;
  exists q. |~ ((q1 <-> q2) --> q) /\ |~ (q --> (p && q1 <-> p && q2)) [sufficient]
  proof
    take (p && q1 --> p && q2) && (p && q2 --> p && q1);
    thus |~ ((q1 <-> q2) --> (p && q1 --> p && q2) && (p && q2 --> p && q1))
    proof
      forall p q1 q2. |~ ((q1 <-> q2) --> p && q1 --> p && q2) [sufficient3]
      proof
        let p q1 q2 be form;
        |~ ((q1 <-> q2) && p && q1 --> p) /\ |~ ((q1 <-> q2) && p && q1 --> q2) [sufficient5]
        proof
          thus |~ ((q1 <-> q2) && p && q1 --> p) by MESON_TAC [K4LR_and_left_th; K4LR_and_right_th; K4LR_imp_trans];
          thus |~ ((q1 <-> q2) && p && q1 --> q2)
          proof
            exists q. |~ ((q1 <-> q2) && p && q1 --> q) /\ |~ (q --> q2) [sufficient6]
            proof
              take (q1 <-> q2) && q1;
              thus |~ ((q1 <-> q2) && p && q1 --> (q1 <-> q2) && q1)
              proof
                |~ ((q1 <-> q2) && p && q1 --> (q1 <-> q2)) /\
                |~ ((q1 <-> q2) && p && q1 --> q1) [sufficient16] by (REWRITE_TAC [K4LR_and_left_th] THEN MESON_TAC [K4LR_and_right_th; K4LR_imp_trans]);
              qed by MATCH_MP_TAC K4LR_and_intro, sufficient16;
              thus |~ ((q1 <-> q2) && q1 --> q2)
              proof
                exists q. |~ ((q1 <-> q2) && q1 --> q) /\ |~ (q --> q2) [sufficient7]
                proof
                  take (q1 --> q2) && q1;
                  exists q. |~ ((q1 <-> q2) && q1 --> q) /\ |~ (q --> q1 --> q2) [sufficient11]
                  proof
                    take q1 <-> q2;
                    exists q. |~ ((q1 <-> q2) --> q) /\ |~ (q --> q1 --> q2) [sufficient13]
                    proof
                      take (q1 --> q2) && (q2 --> q1);
                      |~ ((q1 <-> q2) <-> (q1 --> q2) && (q2 --> q1)) [sufficient15] by MATCH_ACCEPT_TAC K4LR_iff_def_th;
                      |~ ((q1 <-> q2) --> (q1 --> q2) && (q2 --> q1)) [sufficient14] by MATCH_MP_TAC K4LR_iff_imp1, sufficient15;
                    qed by REWRITE_TAC [K4LR_and_left_th], sufficient14;
                    |~ ((q1 <-> q2) --> q1 --> q2) [sufficient12] by MATCH_MP_TAC K4LR_imp_trans, sufficient13;
                  qed by REWRITE_TAC [K4LR_and_left_th], sufficient12;
                  |~ ((q1 <-> q2) && q1 --> q1 --> q2) [sufficient10] by MATCH_MP_TAC K4LR_imp_trans, sufficient11;
                  |~ ((q1 <-> q2) && q1 --> q1 --> q2) /\ |~ ((q1 <-> q2) && q1 --> q1) [sufficient9] by REWRITE_TAC [K4LR_and_right_th], sufficient10;
                  |~ ((q1 <-> q2) && q1 --> (q1 --> q2) && q1) [sufficient8] by MATCH_MP_TAC K4LR_and_intro, sufficient9;
                qed by REWRITE_TAC [K4LR_modusponens_th], sufficient8;
              qed by MATCH_MP_TAC K4LR_imp_trans, sufficient7;
            end;
          qed by MATCH_MP_TAC K4LR_imp_trans, sufficient6;
        end;
        |~ ((q1 <-> q2) && p && q1 --> p && q2) [sufficient4] by MATCH_MP_TAC K4LR_and_intro, sufficient5;
      qed by MATCH_MP_TAC K4LR_shunt, sufficient4;
    qed by SUBGOAL_THEN
      `!p q1 q2. |~ ((q1 <-> q2) --> (p && q1 --> p && q2))`
      (fun th ->
         then_ (MATCH_MP_TAC K4LR_and_intro)
           (MESON_TAC
              [th;
              K4LR_and_comm_th;
              K4LR_imp_trans;
              K4LR_iff_def_th;
              K4LR_iff_imp1;
              K4LR_iff_imp2])), sufficient3;
    thus |~
    ((p && q1 --> p && q2) && (p && q2 --> p && q1) -->
     (p && q1 <-> p && q2))
    proof
      |~
      ((p && q1 <-> p && q2) <->
       (p && q1 --> p && q2) && (p && q2 --> p && q1)) [sufficient2] by MATCH_ACCEPT_TAC K4LR_iff_def_th;
    qed by MATCH_MP_TAC K4LR_iff_imp2, sufficient2;
  end;
qed by MATCH_MP_TAC K4LR_imp_trans, sufficient;
|miz}));;

let K4LR_and_subst_left_th = Miz3_inline.prove
 (`!p1 p2 q. |~ ((p1 <-> p2) --> (p1 && q <-> p2 && q))`,
  ("@binding:GL/k4lr.ml:689:4:K4LR_and_subst_left_th:0", {miz|forall p1 p2 q. |~ ((p1 <-> p2) --> (p1 && q <-> p2 && q))
proof
  let p1 p2 q be form;
  exists q'. |~ ((p1 <-> p2) --> q') /\ |~ (q' --> (p1 && q <-> p2 && q)) [sufficient]
  proof
    take (p1 && q --> p2 && q) && (p2 && q --> p1 && q);
    thus |~ ((p1 <-> p2) --> (p1 && q --> p2 && q) && (p2 && q --> p1 && q))
    proof
      forall p1 p2 q. |~ ((p1 <-> p2) --> p1 && q --> p2 && q) [sufficient3]
      proof
        let p1 p2 q be form;
        |~ ((p1 <-> p2) && p1 && q --> p2) /\ |~ ((p1 <-> p2) && p1 && q --> q) [sufficient5]
        proof
          thus |~ ((p1 <-> p2) && p1 && q --> p2)
          proof
            exists q'. |~ ((p1 <-> p2) && p1 && q --> q') /\ |~ (q' --> p2) [sufficient6]
            proof
              take (p1 <-> p2) && p1;
              thus |~ ((p1 <-> p2) && p1 && q --> (p1 <-> p2) && p1)
              proof
                |~ ((p1 <-> p2) && p1 && q --> (p1 <-> p2)) /\
                |~ ((p1 <-> p2) && p1 && q --> p1) [sufficient16] by (REWRITE_TAC [K4LR_and_left_th] THEN MESON_TAC [K4LR_and_right_th; K4LR_and_left_th; K4LR_imp_trans]);
              qed by MATCH_MP_TAC K4LR_and_intro, sufficient16;
              thus |~ ((p1 <-> p2) && p1 --> p2)
              proof
                exists q. |~ ((p1 <-> p2) && p1 --> q) /\ |~ (q --> p2) [sufficient7]
                proof
                  take (p1 --> p2) && p1;
                  exists q. |~ ((p1 <-> p2) && p1 --> q) /\ |~ (q --> p1 --> p2) [sufficient11]
                  proof
                    take p1 <-> p2;
                    exists q. |~ ((p1 <-> p2) --> q) /\ |~ (q --> p1 --> p2) [sufficient13]
                    proof
                      take (p1 --> p2) && (p2 --> p1);
                      |~ ((p1 <-> p2) <-> (p1 --> p2) && (p2 --> p1)) [sufficient15] by MATCH_ACCEPT_TAC K4LR_iff_def_th;
                      |~ ((p1 <-> p2) --> (p1 --> p2) && (p2 --> p1)) [sufficient14] by MATCH_MP_TAC K4LR_iff_imp1, sufficient15;
                    qed by REWRITE_TAC [K4LR_and_left_th], sufficient14;
                    |~ ((p1 <-> p2) --> p1 --> p2) [sufficient12] by MATCH_MP_TAC K4LR_imp_trans, sufficient13;
                  qed by REWRITE_TAC [K4LR_and_left_th], sufficient12;
                  |~ ((p1 <-> p2) && p1 --> p1 --> p2) [sufficient10] by MATCH_MP_TAC K4LR_imp_trans, sufficient11;
                  |~ ((p1 <-> p2) && p1 --> p1 --> p2) /\ |~ ((p1 <-> p2) && p1 --> p1) [sufficient9] by REWRITE_TAC [K4LR_and_right_th], sufficient10;
                  |~ ((p1 <-> p2) && p1 --> (p1 --> p2) && p1) [sufficient8] by MATCH_MP_TAC K4LR_and_intro, sufficient9;
                qed by REWRITE_TAC [K4LR_modusponens_th], sufficient8;
              qed by MATCH_MP_TAC K4LR_imp_trans, sufficient7;
            end;
          qed by MATCH_MP_TAC K4LR_imp_trans, sufficient6;
          thus |~ ((p1 <-> p2) && p1 && q --> q) by MESON_TAC [K4LR_and_left_th; K4LR_and_right_th; K4LR_imp_trans];
        end;
        |~ ((p1 <-> p2) && p1 && q --> p2 && q) [sufficient4] by MATCH_MP_TAC K4LR_and_intro, sufficient5;
      qed by MATCH_MP_TAC K4LR_shunt, sufficient4;
    qed by SUBGOAL_THEN
      `!p1 p2 q. |~ ((p1 <-> p2) --> (p1 && q --> p2 && q))`
      (fun th ->
         then_ (MATCH_MP_TAC K4LR_and_intro)
           (MESON_TAC
              [th;
              K4LR_and_comm_th;
              K4LR_imp_trans;
              K4LR_iff_def_th;
              K4LR_iff_imp1;
              K4LR_iff_imp2])), sufficient3;
    thus |~
    ((p1 && q --> p2 && q) && (p2 && q --> p1 && q) -->
     (p1 && q <-> p2 && q))
    proof
      |~
      ((p1 && q <-> p2 && q) <->
       (p1 && q --> p2 && q) && (p2 && q --> p1 && q)) [sufficient2] by MATCH_ACCEPT_TAC K4LR_iff_def_th;
    qed by MATCH_MP_TAC K4LR_iff_imp2, sufficient2;
  end;
qed by MATCH_MP_TAC K4LR_imp_trans, sufficient;
|miz}));;

let K4LR_contrapos_th = Miz3_inline.prove
 (`!p q. |~ ((p --> q) --> (Not q --> Not p))`,
  ("@binding:GL/k4lr.ml:717:4:K4LR_contrapos_th:0", {miz|forall p q. |~ ((p --> q) --> Not q --> Not p)
proof
  let p q be form;
  exists q'. |~ (Not q --> q') /\ |~ (q' --> (p --> q) --> Not p) [sufficient2]
  proof
    take q --> False;
    thus |~ (Not q --> q --> False)
    proof
      |~ (Not q <-> q --> False) [sufficient5] by MATCH_ACCEPT_TAC K4LR_axiom_not;
    qed by MATCH_MP_TAC K4LR_iff_imp1, sufficient5;
    thus |~ ((q --> False) --> (p --> q) --> Not p)
    proof
      exists q'. |~ ((q --> False) && (p --> q) --> q') /\ |~ (q' --> Not p) [sufficient4]
      proof
        take p --> False;
        thus |~ ((q --> False) && (p --> q) --> p --> False) by MESON_TAC [K4LR_ante_conj; K4LR_imp_trans_th];
        thus |~ ((p --> False) --> Not p) by MESON_TAC [K4LR_axiom_not; K4LR_iff_imp2];
      end;
      |~ ((q --> False) && (p --> q) --> Not p) [sufficient3] by MATCH_MP_TAC K4LR_imp_trans, sufficient4;
    qed by MATCH_MP_TAC K4LR_shunt, sufficient3;
  end;
  |~ (Not q --> (p --> q) --> Not p) [sufficient] by MATCH_MP_TAC K4LR_imp_trans, sufficient2;
qed by MATCH_MP_TAC K4LR_imp_swap, sufficient;
|miz}));;

let K4LR_contrapos_eq_th = Miz3_inline.prove
 (`!p q. |~ ((p --> q) <-> (Not q --> Not p))`,
  ("@binding:GL/k4lr.ml:728:4:K4LR_contrapos_eq_th:0", {miz|forall p q. |~ (p --> q <-> Not q --> Not p)
proof
  forall p q. |~ ((Not q --> Not p) --> p --> q) [sufficient]
  proof
    let p be form;
    let q be form;
    exists q'. |~ ((Not q --> Not p) --> q') /\ |~ (q' --> p --> q) [sufficient2]
    proof
      take Not Not p --> Not Not q;
      thus |~ ((Not q --> Not p) --> Not Not p --> Not Not q) by MATCH_ACCEPT_TAC K4LR_contrapos_th;
      thus |~ ((Not Not p --> Not Not q) --> p --> q)
      proof
        |~ (Not Not p <-> p) /\ |~ (Not Not q <-> q) [sufficient4] by MESON_TAC [K4LR_not_not_th];
        |~ (Not Not p --> Not Not q <-> p --> q) [sufficient3] by MATCH_MP_TAC K4LR_imp_subst, sufficient4;
      qed by MATCH_MP_TAC K4LR_iff_imp1, sufficient3;
    end;
  qed by MATCH_MP_TAC K4LR_imp_trans, sufficient2;
qed by SUBGOAL_THEN `!p q. |~ ((Not q --> Not p) --> (p --> q))`
  (fun th -> MESON_TAC [th; K4LR_iff_def; K4LR_contrapos_th]), sufficient;
|miz}));;

let K4LR_iff_sym_th = Miz3_inline.prove
 (`!p q. |~ ((p <-> q) --> (q <-> p))`,
  ("@binding:GL/k4lr.ml:738:4:K4LR_iff_sym_th:0", {miz|forall p q. |~ ((p <-> q) --> (q <-> p))
proof
  let p q be form;
  exists q'. |~ ((p <-> q) --> q') /\ |~ (q' --> (q <-> p)) [sufficient]
  proof
    take (p --> q) && (q --> p);
    thus |~ ((p <-> q) --> (p --> q) && (q --> p)) by MESON_TAC [K4LR_iff_def_th; K4LR_iff_imp1];
    thus |~ ((p --> q) && (q --> p) --> (q <-> p))
    proof
      exists q'. |~ ((p --> q) && (q --> p) --> q') /\ |~ (q' --> (q <-> p)) [sufficient2]
      proof
        take (q --> p) && (p --> q);
        thus |~ ((p --> q) && (q --> p) --> (q --> p) && (p --> q)) by MESON_TAC [K4LR_and_comm_th; K4LR_iff_imp1];
        thus |~ ((q --> p) && (p --> q) --> (q <-> p)) by MESON_TAC [K4LR_iff_def_th; K4LR_iff_imp2];
      end;
    qed by MATCH_MP_TAC K4LR_imp_trans, sufficient2;
  end;
qed by MATCH_MP_TAC K4LR_imp_trans, sufficient;
|miz}));;

let K4LR_de_morgan_or_th = Miz3_inline.prove
 (`!p q. |~ (Not (p || q) <-> Not p && Not q)`,
  ("@binding:GL/k4lr.ml:748:4:K4LR_de_morgan_or_th:0", {miz|forall p q. |~ (Not (p || q) <-> Not p && Not q)
proof
  let p q be form;
  exists q'. |~ (Not (p || q) <-> q') /\ |~ (q' <-> Not p && Not q) [sufficient]
  proof
    take Not Not (Not p && Not q);
    thus |~ (Not (p || q) <-> Not Not (Not p && Not q))
    proof
      |~ (p || q <-> Not (Not p && Not q)) [sufficient2] by MATCH_ACCEPT_TAC K4LR_axiom_or;
    qed by MATCH_MP_TAC K4LR_not_subst, sufficient2;
    thus |~ (Not Not (Not p && Not q) <-> Not p && Not q) by MATCH_ACCEPT_TAC K4LR_not_not_th;
  end;
qed by MATCH_MP_TAC K4LR_iff_trans, sufficient;
|miz}));;

let K4LR_crysippus_th = Miz3_inline.prove
 (`!p q. |~ (Not (p --> q) <-> p && Not q)`,
  ("@binding:GL/k4lr.ml:755:4:K4LR_crysippus_th:0", {miz|forall p q. |~ (Not (p --> q) <-> p && Not q)
proof
  let p q be form;
  exists q'. |~ (Not (p --> q) <-> q') /\ |~ (q' <-> p && Not q) [sufficient]
  proof
    take (p --> Not q --> False) --> False;
    thus |~ (Not (p --> q) <-> (p --> Not q --> False) --> False)
    proof
      exists q'.
          |~ (Not (p --> q) <-> q') /\
          |~ (q' <-> (p --> Not q --> False) --> False) [sufficient2]
      proof
        take Not (p --> Not q --> False);
        thus |~ (Not (p --> q) <-> Not (p --> Not q --> False))
        proof
          |~ (p <-> p) /\ |~ (q <-> Not q --> False) [sufficient4]
          proof
            thus |~ (p <-> p) by MATCH_ACCEPT_TAC K4LR_iff_refl_th;
            thus |~ (q <-> Not q --> False)
            proof
              exists q'. |~ (q <-> q') /\ |~ (q' <-> Not q --> False) [sufficient5]
              proof
                take Not Not q;
                thus |~ (q <-> Not Not q) by MESON_TAC [K4LR_not_not_th; K4LR_iff_sym];
                thus |~ (Not Not q <-> Not q --> False) by MATCH_ACCEPT_TAC K4LR_axiom_not;
              end;
            qed by MATCH_MP_TAC K4LR_iff_trans, sufficient5;
          end;
          |~ (p --> q <-> p --> Not q --> False) [sufficient3] by MATCH_MP_TAC K4LR_imp_subst, sufficient4;
        qed by MATCH_MP_TAC K4LR_not_subst, sufficient3;
        thus |~ (Not (p --> Not q --> False) <-> (p --> Not q --> False) --> False) by MATCH_ACCEPT_TAC K4LR_axiom_not;
      end;
    qed by MATCH_MP_TAC K4LR_iff_trans, sufficient2;
    thus |~ ((p --> Not q --> False) --> False <-> p && Not q) by MESON_TAC [K4LR_axiom_and; K4LR_iff_sym];
  end;
qed by MATCH_MP_TAC K4LR_iff_trans, sufficient;
|miz}));;

let K4LR_frege_th = Miz3_inline.prove
 (`!p q r. |~ (p --> q --> r) ==> |~((p --> q) --> (p --> r))`,
  ("@binding:GL/k4lr.ml:770:4:K4LR_frege_th:0", {miz|forall p q r. |~ (p --> q --> r) ==> |~ ((p --> q) --> p --> r) by MESON_TAC [K4LR_axiom_distribimp; K4LR_modusponens];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* K4LR C= GL                                                                *)
(* ------------------------------------------------------------------------- *)

let GL_proves_K4LRaxioms = Miz3_inline.prove
 (`!p. K4LRaxiom p ==> |-- p`,
  ("@binding:GL/k4lr.ml:778:4:GL_proves_K4LRaxioms:0", {miz|forall p. K4LRaxiom p ==> |-- p
proof
  (forall p q. |-- (p --> q --> p)) /\
  (forall p q r. |-- ((p --> q --> r) --> (p --> q) --> p --> r)) /\
  (forall p. |-- (((p --> False) --> False) --> p)) /\
  (forall p q. |-- ((p <-> q) --> p --> q)) /\
  (forall p q. |-- ((p <-> q) --> q --> p)) /\
  (forall p q. |-- ((p --> q) --> (q --> p) --> (p <-> q))) /\
  |-- (True <-> False --> False) /\
  (forall p. |-- (Not p <-> p --> False)) /\
  (forall p q. |-- (p && q <-> (p --> q --> False) --> False)) /\
  (forall p q. |-- (p || q <-> Not (Not p && Not q))) /\
  (forall p q. |-- (Box (p --> q) --> Box p --> Box q)) /\
  (forall p. |-- (Box p --> Box Box p)) [sufficient] by MESON_TAC [GLproves_RULES; GLaxiom_RULES; GL_schema_4];
qed by MATCH_MP_TAC K4LRaxiom_INDUCT, sufficient;
|miz}));;

let GL_proves_Lob_rule = Miz3_inline.prove
 (`!p. |-- (Box p --> p) ==> |-- p`,
  ("@binding:GL/k4lr.ml:783:4:GL_proves_Lob_rule:0", {miz|forall p. |-- (Box p --> p) ==> |-- p by MESON_TAC [GL_necessitation; GL_modusponens; GL_axiom_lob];
|miz}));;

let K4LRproves_subset_GLproves = Miz3_inline.prove
 (`!p. |~ p ==> |-- p`,
  ("@binding:GL/k4lr.ml:787:4:K4LRproves_subset_GLproves:0", {miz|forall p. |~ p ==> |-- p
proof
  (forall p. K4LRaxiom p ==> |-- p) /\
  (forall p q. |-- (p --> q) /\ |-- p ==> |-- q) /\
  (forall p. |-- p ==> |-- (Box p)) /\
  (forall p. |-- (Box p --> p) ==> |-- p) [sufficient] by MESON_TAC
    [GL_proves_K4LRaxioms;
    GL_modusponens;
    GL_necessitation;
    GL_proves_Lob_rule];
qed by MATCH_MP_TAC K4LRproves_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* GL C= K4LR                                                                *)
(* ------------------------------------------------------------------------- *)

let K4LR_proves_Lob_axiom = Miz3_inline.prove
 (`!p. |~ (Box (Box p --> p) --> Box p)`,
  ("@binding:GL/k4lr.ml:797:4:K4LR_proves_Lob_axiom:0", {miz|forall p. |~ (Box (Box p --> p) --> Box p)
proof
  let p be form;
  exists q.
      |~ (Box (Box (Box p --> p) --> Box p) --> q) /\
      |~ (q --> Box (Box p --> p) --> Box p) [sufficient2]
  proof
    take Box (Box p --> p) --> Box Box p;
    thus |~
    (Box (Box (Box p --> p) --> Box p) --> Box (Box p --> p) --> Box Box p)
    proof
      exists q.
          |~ (Box (Box p --> p) --> q) /\
          |~ (q --> Box (Box (Box p --> p) --> Box p) --> Box Box p) [sufficient5]
      proof
        take Box Box (Box p --> p);
        thus |~ (Box (Box p --> p) --> Box Box (Box p --> p)) by MESON_TAC [K4LR_axiom_4];
        thus |~
        (Box Box (Box p --> p) -->
         Box (Box (Box p --> p) --> Box p) -->
         Box Box p)
        proof
          |~
          (Box (Box (Box p --> p) --> Box p) -->
           Box Box (Box p --> p) -->
           Box Box p) [sufficient6] by MESON_TAC [K4LR_axiom_boximp];
        qed by MATCH_MP_TAC K4LR_imp_swap, sufficient6;
      end;
      |~
      (Box (Box p --> p) --> Box (Box (Box p --> p) --> Box p) --> Box Box p) [sufficient4] by MATCH_MP_TAC K4LR_imp_trans, sufficient5;
    qed by MATCH_MP_TAC K4LR_imp_swap, sufficient4;
    thus |~ ((Box (Box p --> p) --> Box Box p) --> Box (Box p --> p) --> Box p)
    proof
      |~ (Box (Box p --> p) --> Box Box p --> Box p) [sufficient3] by MESON_TAC [K4LR_axiom_boximp];
    qed by MATCH_MP_TAC K4LR_frege_th, sufficient3;
  end;
  |~ (Box (Box (Box p --> p) --> Box p) --> Box (Box p --> p) --> Box p) [sufficient] by MATCH_MP_TAC K4LR_imp_trans, sufficient2;
qed by MATCH_MP_TAC K4LR_lobrule, sufficient;
|miz}));;

let K4LR_proves_GLaxioms = Miz3_inline.prove
 (`!p. GLaxiom p ==> |~ p`,
  ("@binding:GL/k4lr.ml:807:4:K4LR_proves_GLaxioms:0", {miz|forall p. GLaxiom p ==> |~ p
proof
  (forall p q. |~ (p --> q --> p)) /\
  (forall p q r. |~ ((p --> q --> r) --> (p --> q) --> p --> r)) /\
  (forall p. |~ (((p --> False) --> False) --> p)) /\
  (forall p q. |~ ((p <-> q) --> p --> q)) /\
  (forall p q. |~ ((p <-> q) --> q --> p)) /\
  (forall p q. |~ ((p --> q) --> (q --> p) --> (p <-> q))) /\
  |~ (True <-> False --> False) /\
  (forall p. |~ (Not p <-> p --> False)) /\
  (forall p q. |~ (p && q <-> (p --> q --> False) --> False)) /\
  (forall p q. |~ (p || q <-> Not (Not p && Not q))) /\
  (forall p q. |~ (Box (p --> q) --> Box p --> Box q)) /\
  (forall p. |~ (Box (Box p --> p) --> Box p)) [sufficient] by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES; K4LR_proves_Lob_axiom];
qed by MATCH_MP_TAC GLaxiom_INDUCT, sufficient;
|miz}));;

let GLproves_subset_K4LRproves = Miz3_inline.prove
 (`!p. |-- p ==> |~ p`,
  ("@binding:GL/k4lr.ml:812:4:GLproves_subset_K4LRproves:0", {miz|forall p. |-- p ==> |~ p
proof
  (forall p. GLaxiom p ==> |~ p) /\
  (forall p q. |~ (p --> q) /\ |~ p ==> |~ q) /\
  (forall p. |~ p ==> |~ (Box p)) [sufficient] by MESON_TAC
    [K4LR_proves_GLaxioms;
    K4LR_modusponens;
    K4LR_necessitation;
    K4LR_proves_Lob_axiom];
qed by MATCH_MP_TAC GLproves_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* GL = K4LR                                                                 *)
(* ------------------------------------------------------------------------- *)

let GL_equiv_K4LR = Miz3_inline.prove
 (`!p. |-- p <=> |~ p`,
  ("@binding:GL/k4lr.ml:822:4:GL_equiv_K4LR:0", {miz|forall p. |-- p <=> |~ p by MESON_TAC [GLproves_subset_K4LRproves; K4LRproves_subset_GLproves];
|miz}));;

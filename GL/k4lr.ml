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
  ("@binding:GL/k4lr.ml:36:4:K4LR_axiom_addimp:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) --> (q:form) --> (p:form)) [1] by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_distribimp = Miz3_inline.prove
 (`!p q r. |~ ((p --> q --> r) --> (p --> q) --> (p --> r))`,
  ("@binding:GL/k4lr.ml:40:4:K4LR_axiom_distribimp:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool)
    (((p:form) --> (q:form) --> (r:form)) -->
     ((p:form) --> (q:form)) -->
     (p:form) -->
     (r:form)) [1] by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_doubleneg = Miz3_inline.prove
 (`!p. |~ (((p --> False) --> False) --> p)`,
  ("@binding:GL/k4lr.ml:44:4:K4LR_axiom_doubleneg:0", {miz|!(p:form).
    (|~ :form->bool)
    ((((p:form) --> (False:form)) --> (False:form)) --> (p:form)) [1] by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_iffimp1 = Miz3_inline.prove
 (`!p q. |~ ((p <-> q) --> p --> q)`,
  ("@binding:GL/k4lr.ml:48:4:K4LR_axiom_iffimp1:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    (((p:form) <-> (q:form)) --> (p:form) --> (q:form)) [1] by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_iffimp2 = Miz3_inline.prove
 (`!p q. |~ ((p <-> q) --> q --> p)`,
  ("@binding:GL/k4lr.ml:52:4:K4LR_axiom_iffimp2:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    (((p:form) <-> (q:form)) --> (q:form) --> (p:form)) [1] by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_impiff = Miz3_inline.prove
 (`!p q. |~ ((p --> q) --> (q --> p) --> (p <-> q))`,
  ("@binding:GL/k4lr.ml:56:4:K4LR_axiom_impiff:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    (((p:form) --> (q:form)) -->
     ((q:form) --> (p:form)) -->
     ((p:form) <-> (q:form))) [1] by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_true = Miz3_inline.prove
 (`|~ (True <-> (False --> False))`,
  ("@binding:GL/k4lr.ml:60:4:K4LR_axiom_true:0", {miz|(|~ :form->bool) ((True:form) <-> (False:form) --> (False:form)) [1] by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_not = Miz3_inline.prove
 (`!p. |~ (Not p <-> (p --> False))`,
  ("@binding:GL/k4lr.ml:64:4:K4LR_axiom_not:0", {miz|!(p:form).
    (|~ :form->bool) (Not (p:form) <-> (p:form) --> (False:form)) [1] by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_and = Miz3_inline.prove
 (`!p q. |~ ((p && q) <-> (p --> q --> False) --> False)`,
  ("@binding:GL/k4lr.ml:68:4:K4LR_axiom_and:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    ((p:form) && (q:form) <->
     ((p:form) --> (q:form) --> (False:form)) --> (False:form)) [1] by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_or = Miz3_inline.prove
 (`!p q. |~ ((p || q) <-> Not(Not p && Not q))`,
  ("@binding:GL/k4lr.ml:72:4:K4LR_axiom_or:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    ((p:form) || (q:form) <-> Not (Not (p:form) && Not (q:form))) [1] by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_boximp = Miz3_inline.prove
 (`!p q. |~ (Box (p --> q) --> Box p --> Box q)`,
  ("@binding:GL/k4lr.ml:76:4:K4LR_axiom_boximp:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    (Box ((p:form) --> (q:form)) --> Box (p:form) --> Box (q:form)) [1] by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_axiom_4 = Miz3_inline.prove
 (`!p. |~ (Box p --> Box (Box p))`,
  ("@binding:GL/k4lr.ml:80:4:K4LR_axiom_4:0", {miz|!(p:form). (|~ :form->bool) (Box (p:form) --> Box Box (p:form)) [1] by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES];
|miz}));;

let K4LR_modusponens = Miz3_inline.prove
 (`!p. |~ (p --> q) /\ |~ p ==> |~ q`,
  ("@binding:GL/k4lr.ml:84:4:K4LR_modusponens:0", {miz|parameter q be form;
!(p:form).
    (|~ :form->bool) ((p:form) --> (q:form)) /\
    (|~ :form->bool) (p:form)
    ==> (|~ :form->bool) (q:form) [1] by MESON_TAC [K4LRproves_RULES];
|miz}));;

let K4LR_necessitation = Miz3_inline.prove
 (`!p. |~ p ==> |~ (Box p)`,
  ("@binding:GL/k4lr.ml:88:4:K4LR_necessitation:0", {miz|!(p:form).
    (|~ :form->bool) (p:form) ==> (|~ :form->bool) (Box (p:form)) [1] by MESON_TAC [K4LRproves_RULES];
|miz}));;

let K4LR_lobrule = Miz3_inline.prove
 (`!p. |~ (Box p --> p) ==> |~ p`,
 ("@binding:GL/k4lr.ml:92:4:K4LR_lobrule:0", {miz|!(p:form).
    (|~ :form->bool) (Box (p:form) --> (p:form))
    ==> (|~ :form->bool) (p:form) [1] by MESON_TAC [K4LRproves_RULES];
|miz}));;

let K4LR_iff_imp1 = Miz3_inline.prove
 (`!p q. |~ (p <-> q) ==> |~ (p --> q)`,
  ("@binding:GL/k4lr.ml:96:4:K4LR_iff_imp1:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) <-> (q:form))
    ==> (|~ :form->bool) ((p:form) --> (q:form)) [1] by MESON_TAC [K4LR_modusponens; K4LR_axiom_iffimp1];
|miz}));;

let K4LR_iff_imp2 = Miz3_inline.prove
 (`!p q. |~ (p <-> q) ==> |~ (q --> p)`,
  ("@binding:GL/k4lr.ml:100:4:K4LR_iff_imp2:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) <-> (q:form))
    ==> (|~ :form->bool) ((q:form) --> (p:form)) [1] by MESON_TAC [K4LR_modusponens; K4LR_axiom_iffimp2];
|miz}));;

let K4LR_imp_antisym = Miz3_inline.prove
 (`!p q. |~ (p --> q) /\ |~ (q --> p) ==> |~ (p <-> q)`,
  ("@binding:GL/k4lr.ml:104:4:K4LR_imp_antisym:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) --> (q:form)) /\
    (|~ :form->bool) ((q:form) --> (p:form))
    ==> (|~ :form->bool) ((p:form) <-> (q:form)) [1] by MESON_TAC [K4LR_modusponens; K4LR_axiom_impiff];
|miz}));;

let K4LR_add_assum = Miz3_inline.prove
 (`!p q. |~ q ==> |~ (p --> q)`,
  ("@binding:GL/k4lr.ml:108:4:K4LR_add_assum:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) (q:form)
    ==> (|~ :form->bool) ((p:form) --> (q:form)) [1] by MESON_TAC [K4LR_modusponens; K4LR_axiom_addimp];
|miz}));;

let K4LR_imp_refl_th = Miz3_inline.prove
 (`!p. |~ (p --> p)`,
  ("@binding:GL/k4lr.ml:112:4:K4LR_imp_refl_th:0", {miz|!(p:form). (|~ :form->bool) ((p:form) --> (p:form)) [1] by MESON_TAC [K4LR_modusponens; K4LR_axiom_distribimp; K4LR_axiom_addimp];
|miz}));;

let K4LR_imp_add_assum = Miz3_inline.prove
 (`!p q r. |~ (q --> r) ==> |~ ((p --> q) --> (p --> r))`,
  ("@binding:GL/k4lr.ml:116:4:K4LR_imp_add_assum:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((q:form) --> (r:form))
    ==> (|~ :form->bool)
        (((p:form) --> (q:form)) --> (p:form) --> (r:form)) [1] by MESON_TAC [K4LR_modusponens; K4LR_axiom_distribimp; K4LR_add_assum];
|miz}));;

let K4LR_imp_unduplicate = Miz3_inline.prove
 (`!p q. |~ (p --> p --> q) ==> |~ (p --> q)`,
  ("@binding:GL/k4lr.ml:120:4:K4LR_imp_unduplicate:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) --> (p:form) --> (q:form))
    ==> (|~ :form->bool) ((p:form) --> (q:form)) [1] by MESON_TAC [K4LR_modusponens; K4LR_axiom_distribimp; K4LR_imp_refl_th];
|miz}));;

let K4LR_imp_trans = Miz3_inline.prove
 (`!p q. |~ (p --> q) /\ |~ (q --> r) ==> |~ (p --> r)`,
  ("@binding:GL/k4lr.ml:124:4:K4LR_imp_trans:0", {miz|parameter r be form;
!(p:form) (q:form).
    (|~ :form->bool) ((p:form) --> (q:form)) /\
    (|~ :form->bool) ((q:form) --> (r:form))
    ==> (|~ :form->bool) ((p:form) --> (r:form)) [1] by MESON_TAC [K4LR_modusponens; K4LR_imp_add_assum];
|miz}));;

let K4LR_imp_swap = Miz3_inline.prove
 (`!p q r. |~ (p --> q --> r) ==> |~ (q --> p --> r)`,
  ("@binding:GL/k4lr.ml:128:4:K4LR_imp_swap:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) --> (q:form) --> (r:form))
    ==> (|~ :form->bool) ((q:form) --> (p:form) --> (r:form)) [1] by MESON_TAC
  [K4LR_imp_trans;
  K4LR_axiom_addimp;
  K4LR_modusponens;
  K4LR_axiom_distribimp];
|miz}));;

let K4LR_imp_trans_chain_2 = Miz3_inline.prove
 (`!p q1 q2 r. |~ (p --> q1) /\ |~ (p --> q2) /\ |~ (q1 --> q2 --> r)
               ==> |~ (p --> r)`,
  ("@binding:GL/k4lr.ml:133:4:K4LR_imp_trans_chain_2:0", {miz|!(p:form) (q1:form) (q2:form) (r:form).
    (|~ :form->bool) ((p:form) --> (q1:form)) /\
    (|~ :form->bool) ((p:form) --> (q2:form)) /\
    (|~ :form->bool) ((q1:form) --> (q2:form) --> (r:form))
    ==> (|~ :form->bool) ((p:form) --> (r:form)) [1] by ASM_MESON_TAC [K4LR_imp_trans; K4LR_imp_swap; K4LR_imp_unduplicate];
|miz}));;

let K4LR_imp_trans_th = Miz3_inline.prove
 (`!p q r. |~ ((q --> r) --> (p --> q) --> (p --> r))`,
  ("@binding:GL/k4lr.ml:138:4:K4LR_imp_trans_th:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool)
    (((q:form) --> (r:form)) -->
     ((p:form) --> (q:form)) -->
     (p:form) -->
     (r:form)) [1] by MESON_TAC [K4LR_imp_trans; K4LR_axiom_addimp; K4LR_axiom_distribimp];
|miz}));;

let K4LR_imp_add_concl = Miz3_inline.prove
 (`!p q r. |~ (p --> q) ==> |~ ((q --> r) --> (p --> r))`,
  ("@binding:GL/k4lr.ml:142:4:K4LR_imp_add_concl:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) --> (q:form))
    ==> (|~ :form->bool)
        (((q:form) --> (r:form)) --> (p:form) --> (r:form)) [1] by MESON_TAC [K4LR_modusponens; K4LR_imp_swap; K4LR_imp_trans_th];
|miz}));;

let K4LR_imp_trans2 = Miz3_inline.prove
 (`!p q r s. |~ (p --> q --> r) /\ |~ (r --> s) ==> |~ (p --> q --> s)`,
  ("@binding:GL/k4lr.ml:146:4:K4LR_imp_trans2:0", {miz|!(p:form) (q:form) (r:form) (s:form).
    (|~ :form->bool) ((p:form) --> (q:form) --> (r:form)) /\
    (|~ :form->bool) ((r:form) --> (s:form))
    ==> (|~ :form->bool) ((p:form) --> (q:form) --> (s:form)) [1] by MESON_TAC [K4LR_imp_add_assum; K4LR_modusponens; K4LR_imp_trans_th];
|miz}));;

let K4LR_imp_swap_th = Miz3_inline.prove
 (`!p q r. |~ ((p --> q --> r) --> (q --> p --> r))`,
  ("@binding:GL/k4lr.ml:150:4:K4LR_imp_swap_th:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool)
    (((p:form) --> (q:form) --> (r:form)) -->
     (q:form) -->
     (p:form) -->
     (r:form)) [1] by MESON_TAC
  [K4LR_imp_trans;
  K4LR_axiom_distribimp;
  K4LR_imp_add_concl;
  K4LR_axiom_addimp];
|miz}));;

let K4LR_contrapos = Miz3_inline.prove
 (`!p q. |~ (p --> q) ==> |~ (Not q --> Not p)`,
  ("@binding:GL/k4lr.ml:155:4:K4LR_contrapos:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) --> (q:form))
    ==> (|~ :form->bool) (Not (q:form) --> Not (p:form)) [1] by MESON_TAC
  [K4LR_imp_trans;
  K4LR_iff_imp1;
  K4LR_axiom_not;
  K4LR_imp_add_concl;
  K4LR_iff_imp2];
|miz}));;

let K4LR_imp_truefalse_th = Miz3_inline.prove
 (`!p q. |~ ((q --> False) --> p --> (p --> q) --> False)`,
  ("@binding:GL/k4lr.ml:160:4:K4LR_imp_truefalse_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    (((q:form) --> (False:form)) -->
     (p:form) -->
     ((p:form) --> (q:form)) -->
     (False:form)) [1] by MESON_TAC [K4LR_imp_trans; K4LR_imp_trans_th; K4LR_imp_swap_th];
|miz}));;

let K4LR_imp_insert = Miz3_inline.prove
 (`!p q r. |~ (p --> r) ==> |~ (p --> q --> r)`,
  ("@binding:GL/k4lr.ml:164:4:K4LR_imp_insert:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) --> (r:form))
    ==> (|~ :form->bool) ((p:form) --> (q:form) --> (r:form)) [1] by MESON_TAC [K4LR_imp_trans; K4LR_axiom_addimp];
|miz}));;

let K4LR_imp_mono_th = Miz3_inline.prove
 (`|~ ((p' --> p) --> (q --> q') --> (p --> q) --> (p' --> q'))`,
  ("@binding:GL/k4lr.ml:168:4:K4LR_imp_mono_th:0", {miz|parameter p q p' q' be form;
(|~ :form->bool)
(((p':form) --> (p:form)) -->
 ((q:form) --> (q':form)) -->
 ((p:form) --> (q:form)) -->
 (p':form) -->
 (q':form)) [1] by MESON_TAC [K4LR_imp_trans; K4LR_imp_swap; K4LR_imp_trans_th];
|miz}));;

let K4LR_ex_falso_th = Miz3_inline.prove
 (`!p. |~ (False --> p)`,
  ("@binding:GL/k4lr.ml:172:4:K4LR_ex_falso_th:0", {miz|!(p:form). (|~ :form->bool) ((False:form) --> (p:form)) [1] by MESON_TAC [K4LR_imp_trans; K4LR_axiom_addimp; K4LR_axiom_doubleneg];
|miz}));;

let K4LR_ex_falso = Miz3_inline.prove
 (`!p. |~ False ==> |~ p`,
  ("@binding:GL/k4lr.ml:176:4:K4LR_ex_falso:0", {miz|!(p:form). (|~ :form->bool) (False:form) ==> (|~ :form->bool) (p:form) [1] by MESON_TAC [K4LR_ex_falso_th; K4LR_modusponens];
|miz}));;

let K4LR_imp_contr_th = Miz3_inline.prove
 (`!p q. |~ ((p --> False) --> (p --> q))`,
  ("@binding:GL/k4lr.ml:180:4:K4LR_imp_contr_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    (((p:form) --> (False:form)) --> (p:form) --> (q:form)) [1] by MESON_TAC [K4LR_imp_add_assum; K4LR_ex_falso_th];
|miz}));;

let K4LR_contrad = Miz3_inline.prove
 (`!p. |~ ((p --> False) --> p) ==> |~ p`,
  ("@binding:GL/k4lr.ml:184:4:K4LR_contrad:0", {miz|!(p:form).
    (|~ :form->bool) (((p:form) --> (False:form)) --> (p:form))
    ==> (|~ :form->bool) (p:form) [1] by MESON_TAC
  [K4LR_modusponens;
  K4LR_axiom_distribimp;
  K4LR_imp_refl_th;
  K4LR_axiom_doubleneg];
|miz}));;

let K4LR_bool_cases = Miz3_inline.prove
 (`!p q. |~ (p --> q) /\ |~ ((p --> False) --> q) ==> |~ q`,
  ("@binding:GL/k4lr.ml:189:4:K4LR_bool_cases:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) --> (q:form)) /\
    (|~ :form->bool) (((p:form) --> (False:form)) --> (q:form))
    ==> (|~ :form->bool) (q:form) [1] by MESON_TAC [K4LR_contrad; K4LR_imp_trans; K4LR_imp_add_concl];
|miz}));;

let K4LR_imp_false_rule = Miz3_inline.prove
 (`!p q r. |~ ((q --> False) --> p --> r)
           ==> |~ (((p --> q) --> False) --> r)`,
  ("@binding:GL/k4lr.ml:193:4:K4LR_imp_false_rule:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool)
    (((q:form) --> (False:form)) --> (p:form) --> (r:form))
    ==> (|~ :form->bool)
        ((((p:form) --> (q:form)) --> (False:form)) --> (r:form)) [1] by MESON_TAC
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
  ("@binding:GL/k4lr.ml:200:4:K4LR_imp_true_rule:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) (((p:form) --> (False:form)) --> (r:form)) /\
    (|~ :form->bool) ((q:form) --> (r:form))
    ==> (|~ :form->bool) (((p:form) --> (q:form)) --> (r:form)) [1] by MESON_TAC
  [K4LR_imp_insert;
  K4LR_imp_swap;
  K4LR_modusponens;
  K4LR_imp_trans_th;
  K4LR_bool_cases];
|miz}));;

let K4LR_truth_th = Miz3_inline.prove
 (`|~ True`,
  ("@binding:GL/k4lr.ml:206:4:K4LR_truth_th:0", {miz|(|~ :form->bool) (True:form) [1] by MESON_TAC
  [K4LR_modusponens; K4LR_axiom_true; K4LR_imp_refl_th; K4LR_iff_imp2];
|miz}));;

let K4LR_and_left_th = Miz3_inline.prove
 (`!p q. |~ (p && q --> p)`,
  ("@binding:GL/k4lr.ml:211:4:K4LR_and_left_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) && (q:form) --> (p:form)) [1] by MESON_TAC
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
  ("@binding:GL/k4lr.ml:217:4:K4LR_and_right_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) && (q:form) --> (q:form)) [1] by MESON_TAC
  [K4LR_axiom_addimp;
  K4LR_imp_trans;
  K4LR_imp_add_concl;
  K4LR_axiom_doubleneg;
  K4LR_iff_imp1;
  K4LR_axiom_and];
|miz}));;

let K4LR_and_pair_th = Miz3_inline.prove
 (`!p q. |~ (p --> q --> p && q)`,
  ("@binding:GL/k4lr.ml:222:4:K4LR_and_pair_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) --> (q:form) --> (p:form) && (q:form)) [1] by MESON_TAC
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
  ("@binding:GL/k4lr.ml:228:4:K4LR_and:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) && (q:form)) =
    ((|~ :form->bool) (p:form) /\ (|~ :form->bool) (q:form)) [1] by MESON_TAC
  [K4LR_and_left_th; K4LR_and_right_th; K4LR_and_pair_th; K4LR_modusponens];
|miz}));;

let K4LR_and_elim = Miz3_inline.prove
 (`!p q r. |~ (r --> p && q) ==> |~ (r --> q)  /\ |~ (r --> p)`,
  ("@binding:GL/k4lr.ml:233:4:K4LR_and_elim:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((r:form) --> (p:form) && (q:form))
    ==> (|~ :form->bool) ((r:form) --> (q:form)) /\
        (|~ :form->bool) ((r:form) --> (p:form)) [1] by MESON_TAC [K4LR_and_left_th; K4LR_and_right_th; K4LR_imp_trans];
|miz}));;

let K4LR_shunt = Miz3_inline.prove
 (`!p q r. |~ (p && q --> r) ==> |~ (p --> q --> r)`,
  ("@binding:GL/k4lr.ml:237:4:K4LR_shunt:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) && (q:form) --> (r:form))
    ==> (|~ :form->bool) ((p:form) --> (q:form) --> (r:form)) [1] by MESON_TAC [K4LR_modusponens; K4LR_imp_add_assum; K4LR_and_pair_th];
|miz}));;

let K4LR_ante_conj = Miz3_inline.prove
 (`!p q r. |~ (p --> q --> r) ==> |~ (p && q --> r)`,
  ("@binding:GL/k4lr.ml:241:4:K4LR_ante_conj:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) --> (q:form) --> (r:form))
    ==> (|~ :form->bool) ((p:form) && (q:form) --> (r:form)) [1] by MESON_TAC [K4LR_imp_trans_chain_2; K4LR_and_left_th; K4LR_and_right_th];
|miz}));;

let K4LR_modusponens_th = Miz3_inline.prove
 (`!p q. |~ ((p --> q) && p --> q)`,
  ("@binding:GL/k4lr.ml:245:4:K4LR_modusponens_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) (((p:form) --> (q:form)) && (p:form) --> (q:form)) [1] by MESON_TAC [K4LR_imp_refl_th; K4LR_ante_conj];
|miz}));;

let K4LR_not_not_false_th = Miz3_inline.prove
 (`!p. |~ ((p --> False) --> False <-> p)`,
  ("@binding:GL/k4lr.ml:249:4:K4LR_not_not_false_th:0", {miz|!(p:form).
    (|~ :form->bool)
    (((p:form) --> (False:form)) --> (False:form) <-> (p:form)) [1] by MESON_TAC
  [K4LR_imp_antisym; K4LR_axiom_doubleneg; K4LR_imp_swap; K4LR_imp_refl_th];
|miz}));;

let K4LR_iff_sym = Miz3_inline.prove
 (`!p q. |~ (p <-> q) <=> |~ (q <-> p)`,
  ("@binding:GL/k4lr.ml:254:4:K4LR_iff_sym:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) <-> (q:form)) =
    (|~ :form->bool) ((q:form) <-> (p:form)) [1] by MESON_TAC [K4LR_iff_imp1; K4LR_iff_imp2; K4LR_imp_antisym];
|miz}));;

let K4LR_iff_trans = Miz3_inline.prove
 (`!p q r. |~ (p <-> q) /\ |~ (q <-> r) ==> |~ (p <-> r)`,
  ("@binding:GL/k4lr.ml:258:4:K4LR_iff_trans:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) <-> (q:form)) /\
    (|~ :form->bool) ((q:form) <-> (r:form))
    ==> (|~ :form->bool) ((p:form) <-> (r:form)) [1] by MESON_TAC [K4LR_iff_imp1; K4LR_iff_imp2; K4LR_imp_trans; K4LR_imp_antisym];
|miz}));;

let K4LR_not_not_th = Miz3_inline.prove
 (`!p. |~ (Not (Not p) <-> p)`,
  ("@binding:GL/k4lr.ml:262:4:K4LR_not_not_th:0", {miz|!(p:form). (|~ :form->bool) (Not Not (p:form) <-> (p:form)) [1] by MESON_TAC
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
  ("@binding:GL/k4lr.ml:268:4:K4LR_contrapos_eq:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) (Not (p:form) --> Not (q:form)) =
    (|~ :form->bool) ((q:form) --> (p:form)) [1] by MESON_TAC
  [K4LR_contrapos;
  K4LR_not_not_th;
  K4LR_iff_imp1;
  K4LR_iff_imp2;
  K4LR_imp_trans];
|miz}));;

let K4LR_or_left_th = Miz3_inline.prove
 (`!p q. |~ (q --> p || q)`,
  ("@binding:GL/k4lr.ml:273:4:K4LR_or_left_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((q:form) --> (p:form) || (q:form)) [1] by MESON_TAC
  [K4LR_imp_trans;
  K4LR_not_not_th;
  K4LR_iff_imp2;
  K4LR_and_right_th;
  K4LR_contrapos;
  K4LR_axiom_or];
|miz}));;

let K4LR_or_right_th = Miz3_inline.prove
 (`!p q. |~ (p --> p || q)`,
  ("@binding:GL/k4lr.ml:278:4:K4LR_or_right_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) --> (p:form) || (q:form)) [1] by MESON_TAC
  [K4LR_imp_trans;
  K4LR_not_not_th;
  K4LR_iff_imp2;
  K4LR_and_left_th;
  K4LR_contrapos;
  K4LR_axiom_or];
|miz}));;

let K4LR_ante_disj = Miz3_inline.prove
 (`!p q r. |~ (p --> r) /\ |~ (q --> r) ==> |~ (p || q --> r)`,
  ("@binding:GL/k4lr.ml:283:4:K4LR_ante_disj:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) --> (r:form)) /\
    (|~ :form->bool) ((q:form) --> (r:form))
    ==> (|~ :form->bool) ((p:form) || (q:form) --> (r:form)) [1]
proof
  let p q r be form;
  (|~ :form->bool) (Not (r:form) --> Not (p:form)) /\
  (|~ :form->bool) (Not (r:form) --> Not (q:form))
  ==> (|~ :form->bool) (Not (r:form) --> Not ((p:form) || (q:form))) [2] by MESON_TAC
  [K4LR_imp_trans;
  K4LR_imp_trans_chain_2;
  K4LR_and_pair_th;
  K4LR_contrapos_eq;
  K4LR_not_not_th;
  K4LR_axiom_or;
  K4LR_iff_imp1;
  K4LR_iff_imp2;
  K4LR_imp_trans];
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM K4LR_contrapos_eq]),2;
|miz}));;

let K4LR_iff_def_th = Miz3_inline.prove
 (`!p q. |~ ((p <-> q) <-> (p --> q) && (q --> p))`,
  ("@binding:GL/k4lr.ml:290:4:K4LR_iff_def_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    (((p:form) <-> (q:form)) <->
     ((p:form) --> (q:form)) && ((q:form) --> (p:form))) [1] by MESON_TAC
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
  ("@binding:GL/k4lr.ml:296:4:K4LR_iff_refl_th:0", {miz|!(p:form). (|~ :form->bool) ((p:form) <-> (p:form)) [1] by MESON_TAC [K4LR_imp_antisym; K4LR_imp_refl_th];
|miz}));;

let K4LR_imp_box = Miz3_inline.prove
 (`!p q. |~ (p --> q) ==> |~ (Box p --> Box q)`,
  ("@binding:GL/k4lr.ml:300:4:K4LR_imp_box:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) --> (q:form))
    ==> (|~ :form->bool) (Box (p:form) --> Box (q:form)) [1] by MESON_TAC [K4LR_modusponens; K4LR_necessitation; K4LR_axiom_boximp];
|miz}));;

let K4LR_box_moduspones = Miz3_inline.prove
 (`!p q. |~ (p --> q) /\ |~ (Box p) ==> |~ (Box q)`,
  ("@binding:GL/k4lr.ml:304:4:K4LR_box_moduspones:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) --> (q:form)) /\
    (|~ :form->bool) (Box (p:form))
    ==> (|~ :form->bool) (Box (q:form)) [1] by MESON_TAC [K4LR_imp_box; K4LR_modusponens];
|miz}));;

let K4LR_box_and = Miz3_inline.prove
 (`!p q. |~ (Box(p && q)) ==> |~ (Box p && Box q)`,
  ("@binding:GL/k4lr.ml:308:4:K4LR_box_and:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) (Box ((p:form) && (q:form)))
    ==> (|~ :form->bool) (Box (p:form) && Box (q:form)) [1] by MESON_TAC
  [K4LR_and_left_th;
  K4LR_and_right_th;
  K4LR_imp_box;
  K4LR_box_moduspones;
  K4LR_and];
|miz}));;

 let K4LR_box_and_inv = Miz3_inline.prove
  (`!p q. |~ (Box p && Box q) ==> |~ (Box (p && q))`,
   ("@binding:GL/k4lr.ml:313:5:K4LR_box_and_inv:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) (Box (p:form) && Box (q:form))
    ==> (|~ :form->bool) (Box ((p:form) && (q:form))) [1] by MESON_TAC
  [K4LR_and_pair_th;
  K4LR_imp_box;
  K4LR_axiom_boximp;
  K4LR_imp_trans;
  K4LR_ante_conj;
  K4LR_modusponens];
|miz}));;

let K4LR_and_comm = Miz3_inline.prove
 (`!p q . |~ (p && q) <=> |~ (q && p)`,
  ("@binding:GL/k4lr.ml:318:4:K4LR_and_comm:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) && (q:form)) =
    (|~ :form->bool) ((q:form) && (p:form)) [1] by MESON_TAC [K4LR_and];
|miz}));;

let K4LR_and_assoc = Miz3_inline.prove
 (`!p q r. |~ ((p && q) && r) <=> |~ (p && (q && r))`,
  ("@binding:GL/k4lr.ml:322:4:K4LR_and_assoc:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) (((p:form) && (q:form)) && (r:form)) =
    (|~ :form->bool) ((p:form) && (q:form) && (r:form)) [1] by MESON_TAC [K4LR_and];
|miz}));;

let K4LR_disj_imp = Miz3_inline.prove
 (`!p q r. |~ (p || q --> r) <=> |~ (p --> r) /\ |~ (q --> r)`,
  ("@binding:GL/k4lr.ml:326:4:K4LR_disj_imp:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) || (q:form) --> (r:form)) =
    ((|~ :form->bool) ((p:form) --> (r:form)) /\
     (|~ :form->bool) ((q:form) --> (r:form))) [1] by MESON_TAC [K4LR_ante_disj; K4LR_or_right_th; K4LR_or_left_th; K4LR_imp_trans];
|miz}));;

let K4LR_or_elim = Miz3_inline.prove
 (`!p q r. |~ (p || q) /\ |~ (p --> r) /\ |~ (q --> r) ==> |~ r`,
  ("@binding:GL/k4lr.ml:331:4:K4LR_or_elim:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) || (q:form)) /\
    (|~ :form->bool) ((p:form) --> (r:form)) /\
    (|~ :form->bool) ((q:form) --> (r:form))
    ==> (|~ :form->bool) (r:form) [1] by MESON_TAC [K4LR_disj_imp; K4LR_modusponens];
|miz}));;

let K4LR_or_comm = Miz3_inline.prove
 (`!p q . |~ (p || q) <=> |~ (q || p)`,
  ("@binding:GL/k4lr.ml:335:4:K4LR_or_comm:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) || (q:form)) =
    (|~ :form->bool) ((q:form) || (p:form)) [1] by MESON_TAC
  [K4LR_or_right_th; K4LR_or_left_th; K4LR_modusponens; K4LR_disj_imp];
|miz}));;

let K4LR_or_assoc = Miz3_inline.prove
 (`!p q r. |~ ((p || q) || r) <=> |~ (p || (q || r))`,
  ("@binding:GL/k4lr.ml:340:4:K4LR_or_assoc:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) (((p:form) || (q:form)) || (r:form)) =
    (|~ :form->bool) ((p:form) || (q:form) || (r:form)) [1] by MESON_TAC
  [K4LR_or_right_th; K4LR_or_left_th; K4LR_modusponens; K4LR_disj_imp];
|miz}));;

let K4LR_or_intror = Miz3_inline.prove
 (`!p q. |~ q ==> |~ (p || q)`,
  ("@binding:GL/k4lr.ml:345:4:K4LR_or_intror:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) (q:form)
    ==> (|~ :form->bool) ((p:form) || (q:form)) [1] by MESON_TAC [K4LR_or_left_th; K4LR_modusponens];
|miz}));;

let K4LR_or_introl = Miz3_inline.prove
 (`!p q. |~ p ==> |~ (p || q)`,
  ("@binding:GL/k4lr.ml:349:4:K4LR_or_introl:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) (p:form)
    ==> (|~ :form->bool) ((p:form) || (q:form)) [1] by MESON_TAC [K4LR_or_right_th; K4LR_modusponens];
|miz}));;

let K4LR_or_transl = Miz3_inline.prove
 (`!p q r. |~ (p --> q) ==> |~ (p --> q || r)`,
  ("@binding:GL/k4lr.ml:353:4:K4LR_or_transl:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) --> (q:form))
    ==> (|~ :form->bool) ((p:form) --> (q:form) || (r:form)) [1] by MESON_TAC [K4LR_or_right_th; K4LR_imp_trans];
|miz}));;

let K4LR_or_transr = Miz3_inline.prove
 (`!p q r. |~ (p --> r) ==> |~ (p --> q || r)`,
  ("@binding:GL/k4lr.ml:357:4:K4LR_or_transr:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) --> (r:form))
    ==> (|~ :form->bool) ((p:form) --> (q:form) || (r:form)) [1] by MESON_TAC [K4LR_or_left_th; K4LR_imp_trans];
|miz}));;

let K4LR_frege = Miz3_inline.prove
 (`!p q r. |~ (p --> q --> r) /\ |~ (p --> q) ==> |~ (p --> r)`,
  ("@binding:GL/k4lr.ml:361:4:K4LR_frege:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) --> (q:form) --> (r:form)) /\
    (|~ :form->bool) ((p:form) --> (q:form))
    ==> (|~ :form->bool) ((p:form) --> (r:form)) [1] by MESON_TAC
  [K4LR_axiom_distribimp; K4LR_modusponens; K4LR_shunt; K4LR_ante_conj];
|miz}));;

let K4LR_and_intro = Miz3_inline.prove
 (`!p q r. |~ (p --> q) /\ |~ (p --> r) ==> |~ (p --> q && r)`,
  ("@binding:GL/k4lr.ml:366:4:K4LR_and_intro:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) --> (q:form)) /\
    (|~ :form->bool) ((p:form) --> (r:form))
    ==> (|~ :form->bool) ((p:form) --> (q:form) && (r:form)) [1] by MESON_TAC [K4LR_and_pair_th; K4LR_imp_trans_chain_2];
|miz}));;

let K4LR_not_def = Miz3_inline.prove
 (`!p. |~ (Not p) <=> |~ (p --> False)`,
   ("@binding:GL/k4lr.ml:370:4:K4LR_not_def:0", {miz|!(p:form).
    (|~ :form->bool) (Not (p:form)) =
    (|~ :form->bool) ((p:form) --> (False:form)) [1] by MESON_TAC [K4LR_axiom_not; K4LR_modusponens; K4LR_iff_imp1; K4LR_iff_imp2];
|miz}));;

let K4LR_NC = Miz3_inline.prove
 (`!p. |~ (p  && Not p) <=> |~ False`,
  ("@binding:GL/k4lr.ml:375:4:K4LR_NC:0", {miz|!(p:form).
    (|~ :form->bool) ((p:form) && Not (p:form)) =
    (|~ :form->bool) (False:form) [1] by MESON_TAC [K4LR_not_def; K4LR_modusponens; K4LR_and; K4LR_ex_falso];
|miz}));;

  let K4LR_nc_th = Miz3_inline.prove
   (`!p. |~ (p && Not p --> False)`,
    ("@binding:GL/k4lr.ml:379:6:K4LR_nc_th:0", {miz|!(p:form). (|~ :form->bool) ((p:form) && Not (p:form) --> (False:form)) [1] by MESON_TAC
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
  ("@binding:GL/k4lr.ml:384:4:K4LR_imp_clauses:0", {miz|(!(p:form). (|~ :form->bool) ((p:form) --> (True:form))) /\
(!(p:form).
     (|~ :form->bool) ((p:form) --> (False:form)) =
     (|~ :form->bool) (Not (p:form))) /\
(!(p:form).
     (|~ :form->bool) ((True:form) --> (p:form)) =
     (|~ :form->bool) (p:form)) /\
(!(p:form). (|~ :form->bool) ((False:form) --> (p:form))) [1]
proof
  !(p:form).
      (|~ :form->bool) ((True:form) --> (p:form)) =
      (|~ :form->bool) (p:form) [2]
  proof
    let p be form;
    (|~ :form->bool) ((True:form) --> (p:form))
    ==> (|~ :form->bool) (p:form) [3]
      by MESON_TAC [K4LR_modusponens; K4LR_truth_th];
    (|~ :form->bool) (p:form)
    ==> (|~ :form->bool) ((True:form) --> (p:form)) [4]
      from MESON_TAC [K4LR_add_assum];
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [K4LR_truth_th; K4LR_add_assum; K4LR_not_def; K4LR_ex_falso_th]),2;
|miz}));;

let K4LR_and_left_true_th = Miz3_inline.prove
 (`!p. |~ (True && p <-> p)`,
  ("@binding:GL/k4lr.ml:394:4:K4LR_and_left_true_th:0", {miz|!(p:form). (|~ :form->bool) ((True:form) && (p:form) <-> (p:form)) [1]
proof
  let p be form;
  (|~ :form->bool) ((True:form) && (p:form) --> (p:form)) [2]
    by MATCH_ACCEPT_TAC K4LR_and_right_th;
  (|~ :form->bool) ((p:form) --> (True:form)) /\
  (|~ :form->bool) ((p:form) --> (p:form)) [3]
    from REWRITE_TAC [K4LR_imp_refl_th; K4LR_imp_clauses];
  (|~ :form->bool) ((p:form) --> (True:form) && (p:form)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),3;
  (|~ :form->bool) ((True:form) && (p:form) --> (p:form)) /\
  (|~ :form->bool) ((p:form) --> (True:form) && (p:form)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_antisym),5;
|miz}));;

let K4LR_or_and_distr = Miz3_inline.prove
 (`!p q r. |~ ((p || q) && r) ==> |~ ((p && r) || (q && r))`,
  ("@binding:GL/k4lr.ml:401:4:K4LR_or_and_distr:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) (((p:form) || (q:form)) && (r:form))
    ==> (|~ :form->bool) ((p:form) && (r:form) || (q:form) && (r:form)) [1]
proof
  let p q r be form;
  (|~ :form->bool) (r:form)
  ==> (|~ :form->bool) ((p:form) || (q:form))
  ==> (|~ :form->bool) ((p:form) && (r:form) || (q:form) && (r:form)) [2]
  proof
    assume (|~ :form->bool) (r:form) [3];
    assume (|~ :form->bool) ((p:form) || (q:form)) [4];
    (|~ :form->bool) ((p:form) --> (r:form)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [K4LR_add_assum]),4,3;
    (|~ :form->bool) ((p:form) --> (p:form)) /\
    (|~ :form->bool) ((p:form) --> (r:form)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [K4LR_imp_refl_th]),4,3,5;
    (|~ :form->bool) ((p:form) --> (p:form) && (r:form)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC K4LR_and_intro),4,3,6;
    (|~ :form->bool)
    ((p:form) --> (p:form) && (r:form) || (q:form) && (r:form)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC K4LR_or_transl),4,3,7;
    (|~ :form->bool) ((q:form) --> (r:form)) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [K4LR_add_assum]),4,3;
    (|~ :form->bool) ((q:form) --> (q:form)) /\
    (|~ :form->bool) ((q:form) --> (r:form)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [K4LR_imp_refl_th]),4,3,9;
    (|~ :form->bool) ((q:form) --> (q:form) && (r:form)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC K4LR_and_intro),4,3,10;
    (|~ :form->bool)
    ((q:form) --> (p:form) && (r:form) || (q:form) && (r:form)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC K4LR_or_transr),4,3,11;
    (|~ :form->bool)
    ((p:form) --> (p:form) && (r:form) || (q:form) && (r:form)) /\
    (|~ :form->bool)
    ((q:form) --> (p:form) && (r:form) || (q:form) && (r:form)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,8,12;
    (|~ :form->bool) ((p:form) || (q:form)) /\
    (|~ :form->bool)
    ((p:form) --> (p:form) && (r:form) || (q:form) && (r:form)) /\
    (|~ :form->bool)
    ((q:form) --> (p:form) && (r:form) || (q:form) && (r:form)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,13;
    ?(q':form).
        (|~ :form->bool) ((p:form) || (q':form)) /\
        (|~ :form->bool)
        ((p:form) --> (p:form) && (r:form) || (q:form) && (r:form)) /\
        (|~ :form->bool)
        ((q':form) --> (p:form) && (r:form) || (q:form) && (r:form)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "q :form")),4,3,14;
    ?(p':form) (q':form).
        (|~ :form->bool) ((p':form) || (q':form)) /\
        (|~ :form->bool)
        ((p':form) --> (p:form) && (r:form) || (q:form) && (r:form)) /\
        (|~ :form->bool)
        ((q':form) --> (p:form) && (r:form) || (q:form) && (r:form)) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "p:form")),4,3,15;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC K4LR_or_elim),4,3,16;
  (|~ :form->bool) ((p:form) || (q:form)) /\ (|~ :form->bool) (r:form)
  ==> (|~ :form->bool) ((p:form) && (r:form) || (q:form) && (r:form)) [17]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [K4LR_and]),17;
|miz}));;

let K4LR_and_or_distr = Miz3_inline.prove
 (`!p q r. |~ ((p && q) || r) ==> |~ ((p || r) && (q || r))`,
  ("@binding:GL/k4lr.ml:411:4:K4LR_and_or_distr:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) && (q:form) || (r:form))
    ==> (|~ :form->bool)
        (((p:form) || (r:form)) && ((q:form) || (r:form))) [1]
proof
  let p q r be form;
  (|~ :form->bool) ((p:form) && (q:form) || (r:form))
  ==> (|~ :form->bool) ((p:form) || (r:form)) /\
      (|~ :form->bool) ((q:form) || (r:form)) [2]
  proof
    assume (|~ :form->bool) ((p:form) && (q:form) || (r:form)) [3];
    (|~ :form->bool) ((p:form) && (q:form) --> (p:form)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [K4LR_and_left_th; K4LR_and_right_th]),3;
    (|~ :form->bool) ((p:form) && (q:form) --> (p:form) || (r:form)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC K4LR_or_transl),3,4;
    (|~ :form->bool) ((p:form) && (q:form) || (r:form)) /\
    (|~ :form->bool) ((p:form) && (q:form) --> (p:form) || (r:form)) /\
    (|~ :form->bool) ((r:form) --> (p:form) || (r:form)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [K4LR_or_left_th]),3,5;
    ?(p':form) (q:form).
        (|~ :form->bool) ((p':form) || (q:form)) /\
        (|~ :form->bool) ((p':form) --> (p:form) || (r:form)) /\
        (|~ :form->bool) ((q:form) --> (p:form) || (r:form)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "p && q"; parse_term "r:form"]),3,6;
    (|~ :form->bool) ((p:form) || (r:form)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC K4LR_or_elim),3,7;
    (|~ :form->bool) ((p:form) && (q:form) --> (q:form)) [9]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [K4LR_and_left_th; K4LR_and_right_th]),3;
    (|~ :form->bool) ((p:form) && (q:form) --> (q:form) || (r:form)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC K4LR_or_transl),3,9;
    (|~ :form->bool) ((p:form) && (q:form) || (r:form)) /\
    (|~ :form->bool) ((p:form) && (q:form) --> (q:form) || (r:form)) /\
    (|~ :form->bool) ((r:form) --> (q:form) || (r:form)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [K4LR_or_left_th]),3,10;
    ?(p:form) (q':form).
        (|~ :form->bool) ((p:form) || (q':form)) /\
        (|~ :form->bool) ((p:form) --> (q:form) || (r:form)) /\
        (|~ :form->bool) ((q':form) --> (q:form) || (r:form)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "p && q"; parse_term "r:form"]),3,11;
    (|~ :form->bool) ((q:form) || (r:form)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC K4LR_or_elim),3,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,8,13;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [K4LR_and]),2;
|miz}));;

let K4LR_or_and_distr_inv = Miz3_inline.prove
 (`!p q r. |~ ((p && r) || (q && r)) ==> |~ ((p || q) && r)`,
  ("@binding:GL/k4lr.ml:419:4:K4LR_or_and_distr_inv:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) && (r:form) || (q:form) && (r:form))
    ==> (|~ :form->bool) (((p:form) || (q:form)) && (r:form)) [1]
proof
  let p q r be form;
  (|~ :form->bool) ((p:form) && (r:form) || (q:form) && (r:form))
  ==> (|~ :form->bool) (((p:form) || (q:form)) && (r:form)) [2]
  proof
    assume (|~ :form->bool)
           ((p:form) && (r:form) || (q:form) && (r:form)) [3];
    (|~ :form->bool) ((p:form) && (r:form) --> (p:form)) [4]
      from MATCH_ACCEPT_TAC K4LR_and_left_th;
    (|~ :form->bool) ((p:form) && (r:form) --> (p:form) || (q:form)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_or_transl),4;
    (|~ :form->bool) ((p:form) && (r:form) --> (r:form)) [6]
      from REWRITE_TAC [K4LR_and_left_th; K4LR_and_right_th];
    (|~ :form->bool) ((p:form) && (r:form) --> (p:form) || (q:form)) /\
    (|~ :form->bool) ((p:form) && (r:form) --> (r:form)) [7]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,6;
    (|~ :form->bool)
    ((p:form) && (r:form) --> ((p:form) || (q:form)) && (r:form)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),7;
    (|~ :form->bool) ((q:form) && (r:form) --> (q:form)) [9]
      from MATCH_ACCEPT_TAC K4LR_and_left_th;
    (|~ :form->bool) ((q:form) && (r:form) --> (p:form) || (q:form)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_or_transr),9;
    (|~ :form->bool) ((q:form) && (r:form) --> (r:form)) [11]
      from REWRITE_TAC [K4LR_and_left_th; K4LR_and_right_th];
    (|~ :form->bool) ((q:form) && (r:form) --> (p:form) || (q:form)) /\
    (|~ :form->bool) ((q:form) && (r:form) --> (r:form)) [12]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),10,11;
    (|~ :form->bool)
    ((q:form) && (r:form) --> ((p:form) || (q:form)) && (r:form)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),12;
    (|~ :form->bool)
    ((p:form) && (r:form) --> ((p:form) || (q:form)) && (r:form)) /\
    (|~ :form->bool)
    ((q:form) && (r:form) --> ((p:form) || (q:form)) && (r:form)) [14]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),8,13;
    (|~ :form->bool) ((p:form) && (r:form) || (q:form) && (r:form)) /\
    (|~ :form->bool)
    ((p:form) && (r:form) --> ((p:form) || (q:form)) && (r:form)) /\
    (|~ :form->bool)
    ((q:form) && (r:form) --> ((p:form) || (q:form)) && (r:form)) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,14;
    ?(p':form) (q':form).
        (|~ :form->bool) ((p':form) || (q':form)) /\
        (|~ :form->bool)
        ((p':form) --> ((p:form) || (q:form)) && (r:form)) /\
        (|~ :form->bool)
        ((q':form) --> ((p:form) || (q:form)) && (r:form)) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "p && r"; parse_term "q && r"]),3,15;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC K4LR_or_elim),3,16;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let K4LR_or_and_distr_equiv = Miz3_inline.prove
 (`!p q r. |~ ((p || q) && r) <=> |~ ((p && r) || (q && r))`,
  ("@binding:GL/k4lr.ml:428:4:K4LR_or_and_distr_equiv:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) (((p:form) || (q:form)) && (r:form)) =
    (|~ :form->bool) ((p:form) && (r:form) || (q:form) && (r:form)) [1] by MESON_TAC [K4LR_or_and_distr; K4LR_or_and_distr_inv];
|miz}));;

let K4LR_and_or_distr_inv_prelim = Miz3_inline.prove
 (`!p q r. |~ ((p || r) && (q || r)) ==> |~ (q --> (p && q) || r)`,
  ("@binding:GL/k4lr.ml:432:4:K4LR_and_or_distr_inv_prelim:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) (((p:form) || (r:form)) && ((q:form) || (r:form)))
    ==> (|~ :form->bool)
        ((q:form) --> (p:form) && (q:form) || (r:form)) [1]
proof
  let p q r be form;
  (|~ :form->bool) ((q:form) || (r:form))
  ==> (|~ :form->bool) ((p:form) || (r:form))
  ==> (|~ :form->bool) ((q:form) --> (p:form) && (q:form) || (r:form)) [2]
  proof
    assume (|~ :form->bool) ((q:form) || (r:form)) [3];
    assume (|~ :form->bool) ((p:form) || (r:form)) [4];
    (|~ :form->bool)
    ((p:form) && (q:form) --> (p:form) && (q:form) || (r:form)) [5]
      by MIZ3_HOL_CONTEXT ["qr"] (MATCH_ACCEPT_TAC K4LR_or_right_th),3;
    (|~ :form->bool)
    ((p:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) [6]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (MATCH_MP_TAC K4LR_shunt),3,5;
    (|~ :form->bool) ((r:form) --> (p:form) && (q:form) || (r:form)) [7]
      by MIZ3_HOL_CONTEXT ["qr"] (MATCH_ACCEPT_TAC K4LR_or_left_th),3;
    (|~ :form->bool)
    ((r:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) [8]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (MATCH_MP_TAC K4LR_imp_insert),3,7;
    (|~ :form->bool)
    ((p:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) /\
    (|~ :form->bool)
    ((r:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) [9]
      by MIZ3_HOL_BRANCHES ["qr"] 2 (CONJ_TAC),3,6,8;
    (|~ :form->bool) ((p:form) || (r:form)) /\
    (|~ :form->bool)
    ((p:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) /\
    (|~ :form->bool)
    ((r:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) [10]
      by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (ASM_REWRITE_TAC []),4,3,9;
  qed
    by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (MATCH_MP_TAC (SPECL [parse_term "p:form"; parse_term "r:form"] K4LR_or_elim)),4,3,10;
  (|~ :form->bool) ((p:form) || (r:form)) /\
  (|~ :form->bool) ((q:form) || (r:form))
  ==> (|~ :form->bool) ((q:form) --> (p:form) && (q:form) || (r:form)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "pr qr"),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_and]),11;
|miz}));;

let K4LR_and_or_distr_inv = Miz3_inline.prove
 (`!p q r. |~ ((p || r) && (q || r)) ==> |~ ((p && q) || r)`,
  ("@binding:GL/k4lr.ml:441:4:K4LR_and_or_distr_inv:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) (((p:form) || (r:form)) && ((q:form) || (r:form)))
    ==> (|~ :form->bool) ((p:form) && (q:form) || (r:form)) [1]
proof
  let p q r be form;
  (|~ :form->bool) ((q:form) || (r:form))
  ==> (|~ :form->bool) ((p:form) || (r:form))
  ==> (|~ :form->bool) ((p:form) && (q:form) || (r:form)) [2]
  proof
    assume (|~ :form->bool) ((q:form) || (r:form)) [3];
    assume (|~ :form->bool) ((p:form) || (r:form)) [4];
    (|~ :form->bool)
    ((p:form) && (q:form) --> (p:form) && (q:form) || (r:form)) [5]
      from MATCH_ACCEPT_TAC K4LR_or_right_th;
    (|~ :form->bool)
    ((p:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_shunt),5;
    (|~ :form->bool)
    ((q:form) --> (p:form) --> (p:form) && (q:form) || (r:form)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_swap),6;
    (|~ :form->bool) ((r:form) --> (p:form) && (q:form) || (r:form)) [8]
      from MATCH_ACCEPT_TAC K4LR_or_left_th;
    (|~ :form->bool)
    ((r:form) --> (p:form) --> (p:form) && (q:form) || (r:form)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_insert),8;
    (|~ :form->bool)
    ((q:form) --> (p:form) --> (p:form) && (q:form) || (r:form)) /\
    (|~ :form->bool)
    ((r:form) --> (p:form) --> (p:form) && (q:form) || (r:form)) [10]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),7,9;
    (|~ :form->bool) ((q:form) || (r:form)) /\
    (|~ :form->bool)
    ((q:form) --> (p:form) --> (p:form) && (q:form) || (r:form)) /\
    (|~ :form->bool)
    ((r:form) --> (p:form) --> (p:form) && (q:form) || (r:form)) [11]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (ASM_REWRITE_TAC []),3,10;
    (|~ :form->bool) ((p:form) --> (p:form) && (q:form) || (r:form)) [12]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (MATCH_MP_TAC (SPECL [parse_term "q:form"; parse_term "r:form"] K4LR_or_elim)),3,11;
    (|~ :form->bool) ((p:form) --> (p:form) && (q:form) || (r:form)) /\
    (|~ :form->bool) ((r:form) --> (p:form) && (q:form) || (r:form)) [13]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (REWRITE_TAC [K4LR_or_left_th]),3,12;
    (|~ :form->bool) ((p:form) || (r:form)) /\
    (|~ :form->bool) ((p:form) --> (p:form) && (q:form) || (r:form)) /\
    (|~ :form->bool) ((r:form) --> (p:form) && (q:form) || (r:form)) [14]
      by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (ASM_REWRITE_TAC []),4,3,13;
  qed
    by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (MATCH_MP_TAC (SPECL [parse_term "p:form"; parse_term "r:form"] K4LR_or_elim)),4,3,14;
  (|~ :form->bool) ((p:form) || (r:form)) /\
  (|~ :form->bool) ((q:form) || (r:form))
  ==> (|~ :form->bool) ((p:form) && (q:form) || (r:form)) [15]
    by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "pr qr"),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_and]),15;
|miz}));;

let K4LR_and_or_distr_equiv = Miz3_inline.prove
 (`!p q r. |~ ((p && q) || r) <=> |~ ((p || r) && (q || r))`,
  ("@binding:GL/k4lr.ml:453:4:K4LR_and_or_distr_equiv:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) && (q:form) || (r:form)) =
    (|~ :form->bool) (((p:form) || (r:form)) && ((q:form) || (r:form))) [1] by MESON_TAC [K4LR_and_or_distr; K4LR_and_or_distr_inv];
|miz}));;

let K4LR_DOUBLENEG_CL = Miz3_inline.prove
 (`!p. |~ (Not(Not p)) ==> |~ p`,
 ("@binding:GL/k4lr.ml:457:4:K4LR_DOUBLENEG_CL:0", {miz|!(p:form).
    (|~ :form->bool) (Not Not (p:form)) ==> (|~ :form->bool) (p:form) [1] by MESON_TAC [K4LR_not_not_th; K4LR_modusponens; K4LR_iff_imp1; K4LR_iff_imp2];
|miz}));;

let K4LR_DOUBLENEG = Miz3_inline.prove
 (`!p. |~ p ==> |~ (Not(Not p))`,
  ("@binding:GL/k4lr.ml:461:4:K4LR_DOUBLENEG:0", {miz|!(p:form).
    (|~ :form->bool) (p:form) ==> (|~ :form->bool) (Not Not (p:form)) [1] by MESON_TAC [K4LR_not_not_th; K4LR_modusponens; K4LR_iff_imp1; K4LR_iff_imp2];
|miz}));;

let K4LR_and_eq_or = Miz3_inline.prove
 (`!p q. |~ (p || q) <=> |~ (Not(Not p && Not q))`,
  ("@binding:GL/k4lr.ml:465:4:K4LR_and_eq_or:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) || (q:form)) =
    (|~ :form->bool) (Not (Not (p:form) && Not (q:form))) [1] by MESON_TAC [K4LR_modusponens; K4LR_axiom_or; K4LR_iff_imp1; K4LR_iff_imp2];
|miz}));;

let K4LR_tnd_th = Miz3_inline.prove
 (`!p. |~ (p || Not p)`,
  ("@binding:GL/k4lr.ml:469:4:K4LR_tnd_th:0", {miz|!(p:form). (|~ :form->bool) ((p:form) || Not (p:form)) [1]
proof
  let p be form;
  (|~ :form->bool) (Not (p:form) && Not Not (p:form) --> (False:form)) [2]
    by MESON_TAC [K4LR_nc_th];
  (|~ :form->bool) (Not (Not (p:form) && Not Not (p:form))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_not_def]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_and_eq_or]),3;
|miz}));;

let K4LR_iff_mp = Miz3_inline.prove
 (`!p q. |~ (p <-> q) /\ |~ p ==> |~ q`,
  ("@binding:GL/k4lr.ml:474:4:K4LR_iff_mp:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) <-> (q:form)) /\
    (|~ :form->bool) (p:form)
    ==> (|~ :form->bool) (q:form) [1] by MESON_TAC [K4LR_iff_imp1; K4LR_modusponens];
|miz}));;

let K4LR_and_subst = Miz3_inline.prove
 (`!p p' q q'. |~ (p <-> p') /\ |~ (q <-> q')
               ==> (|~ (p && q) <=> |~ (p' && q'))`,
  ("@binding:GL/k4lr.ml:478:4:K4LR_and_subst:0", {miz|!(p:form) (p':form) (q:form) (q':form).
    (|~ :form->bool) ((p:form) <-> (p':form)) /\
    (|~ :form->bool) ((q:form) <-> (q':form))
    ==> (|~ :form->bool) ((p:form) && (q:form)) =
        (|~ :form->bool) ((p':form) && (q':form)) [1]
proof
  !(p:form) (q:form) (p':form) (q':form).
      (|~ :form->bool) ((q:form) <-> (q':form))
      ==> (|~ :form->bool) ((p:form) <-> (p':form))
      ==> (|~ :form->bool) ((p:form) && (q:form)) =
          (|~ :form->bool) ((p':form) && (q':form)) [2]
  proof
    let p q p' q' be form;
    assume (|~ :form->bool) ((q:form) <-> (q':form)) [3];
    assume (|~ :form->bool) ((p:form) <-> (p':form)) [4];
    ((|~ :form->bool) (p:form) /\ (|~ :form->bool) (q:form)) =
    ((|~ :form->bool) (p':form) /\ (|~ :form->bool) (q':form)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [K4LR_iff_mp; K4LR_iff_sym]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [K4LR_and]),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let K4LR_imp_mono_th = Miz3_inline.prove
 (`!p p' q q'. |~ ((p' --> p) && (q --> q') --> (p --> q) --> (p' --> q'))`,
  ("@binding:GL/k4lr.ml:484:4:K4LR_imp_mono_th:0", {miz|!(p:form) (p':form) (q:form) (q':form).
    (|~ :form->bool)
    (((p':form) --> (p:form)) && ((q:form) --> (q':form)) -->
     ((p:form) --> (q:form)) -->
     (p':form) -->
     (q':form)) [1]
proof
  !(p:form) (q:form) (p':form) (q':form).
      (|~ :form->bool)
      (((p':form) --> (p:form)) && ((q:form) --> (q':form)) -->
       ((p:form) --> (q:form)) -->
       (p':form) -->
       (q':form)) [2]
  proof
    let p q p' q' be form;
    (|~ :form->bool)
    (((p':form) --> (p:form)) -->
    ((q:form) --> (q':form)) -->
    ((p:form) --> (q:form)) -->
    (p':form) -->
    (q':form)) [3] by MATCH_ACCEPT_TAC
  (Miz3_import_facts.get "@binding:GL/k4lr.ml:168:4:K4LR_imp_mono_th:0");
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_ante_conj),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let K4LR_imp_mono = Miz3_inline.prove
 (`!p p' q q'. |~ (p' --> p) /\ |~ (q --> q')
               ==> |~ ((p --> q) --> (p' --> q'))`,
  ("@binding:GL/k4lr.ml:489:4:K4LR_imp_mono:0", {miz|!(p:form) (p':form) (q:form) (q':form).
    (|~ :form->bool) ((p':form) --> (p:form)) /\
    (|~ :form->bool) ((q:form) --> (q':form))
    ==> (|~ :form->bool)
        (((p:form) --> (q:form)) --> (p':form) --> (q':form)) [1]
proof
  !(p:form) (p':form) (q:form) (q':form).
      (|~ :form->bool)
      (((p':form) --> (p:form)) && ((q:form) --> (q':form)))
      ==> (|~ :form->bool)
          (((p:form) --> (q:form)) --> (p':form) --> (q':form)) [2]
    by MESON_TAC [K4LR_modusponens; K4LR_imp_mono_th];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM K4LR_and]),2;
|miz}));;

let K4LR_iff = Miz3_inline.prove
 (`!p q. |~ (p <-> q) ==> (|~ p <=> |~ q)`,
  ("@binding:GL/k4lr.ml:495:4:K4LR_iff:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) <-> (q:form))
    ==> (|~ :form->bool) (p:form) = (|~ :form->bool) (q:form) [1] by MESON_TAC [K4LR_iff_imp1; K4LR_iff_imp2; K4LR_modusponens];
|miz}));;

let K4LR_iff_def = Miz3_inline.prove
 (`!p q. |~ (p <-> q) <=> |~ (p --> q) /\ |~ (q --> p)`,
  ("@binding:GL/k4lr.ml:499:4:K4LR_iff_def:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) <-> (q:form)) =
    ((|~ :form->bool) ((p:form) --> (q:form)) /\
     (|~ :form->bool) ((q:form) --> (p:form))) [1]
proof
  !(q:form) (p:form).
      (|~ :form->bool) ((p:form) <-> (q:form)) =
      ((|~ :form->bool) ((p:form) --> (q:form)) /\
       (|~ :form->bool) ((q:form) --> (p:form))) [2]
  proof
    let q p be form;
    (|~ :form->bool) ((p:form) <-> (q:form))
    ==> (|~ :form->bool) ((p:form) --> (q:form)) /\
        (|~ :form->bool) ((q:form) --> (p:form)) [3]
      by MESON_TAC [K4LR_iff_imp1; K4LR_iff_imp2];
    (|~ :form->bool) ((p:form) --> (q:form)) /\
    (|~ :form->bool) ((q:form) --> (p:form))
    ==> (|~ :form->bool) ((p:form) <-> (q:form)) [4]
      from MATCH_ACCEPT_TAC K4LR_imp_antisym;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let K4LR_not_subst = Miz3_inline.prove
 (`!p q. |~ (p <-> q) ==> |~ (Not p <-> Not q)`,
  ("@binding:GL/k4lr.ml:505:4:K4LR_not_subst:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) <-> (q:form))
    ==> (|~ :form->bool) (Not (p:form) <-> Not (q:form)) [1] by MESON_TAC [K4LR_iff_def; K4LR_iff_imp2; K4LR_contrapos];
|miz}));;

let K4LR_and_rigth_true_th = Miz3_inline.prove
 (`!p. |~ (p && True <-> p)`,
  ("@binding:GL/k4lr.ml:509:4:K4LR_and_rigth_true_th:0", {miz|!(p:form). (|~ :form->bool) ((p:form) && (True:form) <-> (p:form)) [1]
proof
  let p be form;
  (|~ :form->bool) ((p:form) && (True:form) --> (p:form)) [2]
    by MATCH_ACCEPT_TAC K4LR_and_left_th;
  (|~ :form->bool) (True:form) [3] from MATCH_ACCEPT_TAC K4LR_truth_th;
  (|~ :form->bool) ((p:form) --> (True:form)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_add_assum),3;
  (|~ :form->bool) ((p:form) --> (p:form)) /\
  (|~ :form->bool) ((p:form) --> (True:form)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_imp_refl_th]),4;
  (|~ :form->bool) ((p:form) --> (p:form) && (True:form)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),5;
  (|~ :form->bool) ((p:form) && (True:form) --> (p:form)) /\
  (|~ :form->bool) ((p:form) --> (p:form) && (True:form)) [7]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_iff_def]),7;
|miz}));;

let K4LR_and_comm_th = Miz3_inline.prove
 (`!p q. |~ (p && q <-> q && p)`,
  ("@binding:GL/k4lr.ml:516:4:K4LR_and_comm_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool) ((p:form) && (q:form) <-> (q:form) && (p:form)) [1]
proof
  !(p:form) (q:form).
      (|~ :form->bool) ((p:form) && (q:form) --> (q:form) && (p:form)) [2]
    by MESON_TAC [K4LR_and_intro; K4LR_and_left_th; K4LR_and_right_th];
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "!p q. |~ (p && q --> q && p)")
  (fun th -> MESON_TAC [th; K4LR_iff_def])),2;
|miz}));;

let K4LR_and_assoc_th = Miz3_inline.prove
 (`!p q r. |~ ((p && q) && r <-> p && (q && r))`,
  ("@binding:GL/k4lr.ml:522:4:K4LR_and_assoc_th:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool)
    (((p:form) && (q:form)) && (r:form) <->
     (p:form) && (q:form) && (r:form)) [1]
proof
  let p q r be form;
  (|~ :form->bool) (((p:form) && (q:form)) && (r:form) --> (p:form)) /\
  (|~ :form->bool)
  (((p:form) && (q:form)) && (r:form) --> (q:form) && (r:form)) [2] by MESON_TAC
  [K4LR_and_left_th; K4LR_and_right_th; K4LR_imp_trans; K4LR_and_intro];
  (|~ :form->bool)
  (((p:form) && (q:form)) && (r:form) -->
   (p:form) && (q:form) && (r:form)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),2;
  (|~ :form->bool)
  ((p:form) && (q:form) && (r:form) --> (p:form) && (q:form)) /\
  (|~ :form->bool) ((p:form) && (q:form) && (r:form) --> (r:form)) [4] from MESON_TAC
  [K4LR_and_left_th; K4LR_and_right_th; K4LR_imp_trans; K4LR_and_intro];
  (|~ :form->bool)
  ((p:form) && (q:form) && (r:form) -->
   ((p:form) && (q:form)) && (r:form)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),4;
  (|~ :form->bool)
  (((p:form) && (q:form)) && (r:form) -->
   (p:form) && (q:form) && (r:form)) /\
  (|~ :form->bool)
  ((p:form) && (q:form) && (r:form) -->
   ((p:form) && (q:form)) && (r:form)) [6]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_antisym),6;
|miz}));;

let K4LR_and_subst_th = Miz3_inline.prove
 (`!p p' q q'. |~ (p <-> p') /\ |~ (q <-> q')
               ==> |~ (p && q <-> p' && q')`,
  ("@binding:GL/k4lr.ml:529:4:K4LR_and_subst_th:0", {miz|!(p:form) (p':form) (q:form) (q':form).
    (|~ :form->bool) ((p:form) <-> (p':form)) /\
    (|~ :form->bool) ((q:form) <-> (q':form))
    ==> (|~ :form->bool)
        ((p:form) && (q:form) <-> (p':form) && (q':form)) [1]
proof
  !(p:form) (q:form) (p':form) (q':form).
      (|~ :form->bool) ((q:form) <-> (q':form))
      ==> (|~ :form->bool) ((p:form) <-> (p':form))
      ==> (|~ :form->bool)
          ((p:form) && (q:form) --> (p':form) && (q':form)) [2]
  proof
    let p q p' q' be form;
    assume (|~ :form->bool) ((q:form) <-> (q':form)) [3];
    assume (|~ :form->bool) ((p:form) <-> (p':form)) [4];
    (|~ :form->bool) ((p:form) --> (p':form)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [K4LR_iff_imp1]),4,3;
    (|~ :form->bool) ((p:form) && (q:form) --> (p:form)) /\
    (|~ :form->bool) ((p:form) --> (p':form)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [K4LR_and_left_th]),4,3,5;
    ?(q':form).
        (|~ :form->bool) ((p:form) && (q:form) --> (q':form)) /\
        (|~ :form->bool) ((q':form) --> (p':form)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "p:form")),4,3,6;
    (|~ :form->bool) ((p:form) && (q:form) --> (p':form)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC K4LR_imp_trans),4,3,7;
    (|~ :form->bool) ((q:form) --> (q':form)) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [K4LR_iff_imp1]),4,3;
    (|~ :form->bool) ((p:form) && (q:form) --> (q:form)) /\
    (|~ :form->bool) ((q:form) --> (q':form)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [K4LR_and_right_th]),4,3,9;
    ?(q'':form).
        (|~ :form->bool) ((p:form) && (q:form) --> (q'':form)) /\
        (|~ :form->bool) ((q'':form) --> (q':form)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "q:form")),4,3,10;
    (|~ :form->bool) ((p:form) && (q:form) --> (q':form)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC K4LR_imp_trans),4,3,11;
    (|~ :form->bool) ((p:form) && (q:form) --> (p':form)) /\
    (|~ :form->bool) ((p:form) && (q:form) --> (q':form)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,8,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC K4LR_and_intro),4,3,13;
  !(p:form) (p':form) (q:form) (q':form).
      (|~ :form->bool) ((p:form) <-> (p':form)) /\
      (|~ :form->bool) ((q:form) <-> (q':form))
      ==> (|~ :form->bool)
          ((p:form) && (q:form) --> (p':form) && (q':form)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!p p' q q'. |~ (p <-> p') /\\ |~ (q <-> q')\n                 ==> |~ (p && q --> p' && q')")
  (fun th -> MESON_TAC [th; K4LR_iff_def])),14;
|miz}));;

let K4LR_imp_subst = Miz3_inline.prove
 (`!p p' q q'. |~ (p <-> p') /\ |~ (q <-> q')
               ==> |~ ((p --> q) <-> (p' --> q'))`,
  ("@binding:GL/k4lr.ml:542:4:K4LR_imp_subst:0", {miz|!(p:form) (p':form) (q:form) (q':form).
    (|~ :form->bool) ((p:form) <-> (p':form)) /\
    (|~ :form->bool) ((q:form) <-> (q':form))
    ==> (|~ :form->bool)
        ((p:form) --> (q:form) <-> (p':form) --> (q':form)) [1]
proof
  !(p:form) (q:form) (p':form) (q':form).
      (|~ :form->bool) ((p:form) <-> (p':form)) /\
      (|~ :form->bool) ((q:form) <-> (q':form))
      ==> (|~ :form->bool)
          ((p:form) --> (q:form) <-> (p':form) --> (q':form)) [2]
  proof
    let p q p' q' be form;
    (|~ :form->bool) ((q:form) <-> (q':form))
    ==> (|~ :form->bool) ((p:form) <-> (p':form))
    ==> (|~ :form->bool)
        ((p:form) --> (q:form) <-> (p':form) --> (q':form)) [3]
    proof
      assume (|~ :form->bool) ((q:form) <-> (q':form)) [4];
      assume (|~ :form->bool) ((p:form) <-> (p':form)) [5];
      !(p:form) (q:form) (p':form) (q':form).
          (|~ :form->bool) ((p:form) <-> (p':form)) /\
          (|~ :form->bool) ((q:form) <-> (q':form))
          ==> (|~ :form->bool)
              (((p:form) --> (q:form)) --> (p':form) --> (q':form)) [6]
      proof
        let p q p' q' be form;
        (|~ :form->bool) ((q:form) <-> (q':form))
        ==> (|~ :form->bool) ((p:form) <-> (p':form))
        ==> (|~ :form->bool)
            (((p:form) --> (q:form)) --> (p':form) --> (q':form)) [7]
        proof
          assume (|~ :form->bool) ((q:form) <-> (q':form)) [8];
          assume (|~ :form->bool) ((p:form) <-> (p':form)) [9];
          (|~ :form->bool) ((p':form) --> (p:form)) /\
          (|~ :form->bool) ((q:form) --> (q':form)) [10]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [K4LR_iff_imp1; K4LR_iff_sym]),9,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC K4LR_imp_mono),9,8,10;
      qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),7;
      (|~ :form->bool) ((q:form) <-> (q':form)) /\
      (|~ :form->bool) ((p:form) <-> (p':form))
      ==> (|~ :form->bool)
          (((p:form) --> (q:form)) --> (p':form) --> (q':form)) /\
          (|~ :form->bool)
          (((p':form) --> (q':form)) --> (p:form) --> (q:form)) [11] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!p q p' q'.\n                  |~ (p <-> p') /\\ |~ (q <-> q')\n                  ==> |~ ((p --> q) --> (p' --> q'))")
  (fun th -> MESON_TAC [th; K4LR_iff_sym])),6;
      (|~ :form->bool)
      (((p:form) --> (q:form)) --> (p':form) --> (q':form)) /\
      (|~ :form->bool)
      (((p':form) --> (q':form)) --> (p:form) --> (q:form)) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),5,4,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [K4LR_iff_def]),5,4,12;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let K4LR_de_morgan_and_th = Miz3_inline.prove
 (`!p q. |~ (Not (p && q) <-> Not p || Not q)`,
  ("@binding:GL/k4lr.ml:554:4:K4LR_de_morgan_and_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    (Not ((p:form) && (q:form)) <-> Not (p:form) || Not (q:form)) [1]
proof
  let p q be form;
  (|~ :form->bool) (Not Not (p:form) <-> (p:form)) [2]
    by MATCH_ACCEPT_TAC K4LR_not_not_th;
  (|~ :form->bool) (Not Not (q:form) <-> (q:form)) [3]
    from MATCH_ACCEPT_TAC K4LR_not_not_th;
  (|~ :form->bool) (Not Not (p:form) <-> (p:form)) /\
  (|~ :form->bool) (Not Not (q:form) <-> (q:form)) [4]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
  (|~ :form->bool)
  (Not Not (p:form) && Not Not (q:form) <-> (p:form) && (q:form)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_subst_th),4;
  (|~ :form->bool)
  ((p:form) && (q:form) <-> Not Not (p:form) && Not Not (q:form)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [K4LR_iff_sym]),5;
  (|~ :form->bool)
  (Not ((p:form) && (q:form)) <->
   Not (Not Not (p:form) && Not Not (q:form))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_not_subst),6;
  (|~ :form->bool)
  (Not (p:form) || Not (q:form) <->
   Not (Not Not (p:form) && Not Not (q:form))) [8]
    from MATCH_ACCEPT_TAC K4LR_axiom_or;
  (|~ :form->bool)
  (Not (Not Not (p:form) && Not Not (q:form)) <->
   Not (p:form) || Not (q:form)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [K4LR_iff_sym]),8;
  (|~ :form->bool)
  (Not ((p:form) && (q:form)) <->
   Not (Not Not (p:form) && Not Not (q:form))) /\
  (|~ :form->bool)
  (Not (Not Not (p:form) && Not Not (q:form)) <->
   Not (p:form) || Not (q:form)) [10]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),7,9;
  ?(q':form).
      (|~ :form->bool) (Not ((p:form) && (q:form)) <-> (q':form)) /\
      (|~ :form->bool) ((q':form) <-> Not (p:form) || Not (q:form)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Not (Not (Not p) && Not (Not q))")),10;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_trans),11;
|miz}));;

let K4LR_iff_sym_th = Miz3_inline.prove
 (`!p q. |~ ((p <-> q) <-> (q <-> p))`,
  ("@binding:GL/k4lr.ml:563:4:K4LR_iff_sym_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    (((p:form) <-> (q:form)) <-> (q:form) <-> (p:form)) [1]
proof
  !(q:form) (p:form).
      (|~ :form->bool)
      (((p:form) <-> (q:form)) <-> (q:form) <-> (p:form)) [2]
  proof
    let q p be form;
    (|~ :form->bool)
    (((q:form) <-> (p:form)) <->
    ((q:form) --> (p:form)) && ((p:form) --> (q:form))) /\
    (|~ :form->bool)
    (((q:form) --> (p:form)) && ((p:form) --> (q:form)) <->
    ((p:form) --> (q:form)) && ((q:form) --> (p:form))) [3]
      by REWRITE_TAC [K4LR_iff_def_th; K4LR_and_comm_th];
    ?(q':form).
        (|~ :form->bool) (((q:form) <-> (p:form)) <-> (q':form)) /\
        (|~ :form->bool)
        ((q':form) <->
         ((p:form) --> (q:form)) && ((q:form) --> (p:form))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q --> p) && (p --> q)")),3;
    (|~ :form->bool)
    (((q:form) <-> (p:form)) <->
     ((p:form) --> (q:form)) && ((q:form) --> (p:form))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_trans),4;
    (|~ :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) <->
     (q:form) <->
     (p:form)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [K4LR_iff_sym]),5;
    (|~ :form->bool)
    (((p:form) <-> (q:form)) <->
     ((p:form) --> (q:form)) && ((q:form) --> (p:form))) /\
    (|~ :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) <->
     (q:form) <->
     (p:form)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [K4LR_iff_def_th]),6;
    ?(q':form).
        (|~ :form->bool) (((p:form) <-> (q:form)) <-> (q':form)) /\
        (|~ :form->bool) ((q':form) <-> (q:form) <-> (p:form)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p --> q) && (q --> p)")),7;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_trans),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let K4LR_iff_true_th = Miz3_inline.prove
 (`(!p. |~ ((p <-> True) <-> p)) /\
   (!p. |~ ((True <-> p) <-> p))`,
  ("@binding:GL/k4lr.ml:572:4:K4LR_iff_true_th:0", {miz|(!(p:form). (|~ :form->bool) (((p:form) <-> (True:form)) <-> (p:form))) /\
(!(p:form). (|~ :form->bool) (((True:form) <-> (p:form)) <-> (p:form))) [1]
proof
  !(p:form). (|~ :form->bool) (((p:form) <-> (True:form)) <-> (p:form)) [2]
  proof
    let p be form;
    (|~ :form->bool)
    (((p:form) <-> (True:form)) --> (True:form) --> (p:form)) [3]
      by MATCH_ACCEPT_TAC K4LR_axiom_iffimp2;
    (|~ :form->bool) (True:form) [4] from MATCH_ACCEPT_TAC K4LR_truth_th;
    (|~ :form->bool) (((True:form) --> (p:form)) --> (True:form)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_add_assum),4;
    (|~ :form->bool)
    (((True:form) --> (p:form)) --> (True:form) --> (p:form)) /\
    (|~ :form->bool) (((True:form) --> (p:form)) --> (True:form)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_imp_refl_th]),5;
    (|~ :form->bool)
    (((True:form) --> (p:form)) -->
     ((True:form) --> (p:form)) && (True:form)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),6;
    (|~ :form->bool)
    (((True:form) --> (p:form)) -->
     ((True:form) --> (p:form)) && (True:form)) /\
    (|~ :form->bool)
    (((True:form) --> (p:form)) && (True:form) --> (p:form)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_modusponens_th]),7;
    ?(q:form).
        (|~ :form->bool) (((True:form) --> (p:form)) --> (q:form)) /\
        (|~ :form->bool) ((q:form) --> (p:form)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(True --> p) && True")),8;
    (|~ :form->bool) (((True:form) --> (p:form)) --> (p:form)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),9;
    (|~ :form->bool)
    (((p:form) <-> (True:form)) --> (True:form) --> (p:form)) /\
    (|~ :form->bool) (((True:form) --> (p:form)) --> (p:form)) [11]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,10;
    ?(q:form).
        (|~ :form->bool) (((p:form) <-> (True:form)) --> (q:form)) /\
        (|~ :form->bool) ((q:form) --> (p:form)) [12]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "True --> p")),11;
    (|~ :form->bool) (((p:form) <-> (True:form)) --> (p:form)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),12;
    (|~ :form->bool) ((p:form) --> (p:form) --> (True:form)) [14]
      from SIMP_TAC [K4LR_add_assum; K4LR_truth_th];
    (|~ :form->bool) ((p:form) --> (p:form) --> (True:form)) /\
    (|~ :form->bool) ((p:form) --> (True:form) --> (p:form)) [15]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_axiom_addimp]),14;
    (|~ :form->bool)
    ((p:form) -->
     ((p:form) --> (True:form)) && ((True:form) --> (p:form))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),15;
    (|~ :form->bool)
    (((p:form) --> (True:form)) && ((True:form) --> (p:form)) -->
     ((p:form) <-> (True:form))) [17]
      from MESON_TAC [K4LR_iff_def_th; K4LR_iff_imp2];
    (|~ :form->bool)
    ((p:form) -->
     ((p:form) --> (True:form)) && ((True:form) --> (p:form))) /\
    (|~ :form->bool)
    (((p:form) --> (True:form)) && ((True:form) --> (p:form)) -->
     ((p:form) <-> (True:form))) [18]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),16,17;
    ?(q:form).
        (|~ :form->bool) ((p:form) --> (q:form)) /\
        (|~ :form->bool) ((q:form) --> ((p:form) <-> (True:form))) [19]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p --> True) && (True --> p)")),18;
    (|~ :form->bool) ((p:form) --> ((p:form) <-> (True:form))) [20]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),19;
    (|~ :form->bool) (((p:form) <-> (True:form)) --> (p:form)) /\
    (|~ :form->bool) ((p:form) --> ((p:form) <-> (True:form))) [21]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),13,20;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_antisym),21;
  (!(p:form).
       (|~ :form->bool) (((p:form) <-> (True:form)) <-> (p:form)))
  ==> (!(p:form).
           (|~ :form->bool) (((p:form) <-> (True:form)) <-> (p:form))) /\
      (!(p:form).
           (|~ :form->bool) (((True:form) <-> (p:form)) <-> (p:form))) [22]
  proof
    assume !(p:form).
               (|~ :form->bool)
               (((p:form) <-> (True:form)) <-> (p:form)) [23];
    !(p:form).
        (|~ :form->bool) (((True:form) <-> (p:form)) <-> (p:form)) [24]
    proof
      let p be form;
      (|~ :form->bool)
      (((True:form) <-> (p:form)) <-> (p:form) <-> (True:form)) /\
      (|~ :form->bool) (((p:form) <-> (True:form)) <-> (p:form)) [25]
        by MIZ3_HOL_CONTEXT ["1"] (ASM_REWRITE_TAC
  [Miz3_import_facts.get "@binding:GL/k4lr.ml:563:4:K4LR_iff_sym_th:0"]),23;
      ?(q:form).
          (|~ :form->bool) (((True:form) <-> (p:form)) <-> (q:form)) /\
          (|~ :form->bool) ((q:form) <-> (p:form)) [26]
        by MIZ3_HOL_BRANCHES ["1"] 1 (EXISTS_TAC (parse_term "p <-> True")),23,25;
    qed by MIZ3_HOL_BRANCHES ["1"] 1 (MATCH_MP_TAC K4LR_iff_trans),23,26;
    (!(p:form).
         (|~ :form->bool) (((p:form) <-> (True:form)) <-> (p:form))) /\
    (!(p:form).
         (|~ :form->bool) (((True:form) <-> (p:form)) <-> (p:form))) [27]
      by MIZ3_HOL_BRANCHES ["1"] 1 (ASM_REWRITE_TAC []),23,24;
  qed by MIZ3_HOL_BRANCHES ["1"] 1 (ALL_TAC),23,27;
qed
  by MIZ3_HOL_BRANCHES [] 2 (CLAIM_TAC "1" (parse_term "!p. |~ ((p <-> True) <-> p)")),2,22;
|miz}));;

let K4LR_or_subst_th = Miz3_inline.prove
 (`!p p' q q'. |~ (p <-> p') /\ |~ (q <-> q')
               ==> |~ (p || q <-> p' || q')`,
  ("@binding:GL/k4lr.ml:594:4:K4LR_or_subst_th:0", {miz|!(p:form) (p':form) (q:form) (q':form).
    (|~ :form->bool) ((p:form) <-> (p':form)) /\
    (|~ :form->bool) ((q:form) <-> (q':form))
    ==> (|~ :form->bool)
        ((p:form) || (q:form) <-> (p':form) || (q':form)) [1]
proof
  !(p:form) (q:form) (p':form) (q':form).
      (|~ :form->bool) ((q:form) <-> (q':form))
      ==> (|~ :form->bool) ((p:form) <-> (p':form))
      ==> (|~ :form->bool)
          ((p:form) || (q:form) --> (p':form) || (q':form)) [2]
  proof
    let p q p' q' be form;
    assume (|~ :form->bool) ((q:form) <-> (q':form)) [3];
    assume (|~ :form->bool) ((p:form) <-> (p':form)) [4];
    (|~ :form->bool) ((p':form) --> (p':form) || (q':form)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (MATCH_ACCEPT_TAC K4LR_or_right_th),4,3;
    (|~ :form->bool)
    ((p:form) --> (p':form) --> (p':form) || (q':form)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC K4LR_add_assum),4,3,5;
    (|~ :form->bool) ((p:form) --> (p':form)) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [K4LR_iff_imp1]),4,3;
    (|~ :form->bool)
    ((p:form) --> (p':form) --> (p':form) || (q':form)) /\
    (|~ :form->bool) ((p:form) --> (p':form)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,6,7;
    ?(q:form).
        (|~ :form->bool)
        ((p:form) --> (q:form) --> (p':form) || (q':form)) /\
        (|~ :form->bool) ((p:form) --> (q:form)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "p':form")),4,3,8;
    (|~ :form->bool) ((p:form) --> (p':form) || (q':form)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC K4LR_frege),4,3,9;
    (|~ :form->bool) ((q':form) --> (p':form) || (q':form)) [11]
      by MIZ3_HOL_CONTEXT [""; ""] (MATCH_ACCEPT_TAC K4LR_or_left_th),4,3;
    (|~ :form->bool)
    ((q:form) --> (q':form) --> (p':form) || (q':form)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC K4LR_add_assum),4,3,11;
    (|~ :form->bool) ((q:form) --> (q':form)) [13]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [K4LR_iff_imp1]),4,3;
    (|~ :form->bool)
    ((q:form) --> (q':form) --> (p':form) || (q':form)) /\
    (|~ :form->bool) ((q:form) --> (q':form)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,12,13;
    ?(q'':form).
        (|~ :form->bool)
        ((q:form) --> (q'':form) --> (p':form) || (q':form)) /\
        (|~ :form->bool) ((q:form) --> (q'':form)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "q':form")),4,3,14;
    (|~ :form->bool) ((q:form) --> (p':form) || (q':form)) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC K4LR_frege),4,3,15;
    (|~ :form->bool) ((p:form) --> (p':form) || (q':form)) /\
    (|~ :form->bool) ((q:form) --> (p':form) || (q':form)) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,10,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [K4LR_disj_imp]),4,3,17;
  !(p:form) (p':form) (q:form) (q':form).
      (|~ :form->bool) ((p:form) <-> (p':form)) /\
      (|~ :form->bool) ((q:form) <-> (q':form))
      ==> (|~ :form->bool)
          ((p:form) || (q:form) --> (p':form) || (q':form)) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!p p' q q'. |~ (p <-> p') /\\ |~ (q <-> q')\n                 ==> |~ (p || q --> p' || q')")
  (fun th -> MESON_TAC [th; K4LR_iff_sym; K4LR_iff_def])),18;
|miz}));;

let K4LR_or_subst_right = Miz3_inline.prove
 (`!p q1 q2. |~ (q1 <-> q2) ==> |~ (p || q1 <-> p || q2)`,
  ("@binding:GL/k4lr.ml:610:4:K4LR_or_subst_right:0", {miz|!(p:form) (q1:form) (q2:form).
    (|~ :form->bool) ((q1:form) <-> (q2:form))
    ==> (|~ :form->bool)
        ((p:form) || (q1:form) <-> (p:form) || (q2:form)) [1]
proof
  !(q1:form) (p:form) (q2:form).
      (|~ :form->bool) ((q1:form) <-> (q2:form))
      ==> (|~ :form->bool)
          ((p:form) || (q1:form) <-> (p:form) || (q2:form)) [2]
  proof
    let q1 p q2 be form;
    assume (|~ :form->bool) ((q1:form) <-> (q2:form)) [3];
    (|~ :form->bool) ((p:form) <-> (p:form)) /\
    (|~ :form->bool) ((q1:form) <-> (q2:form)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [K4LR_iff_refl_th]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC K4LR_or_subst_th),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let K4LR_or_rid_th = Miz3_inline.prove
 (`!p. |~ (p || False <-> p)`,
  ("@binding:GL/k4lr.ml:615:4:K4LR_or_rid_th:0", {miz|!(p:form). (|~ :form->bool) ((p:form) || (False:form) <-> (p:form)) [1]
proof
  let p be form;
  (|~ :form->bool) ((p:form) || (False:form) --> (p:form)) [2]
    by REWRITE_TAC [K4LR_disj_imp; K4LR_imp_refl_th; K4LR_ex_falso_th];
  (|~ :form->bool) ((p:form) --> (p:form) || (False:form)) [3]
    from MATCH_ACCEPT_TAC K4LR_or_right_th;
  (|~ :form->bool) ((p:form) || (False:form) --> (p:form)) /\
  (|~ :form->bool) ((p:form) --> (p:form) || (False:form)) [4]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_iff_def]),4;
|miz}));;

let K4LR_or_lid_th = Miz3_inline.prove
 (`!p. |~ (False || p <-> p)`,
  ("@binding:GL/k4lr.ml:621:4:K4LR_or_lid_th:0", {miz|!(p:form). (|~ :form->bool) ((False:form) || (p:form) <-> (p:form)) [1]
proof
  let p be form;
  (|~ :form->bool) ((False:form) || (p:form) --> (p:form)) [2]
    by REWRITE_TAC [K4LR_disj_imp; K4LR_imp_refl_th; K4LR_ex_falso_th];
  (|~ :form->bool) ((p:form) --> (False:form) || (p:form)) [3]
    from MATCH_ACCEPT_TAC K4LR_or_left_th;
  (|~ :form->bool) ((False:form) || (p:form) --> (p:form)) /\
  (|~ :form->bool) ((p:form) --> (False:form) || (p:form)) [4]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_iff_def]),4;
|miz}));;

let K4LR_or_assoc_left_th = Miz3_inline.prove
 (`!p q r. |~ (p || (q || r) --> (p || q) || r)`,
  ("@binding:GL/k4lr.ml:627:4:K4LR_or_assoc_left_th:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool)
    ((p:form) || (q:form) || (r:form) -->
     ((p:form) || (q:form)) || (r:form)) [1]
proof
  let p q r be form;
  (|~ :form->bool) ((p:form) --> ((p:form) || (q:form)) || (r:form)) /\
  (|~ :form->bool) ((q:form) --> ((p:form) || (q:form)) || (r:form)) /\
  (|~ :form->bool) ((r:form) --> ((p:form) || (q:form)) || (r:form)) [2]
    by MESON_TAC [K4LR_or_left_th; K4LR_or_right_th; K4LR_imp_trans];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_disj_imp]),2;
|miz}));;

let K4LR_or_assoc_right_th = Miz3_inline.prove
 (`!p q r. |~ ((p || q) || r --> p || (q || r))`,
  ("@binding:GL/k4lr.ml:632:4:K4LR_or_assoc_right_th:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool)
    (((p:form) || (q:form)) || (r:form) -->
     (p:form) || (q:form) || (r:form)) [1]
proof
  let p q r be form;
  ((|~ :form->bool) ((p:form) --> (p:form) || (q:form) || (r:form)) /\
   (|~ :form->bool) ((q:form) --> (p:form) || (q:form) || (r:form))) /\
  (|~ :form->bool) ((r:form) --> (p:form) || (q:form) || (r:form)) [2]
    by MESON_TAC [K4LR_or_left_th; K4LR_or_right_th; K4LR_imp_trans];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_disj_imp]),2;
|miz}));;

let K4LR_or_assoc_th = Miz3_inline.prove
 (`!p q r. |~ (p || (q || r) <-> (p || q) || r)`,
  ("@binding:GL/k4lr.ml:637:4:K4LR_or_assoc_th:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool)
    ((p:form) || (q:form) || (r:form) <->
     ((p:form) || (q:form)) || (r:form)) [1] by REWRITE_TAC [K4LR_iff_def; K4LR_or_assoc_left_th; K4LR_or_assoc_right_th];
|miz}));;

let K4LR_and_or_ldistrib_th = Miz3_inline.prove
 (`!p q r. |~ (p && (q || r) <-> p && q || p && r)`,
  ("@binding:GL/k4lr.ml:641:4:K4LR_and_or_ldistrib_th:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool)
    ((p:form) && ((q:form) || (r:form)) <->
     (p:form) && (q:form) || (p:form) && (r:form)) [1]
proof
  !(q:form) (p:form) (r:form).
      (|~ :form->bool)
      ((p:form) && ((q:form) || (r:form)) <->
       (p:form) && (q:form) || (p:form) && (r:form)) [2]
  proof
    let q p r be form;
    (|~ :form->bool)
    ((p:form) && (q:form) --> (p:form) && (q:form) || (p:form) && (r:form)) [3]
      by MATCH_ACCEPT_TAC K4LR_or_right_th;
    (|~ :form->bool)
    ((p:form) -->
     (q:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_shunt),3;
    (|~ :form->bool)
    ((q:form) -->
     (p:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_swap),4;
    (|~ :form->bool)
    ((p:form) && (r:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [6]
      from MATCH_ACCEPT_TAC K4LR_or_left_th;
    (|~ :form->bool)
    ((p:form) -->
     (r:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_shunt),6;
    (|~ :form->bool)
    ((r:form) -->
     (p:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_swap),7;
    (|~ :form->bool)
    ((q:form) -->
     (p:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) /\
    (|~ :form->bool)
    ((r:form) -->
     (p:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [9]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,8;
    (|~ :form->bool)
    ((q:form) || (r:form) -->
     (p:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_disj_imp]),9;
    (|~ :form->bool)
    ((p:form) -->
     (q:form) || (r:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [11]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_swap),10;
    (|~ :form->bool)
    ((p:form) && ((q:form) || (r:form)) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [12]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_ante_conj),11;
    (|~ :form->bool) ((p:form) --> (q:form) --> (p:form)) [13]
      from MATCH_ACCEPT_TAC K4LR_axiom_addimp;
    (|~ :form->bool) ((p:form) && (q:form) --> (p:form)) [14]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_ante_conj),13;
    (|~ :form->bool) ((q:form) --> (q:form) || (r:form)) [15]
      from MATCH_ACCEPT_TAC K4LR_or_right_th;
    (|~ :form->bool) ((p:form) --> (q:form) --> (q:form) || (r:form)) [16]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_add_assum),15;
    (|~ :form->bool) ((p:form) && (q:form) --> (q:form) || (r:form)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_ante_conj),16;
    (|~ :form->bool) ((p:form) && (q:form) --> (p:form)) /\
    (|~ :form->bool) ((p:form) && (q:form) --> (q:form) || (r:form)) [18]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT CONJ_TAC),14,17;
    (|~ :form->bool)
    ((p:form) && (q:form) --> (p:form) && ((q:form) || (r:form))) [19]
      by MIZ3_HOL_BRANCHES [] 1 (TRY (MATCH_MP_TAC K4LR_and_intro)),18;
    (|~ :form->bool) ((p:form) --> (r:form) --> (p:form)) [20]
      from MATCH_ACCEPT_TAC K4LR_axiom_addimp;
    (|~ :form->bool) ((p:form) && (r:form) --> (p:form)) [21]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_ante_conj),20;
    (|~ :form->bool) ((r:form) --> (q:form) || (r:form)) [22]
      from MATCH_ACCEPT_TAC K4LR_or_left_th;
    (|~ :form->bool) ((p:form) --> (r:form) --> (q:form) || (r:form)) [23]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_add_assum),22;
    (|~ :form->bool) ((p:form) && (r:form) --> (q:form) || (r:form)) [24]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_ante_conj),23;
    (|~ :form->bool) ((p:form) && (r:form) --> (p:form)) /\
    (|~ :form->bool) ((p:form) && (r:form) --> (q:form) || (r:form)) [25]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT CONJ_TAC),21,24;
    (|~ :form->bool)
    ((p:form) && (r:form) --> (p:form) && ((q:form) || (r:form))) [26]
      by MIZ3_HOL_BRANCHES [] 1 (TRY (MATCH_MP_TAC K4LR_and_intro)),25;
    (|~ :form->bool)
    ((p:form) && ((q:form) || (r:form)) -->
     (p:form) && (q:form) || (p:form) && (r:form)) /\
    (|~ :form->bool)
    ((p:form) && (q:form) --> (p:form) && ((q:form) || (r:form))) /\
    (|~ :form->bool)
    ((p:form) && (r:form) --> (p:form) && ((q:form) || (r:form))) [27]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),12,19,26;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_iff_def; K4LR_disj_imp]),27;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let K4LR_not_true_th = Miz3_inline.prove
 (`|~ (Not True <-> False)`,
  ("@binding:GL/k4lr.ml:654:4:K4LR_not_true_th:0", {miz|(|~ :form->bool) (Not (True:form) <-> (False:form)) [1]
proof
  (|~ :form->bool) (Not Not (True:form) <-> (True:form)) [2]
    by MATCH_ACCEPT_TAC K4LR_not_not_th;
  (|~ :form->bool) ((True:form) <-> Not Not (True:form)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [K4LR_iff_sym]),2;
  (|~ :form->bool) ((True:form) <-> Not Not (True:form)) /\
  (|~ :form->bool) (True:form) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_truth_th]),3;
  ?(p:form).
      (|~ :form->bool) ((p:form) <-> Not Not (True:form)) /\
      (|~ :form->bool) (p:form) [5]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "True")),4;
  (|~ :form->bool) (Not Not (True:form)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_mp),5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_iff_def; K4LR_ex_falso_th; GSYM K4LR_not_def]),6;
|miz}));;

let K4LR_and_subst_right_th = Miz3_inline.prove
 (`!p q1 q2. |~ ((q1 <-> q2) --> (p && q1 <-> p && q2))`,
  ("@binding:GL/k4lr.ml:661:4:K4LR_and_subst_right_th:0", {miz|!(p:form) (q1:form) (q2:form).
    (|~ :form->bool)
    (((q1:form) <-> (q2:form)) -->
     ((p:form) && (q1:form) <-> (p:form) && (q2:form))) [1]
proof
  !(q1:form) (p:form) (q2:form).
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) -->
       ((p:form) && (q1:form) <-> (p:form) && (q2:form))) [2]
  proof
    let q1 p q2 be form;
    !(q1:form) (p:form) (q2:form).
        (|~ :form->bool)
        (((q1:form) <-> (q2:form)) -->
         (p:form) && (q1:form) -->
         (p:form) && (q2:form)) [3]
    proof
      let q1 p q2 be form;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) --> (p:form)) [4]
        by MESON_TAC [K4LR_and_left_th; K4LR_and_right_th; K4LR_imp_trans];
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       (q1:form)) [5] from MESON_TAC [K4LR_and_right_th; K4LR_imp_trans];
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       ((q1:form) <-> (q2:form))) /\
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       (q1:form)) [6]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_and_left_th]),5;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       ((q1:form) <-> (q2:form)) && (q1:form)) [7]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),6;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) <->
       ((q1:form) --> (q2:form)) && ((q2:form) --> (q1:form))) [8]
        from MATCH_ACCEPT_TAC K4LR_iff_def_th;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) -->
       ((q1:form) --> (q2:form)) && ((q2:form) --> (q1:form))) [9]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_imp1),8;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) -->
       ((q1:form) --> (q2:form)) && ((q2:form) --> (q1:form))) /\
      (|~ :form->bool)
      (((q1:form) --> (q2:form)) && ((q2:form) --> (q1:form)) -->
       (q1:form) -->
       (q2:form)) [10]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_and_left_th]),9;
      ?(q:form).
          (|~ :form->bool) (((q1:form) <-> (q2:form)) --> (q:form)) /\
          (|~ :form->bool) ((q:form) --> (q1:form) --> (q2:form)) [11]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q1 --> q2) && (q2 --> q1)")),10;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) --> (q1:form) --> (q2:form)) [12]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),11;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) -->
       ((q1:form) <-> (q2:form))) /\
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) --> (q1:form) --> (q2:form)) [13]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_and_left_th]),12;
      ?(q:form).
          (|~ :form->bool)
          (((q1:form) <-> (q2:form)) && (q1:form) --> (q:form)) /\
          (|~ :form->bool) ((q:form) --> (q1:form) --> (q2:form)) [14]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q1 <-> q2)")),13;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) -->
       (q1:form) -->
       (q2:form)) [15]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),14;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) -->
       (q1:form) -->
       (q2:form)) /\
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) --> (q1:form)) [16]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_and_right_th]),15;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) -->
       ((q1:form) --> (q2:form)) && (q1:form)) [17]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),16;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) -->
       ((q1:form) --> (q2:form)) && (q1:form)) /\
      (|~ :form->bool)
      (((q1:form) --> (q2:form)) && (q1:form) --> (q2:form)) [18]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_modusponens_th]),17;
      ?(q:form).
          (|~ :form->bool)
          (((q1:form) <-> (q2:form)) && (q1:form) --> (q:form)) /\
          (|~ :form->bool) ((q:form) --> (q2:form)) [19]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q1 --> q2) && q1")),18;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) --> (q2:form)) [20]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),19;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       ((q1:form) <-> (q2:form)) && (q1:form)) /\
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) --> (q2:form)) [21]
        by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),7,20;
      ?(q:form).
          (|~ :form->bool)
          (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
           (q:form)) /\
          (|~ :form->bool) ((q:form) --> (q2:form)) [22]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q1 <-> q2) && q1")),21;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       (q2:form)) [23]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),22;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) --> (p:form)) /\
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       (q2:form)) [24] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,23;
      (|~ :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       (p:form) && (q2:form)) [25]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),24;
    qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_shunt),25;
    !(p:form) (q1:form) (q2:form).
        (|~ :form->bool)
        (((q1:form) <-> (q2:form)) -->
         (p:form) && (q1:form) -->
         (p:form) && (q2:form)) [26]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),3;
    (|~ :form->bool)
    (((q1:form) <-> (q2:form)) -->
     ((p:form) && (q1:form) --> (p:form) && (q2:form)) &&
     ((p:form) && (q2:form) --> (p:form) && (q1:form))) [27] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term "!p q1 q2. |~ ((q1 <-> q2) --> (p && q1 --> p && q2))")
  (fun th ->
     then_ (MATCH_MP_TAC K4LR_and_intro)
       (MESON_TAC
          [th;
          K4LR_and_comm_th;
          K4LR_imp_trans;
          K4LR_iff_def_th;
          K4LR_iff_imp1;
          K4LR_iff_imp2]))),26;
    (|~ :form->bool)
    (((p:form) && (q1:form) <-> (p:form) && (q2:form)) <->
     ((p:form) && (q1:form) --> (p:form) && (q2:form)) &&
     ((p:form) && (q2:form) --> (p:form) && (q1:form))) [28]
      from MATCH_ACCEPT_TAC K4LR_iff_def_th;
    (|~ :form->bool)
    (((p:form) && (q1:form) --> (p:form) && (q2:form)) &&
     ((p:form) && (q2:form) --> (p:form) && (q1:form)) -->
     ((p:form) && (q1:form) <-> (p:form) && (q2:form))) [29]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_imp2),28;
    (|~ :form->bool)
    (((q1:form) <-> (q2:form)) -->
     ((p:form) && (q1:form) --> (p:form) && (q2:form)) &&
     ((p:form) && (q2:form) --> (p:form) && (q1:form))) /\
    (|~ :form->bool)
    (((p:form) && (q1:form) --> (p:form) && (q2:form)) &&
     ((p:form) && (q2:form) --> (p:form) && (q1:form)) -->
     ((p:form) && (q1:form) <-> (p:form) && (q2:form))) [30]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),27,29;
    ?(q:form).
        (|~ :form->bool) (((q1:form) <-> (q2:form)) --> (q:form)) /\
        (|~ :form->bool)
        ((q:form) -->
         ((p:form) && (q1:form) <-> (p:form) && (q2:form))) [31]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p && q1 --> p && q2) && (p && q2 --> p && q1)")),30;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),31;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let K4LR_and_subst_left_th = Miz3_inline.prove
 (`!p1 p2 q. |~ ((p1 <-> p2) --> (p1 && q <-> p2 && q))`,
  ("@binding:GL/k4lr.ml:689:4:K4LR_and_subst_left_th:0", {miz|!(p1:form) (p2:form) (q:form).
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) -->
     ((p1:form) && (q:form) <-> (p2:form) && (q:form))) [1]
proof
  let p1 p2 q be form;
  !(p1:form) (p2:form) (q:form).
      (|~ :form->bool)
      (((p1:form) <-> (p2:form)) -->
       (p1:form) && (q:form) -->
       (p2:form) && (q:form)) [2]
  proof
    let p1 p2 q be form;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) --> (p1:form)) [3]
      by MESON_TAC [K4LR_and_right_th; K4LR_and_left_th; K4LR_imp_trans];
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) -->
     ((p1:form) <-> (p2:form))) /\
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) --> (p1:form)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_and_left_th]),3;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) -->
     ((p1:form) <-> (p2:form)) && (p1:form)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),4;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) <->
     ((p1:form) --> (p2:form)) && ((p2:form) --> (p1:form))) [6]
      from MATCH_ACCEPT_TAC K4LR_iff_def_th;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) -->
     ((p1:form) --> (p2:form)) && ((p2:form) --> (p1:form))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_imp1),6;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) -->
     ((p1:form) --> (p2:form)) && ((p2:form) --> (p1:form))) /\
    (|~ :form->bool)
    (((p1:form) --> (p2:form)) && ((p2:form) --> (p1:form)) -->
     (p1:form) -->
     (p2:form)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_and_left_th]),7;
    ?(q:form).
        (|~ :form->bool) (((p1:form) <-> (p2:form)) --> (q:form)) /\
        (|~ :form->bool) ((q:form) --> (p1:form) --> (p2:form)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p1 --> p2) && (p2 --> p1)")),8;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) --> (p1:form) --> (p2:form)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),9;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) -->
     ((p1:form) <-> (p2:form))) /\
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) --> (p1:form) --> (p2:form)) [11]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_and_left_th]),10;
    ?(q:form).
        (|~ :form->bool)
        (((p1:form) <-> (p2:form)) && (p1:form) --> (q:form)) /\
        (|~ :form->bool) ((q:form) --> (p1:form) --> (p2:form)) [12]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p1 <-> p2)")),11;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) -->
     (p1:form) -->
     (p2:form)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),12;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) -->
     (p1:form) -->
     (p2:form)) /\
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) --> (p1:form)) [14]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_and_right_th]),13;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) -->
     ((p1:form) --> (p2:form)) && (p1:form)) [15]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),14;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) -->
     ((p1:form) --> (p2:form)) && (p1:form)) /\
    (|~ :form->bool)
    (((p1:form) --> (p2:form)) && (p1:form) --> (p2:form)) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [K4LR_modusponens_th]),15;
    ?(q:form).
        (|~ :form->bool)
        (((p1:form) <-> (p2:form)) && (p1:form) --> (q:form)) /\
        (|~ :form->bool) ((q:form) --> (p2:form)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p1 --> p2) && p1")),16;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) --> (p2:form)) [18]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),17;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) -->
     ((p1:form) <-> (p2:form)) && (p1:form)) /\
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) --> (p2:form)) [19]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,18;
    ?(q':form).
        (|~ :form->bool)
        (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) -->
         (q':form)) /\
        (|~ :form->bool) ((q':form) --> (p2:form)) [20]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p1 <-> p2) && p1")),19;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) --> (p2:form)) [21]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),20;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) --> (q:form)) [22]
      from MESON_TAC [K4LR_and_left_th; K4LR_and_right_th; K4LR_imp_trans];
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) --> (p2:form)) /\
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) --> (q:form)) [23]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),21,22;
    (|~ :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) -->
     (p2:form) && (q:form)) [24]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_and_intro),23;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_shunt),24;
  (|~ :form->bool)
  (((p1:form) <-> (p2:form)) -->
   ((p1:form) && (q:form) --> (p2:form) && (q:form)) &&
   ((p2:form) && (q:form) --> (p1:form) && (q:form))) [25] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term "!p1 p2 q. |~ ((p1 <-> p2) --> (p1 && q --> p2 && q))")
  (fun th ->
     then_ (MATCH_MP_TAC K4LR_and_intro)
       (MESON_TAC
          [th;
          K4LR_and_comm_th;
          K4LR_imp_trans;
          K4LR_iff_def_th;
          K4LR_iff_imp1;
          K4LR_iff_imp2]))),2;
  (|~ :form->bool)
  (((p1:form) && (q:form) <-> (p2:form) && (q:form)) <->
   ((p1:form) && (q:form) --> (p2:form) && (q:form)) &&
   ((p2:form) && (q:form) --> (p1:form) && (q:form))) [26]
    from MATCH_ACCEPT_TAC K4LR_iff_def_th;
  (|~ :form->bool)
  (((p1:form) && (q:form) --> (p2:form) && (q:form)) &&
   ((p2:form) && (q:form) --> (p1:form) && (q:form)) -->
   ((p1:form) && (q:form) <-> (p2:form) && (q:form))) [27]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_imp2),26;
  (|~ :form->bool)
  (((p1:form) <-> (p2:form)) -->
   ((p1:form) && (q:form) --> (p2:form) && (q:form)) &&
   ((p2:form) && (q:form) --> (p1:form) && (q:form))) /\
  (|~ :form->bool)
  (((p1:form) && (q:form) --> (p2:form) && (q:form)) &&
   ((p2:form) && (q:form) --> (p1:form) && (q:form)) -->
   ((p1:form) && (q:form) <-> (p2:form) && (q:form))) [28]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),25,27;
  ?(q':form).
      (|~ :form->bool) (((p1:form) <-> (p2:form)) --> (q':form)) /\
      (|~ :form->bool)
      ((q':form) --> ((p1:form) && (q:form) <-> (p2:form) && (q:form))) [29]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p1 && q --> p2 && q) && (p2 && q --> p1 && q)")),28;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),29;
|miz}));;

let K4LR_contrapos_th = Miz3_inline.prove
 (`!p q. |~ ((p --> q) --> (Not q --> Not p))`,
  ("@binding:GL/k4lr.ml:717:4:K4LR_contrapos_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    (((p:form) --> (q:form)) --> Not (q:form) --> Not (p:form)) [1]
proof
  !(q:form) (p:form).
      (|~ :form->bool)
      (((p:form) --> (q:form)) --> Not (q:form) --> Not (p:form)) [2]
  proof
    let q p be form;
    (|~ :form->bool) (Not (q:form) <-> (q:form) --> (False:form)) [3]
      by MATCH_ACCEPT_TAC K4LR_axiom_not;
    (|~ :form->bool) (Not (q:form) --> (q:form) --> (False:form)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_imp1),3;
    (|~ :form->bool)
    (((q:form) --> (False:form)) && ((p:form) --> (q:form)) -->
     (p:form) -->
     (False:form)) [5]
      from MESON_TAC [K4LR_ante_conj; K4LR_imp_trans_th];
    (|~ :form->bool) (((p:form) --> (False:form)) --> Not (p:form)) [6]
      from MESON_TAC [K4LR_axiom_not; K4LR_iff_imp2];
    (|~ :form->bool)
    (((q:form) --> (False:form)) && ((p:form) --> (q:form)) -->
     (p:form) -->
     (False:form)) /\
    (|~ :form->bool) (((p:form) --> (False:form)) --> Not (p:form)) [7]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,6;
    ?(q':form).
        (|~ :form->bool)
        (((q:form) --> (False:form)) && ((p:form) --> (q:form)) -->
         (q':form)) /\
        (|~ :form->bool) ((q':form) --> Not (p:form)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "p --> False")),7;
    (|~ :form->bool)
    (((q:form) --> (False:form)) && ((p:form) --> (q:form)) -->
     Not (p:form)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),8;
    (|~ :form->bool)
    (((q:form) --> (False:form)) -->
     ((p:form) --> (q:form)) -->
     Not (p:form)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_shunt),9;
    (|~ :form->bool) (Not (q:form) --> (q:form) --> (False:form)) /\
    (|~ :form->bool)
    (((q:form) --> (False:form)) -->
     ((p:form) --> (q:form)) -->
     Not (p:form)) [11] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,10;
    ?(q':form).
        (|~ :form->bool) (Not (q:form) --> (q':form)) /\
        (|~ :form->bool)
        ((q':form) --> ((p:form) --> (q:form)) --> Not (p:form)) [12]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q --> False)")),11;
    (|~ :form->bool)
    (Not (q:form) --> ((p:form) --> (q:form)) --> Not (p:form)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),12;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_swap),13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let K4LR_contrapos_eq_th = Miz3_inline.prove
 (`!p q. |~ ((p --> q) <-> (Not q --> Not p))`,
  ("@binding:GL/k4lr.ml:728:4:K4LR_contrapos_eq_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    ((p:form) --> (q:form) <-> Not (q:form) --> Not (p:form)) [1]
proof
  !(p:form) (q:form).
      (|~ :form->bool)
      ((Not (q:form) --> Not (p:form)) --> (p:form) --> (q:form)) [2]
  proof
    let p be form;
    !(q:form).
        (|~ :form->bool)
        ((Not (q:form) --> Not (p:form)) --> (p:form) --> (q:form)) [3]
    proof
      let q be form;
      (|~ :form->bool)
      ((Not (q:form) --> Not (p:form)) -->
       Not Not (p:form) -->
       Not Not (q:form)) [4] by MATCH_ACCEPT_TAC K4LR_contrapos_th;
      (|~ :form->bool) (Not Not (p:form) <-> (p:form)) /\
      (|~ :form->bool) (Not Not (q:form) <-> (q:form)) [5]
        from MESON_TAC [K4LR_not_not_th];
      (|~ :form->bool)
      (Not Not (p:form) --> Not Not (q:form) <-> (p:form) --> (q:form)) [6]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_subst),5;
      (|~ :form->bool)
      ((Not Not (p:form) --> Not Not (q:form)) -->
       (p:form) -->
       (q:form)) [7]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_imp1),6;
      (|~ :form->bool)
      ((Not (q:form) --> Not (p:form)) -->
       Not Not (p:form) -->
       Not Not (q:form)) /\
      (|~ :form->bool)
      ((Not Not (p:form) --> Not Not (q:form)) -->
       (p:form) -->
       (q:form)) [8] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,7;
      ?(q':form).
          (|~ :form->bool)
          ((Not (q:form) --> Not (p:form)) --> (q':form)) /\
          (|~ :form->bool) ((q':form) --> (p:form) --> (q:form)) [9]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Not (Not p) --> Not (Not q)")),8;
    qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),9;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "!p q. |~ ((Not q --> Not p) --> (p --> q))")
  (fun th -> MESON_TAC [th; K4LR_iff_def; K4LR_contrapos_th])),2;
|miz}));;

let K4LR_iff_sym_th = Miz3_inline.prove
 (`!p q. |~ ((p <-> q) --> (q <-> p))`,
  ("@binding:GL/k4lr.ml:738:4:K4LR_iff_sym_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    (((p:form) <-> (q:form)) --> ((q:form) <-> (p:form))) [1]
proof
  !(q:form) (p:form).
      (|~ :form->bool)
      (((p:form) <-> (q:form)) --> ((q:form) <-> (p:form))) [2]
  proof
    let q p be form;
    (|~ :form->bool)
    (((p:form) <-> (q:form)) -->
     ((p:form) --> (q:form)) && ((q:form) --> (p:form))) [3]
      by MESON_TAC [K4LR_iff_def_th; K4LR_iff_imp1];
    (|~ :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     ((q:form) --> (p:form)) && ((p:form) --> (q:form))) [4]
      from MESON_TAC [K4LR_and_comm_th; K4LR_iff_imp1];
    (|~ :form->bool)
    (((q:form) --> (p:form)) && ((p:form) --> (q:form)) -->
    ((q:form) <-> (p:form))) [5]
      from MESON_TAC [K4LR_iff_def_th; K4LR_iff_imp2];
    (|~ :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     ((q:form) --> (p:form)) && ((p:form) --> (q:form))) /\
    (|~ :form->bool)
    (((q:form) --> (p:form)) && ((p:form) --> (q:form)) -->
     ((q:form) <-> (p:form))) [6]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,5;
    ?(q':form).
        (|~ :form->bool)
        (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
         (q':form)) /\
        (|~ :form->bool) ((q':form) --> ((q:form) <-> (p:form))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q --> p) && (p --> q)")),6;
    (|~ :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     ((q:form) <-> (p:form))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),7;
    (|~ :form->bool)
    (((p:form) <-> (q:form)) -->
     ((p:form) --> (q:form)) && ((q:form) --> (p:form))) /\
    (|~ :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     ((q:form) <-> (p:form))) [9]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,8;
    ?(q':form).
        (|~ :form->bool) (((p:form) <-> (q:form)) --> (q':form)) /\
        (|~ :form->bool) ((q':form) --> ((q:form) <-> (p:form))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p --> q) && (q --> p)")),9;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let K4LR_de_morgan_or_th = Miz3_inline.prove
 (`!p q. |~ (Not (p || q) <-> Not p && Not q)`,
  ("@binding:GL/k4lr.ml:748:4:K4LR_de_morgan_or_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    (Not ((p:form) || (q:form)) <-> Not (p:form) && Not (q:form)) [1]
proof
  let p q be form;
  (|~ :form->bool)
  ((p:form) || (q:form) <-> Not (Not (p:form) && Not (q:form))) [2]
    by MATCH_ACCEPT_TAC K4LR_axiom_or;
  (|~ :form->bool)
  (Not ((p:form) || (q:form)) <->
   Not Not (Not (p:form) && Not (q:form))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_not_subst),2;
  (|~ :form->bool)
  (Not Not (Not (p:form) && Not (q:form)) <->
   Not (p:form) && Not (q:form)) [4]
    from MATCH_ACCEPT_TAC K4LR_not_not_th;
  (|~ :form->bool)
  (Not ((p:form) || (q:form)) <->
   Not Not (Not (p:form) && Not (q:form))) /\
  (|~ :form->bool)
  (Not Not (Not (p:form) && Not (q:form)) <->
   Not (p:form) && Not (q:form)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,4;
  ?(q':form).
      (|~ :form->bool) (Not ((p:form) || (q:form)) <-> (q':form)) /\
      (|~ :form->bool) ((q':form) <-> Not (p:form) && Not (q:form)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Not (Not (Not p && Not q))")),5;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_trans),6;
|miz}));;

let K4LR_crysippus_th = Miz3_inline.prove
 (`!p q. |~ (Not (p --> q) <-> p && Not q)`,
  ("@binding:GL/k4lr.ml:755:4:K4LR_crysippus_th:0", {miz|!(p:form) (q:form).
    (|~ :form->bool)
    (Not ((p:form) --> (q:form)) <-> (p:form) && Not (q:form)) [1]
proof
  let p q be form;
  (|~ :form->bool) ((p:form) <-> (p:form)) [2]
    by MATCH_ACCEPT_TAC K4LR_iff_refl_th;
  (|~ :form->bool) ((q:form) <-> Not Not (q:form)) [3]
    from MESON_TAC [K4LR_not_not_th; K4LR_iff_sym];
  (|~ :form->bool) (Not Not (q:form) <-> Not (q:form) --> (False:form)) [4]
    from MATCH_ACCEPT_TAC K4LR_axiom_not;
  (|~ :form->bool) ((q:form) <-> Not Not (q:form)) /\
  (|~ :form->bool) (Not Not (q:form) <-> Not (q:form) --> (False:form)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,4;
  ?(q':form).
      (|~ :form->bool) ((q:form) <-> (q':form)) /\
      (|~ :form->bool) ((q':form) <-> Not (q:form) --> (False:form)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Not (Not q)")),5;
  (|~ :form->bool) ((q:form) <-> Not (q:form) --> (False:form)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_trans),6;
  (|~ :form->bool) ((p:form) <-> (p:form)) /\
  (|~ :form->bool) ((q:form) <-> Not (q:form) --> (False:form)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,7;
  (|~ :form->bool)
  ((p:form) --> (q:form) <->
   (p:form) --> Not (q:form) --> (False:form)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_subst),8;
  (|~ :form->bool)
  (Not ((p:form) --> (q:form)) <->
   Not ((p:form) --> Not (q:form) --> (False:form))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_not_subst),9;
  (|~ :form->bool)
  (Not ((p:form) --> Not (q:form) --> (False:form)) <->
   ((p:form) --> Not (q:form) --> (False:form)) --> (False:form)) [11]
    from MATCH_ACCEPT_TAC K4LR_axiom_not;
  (|~ :form->bool)
  (Not ((p:form) --> (q:form)) <->
   Not ((p:form) --> Not (q:form) --> (False:form))) /\
  (|~ :form->bool)
  (Not ((p:form) --> Not (q:form) --> (False:form)) <->
   ((p:form) --> Not (q:form) --> (False:form)) --> (False:form)) [12]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),10,11;
  ?(q':form).
      (|~ :form->bool) (Not ((p:form) --> (q:form)) <-> (q':form)) /\
      (|~ :form->bool)
      ((q':form) <->
       ((p:form) --> Not (q:form) --> (False:form)) --> (False:form)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Not (p --> Not q --> False)")),12;
  (|~ :form->bool)
  (Not ((p:form) --> (q:form)) <->
   ((p:form) --> Not (q:form) --> (False:form)) --> (False:form)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_trans),13;
  (|~ :form->bool)
  (((p:form) --> Not (q:form) --> (False:form)) --> (False:form) <->
   (p:form) && Not (q:form)) [15]
    from MESON_TAC [K4LR_axiom_and; K4LR_iff_sym];
  (|~ :form->bool)
  (Not ((p:form) --> (q:form)) <->
   ((p:form) --> Not (q:form) --> (False:form)) --> (False:form)) /\
  (|~ :form->bool)
  (((p:form) --> Not (q:form) --> (False:form)) --> (False:form) <->
   (p:form) && Not (q:form)) [16]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),14,15;
  ?(q':form).
      (|~ :form->bool) (Not ((p:form) --> (q:form)) <-> (q':form)) /\
      (|~ :form->bool) ((q':form) <-> (p:form) && Not (q:form)) [17]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p --> Not q --> False) --> False")),16;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_iff_trans),17;
|miz}));;

let K4LR_frege_th = Miz3_inline.prove
 (`!p q r. |~ (p --> q --> r) ==> |~((p --> q) --> (p --> r))`,
  ("@binding:GL/k4lr.ml:770:4:K4LR_frege_th:0", {miz|!(p:form) (q:form) (r:form).
    (|~ :form->bool) ((p:form) --> (q:form) --> (r:form))
    ==> (|~ :form->bool)
        (((p:form) --> (q:form)) --> (p:form) --> (r:form)) [1] by MESON_TAC [K4LR_axiom_distribimp; K4LR_modusponens];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* K4LR C= GL                                                                *)
(* ------------------------------------------------------------------------- *)

let GL_proves_K4LRaxioms = Miz3_inline.prove
 (`!p. K4LRaxiom p ==> |-- p`,
  ("@binding:GL/k4lr.ml:778:4:GL_proves_K4LRaxioms:0", {miz|!(p:form).
    (K4LRaxiom:form->bool) (p:form) ==> (|-- :form->bool) (p:form) [1]
proof
  (!(p:form) (q:form).
       (|-- :form->bool) ((p:form) --> (q:form) --> (p:form))) /\
  (!(p:form) (q:form) (r:form).
       (|-- :form->bool)
       (((p:form) --> (q:form) --> (r:form)) -->
        ((p:form) --> (q:form)) -->
        (p:form) -->
        (r:form))) /\
  (!(p:form).
       (|-- :form->bool)
       ((((p:form) --> (False:form)) --> (False:form)) --> (p:form))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       (((p:form) <-> (q:form)) --> (p:form) --> (q:form))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       (((p:form) <-> (q:form)) --> (q:form) --> (p:form))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       (((p:form) --> (q:form)) -->
        ((q:form) --> (p:form)) -->
        ((p:form) <-> (q:form)))) /\
  (|-- :form->bool) ((True:form) <-> (False:form) --> (False:form)) /\
  (!(p:form).
       (|-- :form->bool) (Not (p:form) <-> (p:form) --> (False:form))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       ((p:form) && (q:form) <->
        ((p:form) --> (q:form) --> (False:form)) --> (False:form))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       ((p:form) || (q:form) <-> Not (Not (p:form) && Not (q:form)))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       (Box ((p:form) --> (q:form)) --> Box (p:form) --> Box (q:form))) /\
  (!(p:form). (|-- :form->bool) (Box (p:form) --> Box Box (p:form))) [2]
    by MESON_TAC [GLproves_RULES; GLaxiom_RULES; GL_schema_4];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LRaxiom_INDUCT),2;
|miz}));;

let GL_proves_Lob_rule = Miz3_inline.prove
 (`!p. |-- (Box p --> p) ==> |-- p`,
  ("@binding:GL/k4lr.ml:783:4:GL_proves_Lob_rule:0", {miz|!(p:form).
    (|-- :form->bool) (Box (p:form) --> (p:form))
    ==> (|-- :form->bool) (p:form) [1] by MESON_TAC [GL_necessitation; GL_modusponens; GL_axiom_lob];
|miz}));;

let K4LRproves_subset_GLproves = Miz3_inline.prove
 (`!p. |~ p ==> |-- p`,
  ("@binding:GL/k4lr.ml:787:4:K4LRproves_subset_GLproves:0", {miz|!(p:form). (|~ :form->bool) (p:form) ==> (|-- :form->bool) (p:form) [1]
proof
  (!(p:form).
       (K4LRaxiom:form->bool) (p:form) ==> (|-- :form->bool) (p:form)) /\
  (!(p:form) (q:form).
       (|-- :form->bool) ((p:form) --> (q:form)) /\
       (|-- :form->bool) (p:form)
       ==> (|-- :form->bool) (q:form)) /\
  (!(p:form).
       (|-- :form->bool) (p:form) ==> (|-- :form->bool) (Box (p:form))) /\
  (!(p:form).
       (|-- :form->bool) (Box (p:form) --> (p:form))
       ==> (|-- :form->bool) (p:form)) [2] by MESON_TAC
  [GL_proves_K4LRaxioms;
  GL_modusponens;
  GL_necessitation;
  GL_proves_Lob_rule];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LRproves_INDUCT),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* GL C= K4LR                                                                *)
(* ------------------------------------------------------------------------- *)

let K4LR_proves_Lob_axiom = Miz3_inline.prove
 (`!p. |~ (Box (Box p --> p) --> Box p)`,
  ("@binding:GL/k4lr.ml:797:4:K4LR_proves_Lob_axiom:0", {miz|!(p:form).
    (|~ :form->bool) (Box (Box (p:form) --> (p:form)) --> Box (p:form)) [1]
proof
  let p be form;
  (|~ :form->bool)
  (Box (Box (p:form) --> (p:form)) -->
   Box Box (Box (p:form) --> (p:form))) [2] by MESON_TAC [K4LR_axiom_4];
  (|~ :form->bool)
  (Box (Box (Box (p:form) --> (p:form)) --> Box (p:form)) -->
   Box Box (Box (p:form) --> (p:form)) -->
   Box Box (p:form)) [3] from MESON_TAC [K4LR_axiom_boximp];
  (|~ :form->bool)
  (Box Box (Box (p:form) --> (p:form)) -->
   Box (Box (Box (p:form) --> (p:form)) --> Box (p:form)) -->
   Box Box (p:form)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_swap),3;
  (|~ :form->bool)
  (Box (Box (p:form) --> (p:form)) -->
   Box Box (Box (p:form) --> (p:form))) /\
  (|~ :form->bool)
  (Box Box (Box (p:form) --> (p:form)) -->
   Box (Box (Box (p:form) --> (p:form)) --> Box (p:form)) -->
   Box Box (p:form)) [5] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,4;
  ?(q:form).
      (|~ :form->bool) (Box (Box (p:form) --> (p:form)) --> (q:form)) /\
      (|~ :form->bool)
      ((q:form) -->
       Box (Box (Box (p:form) --> (p:form)) --> Box (p:form)) -->
       Box Box (p:form)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Box(Box(Box p --> p))")),5;
  (|~ :form->bool)
  (Box (Box (p:form) --> (p:form)) -->
   Box (Box (Box (p:form) --> (p:form)) --> Box (p:form)) -->
   Box Box (p:form)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),6;
  (|~ :form->bool)
  (Box (Box (Box (p:form) --> (p:form)) --> Box (p:form)) -->
   Box (Box (p:form) --> (p:form)) -->
   Box Box (p:form)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_swap),7;
  (|~ :form->bool)
  (Box (Box (p:form) --> (p:form)) -->
   Box Box (p:form) -->
   Box (p:form)) [9] from MESON_TAC [K4LR_axiom_boximp];
  (|~ :form->bool)
  ((Box (Box (p:form) --> (p:form)) --> Box Box (p:form)) -->
   Box (Box (p:form) --> (p:form)) -->
   Box (p:form)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_frege_th),9;
  (|~ :form->bool)
  (Box (Box (Box (p:form) --> (p:form)) --> Box (p:form)) -->
   Box (Box (p:form) --> (p:form)) -->
   Box Box (p:form)) /\
  (|~ :form->bool)
  ((Box (Box (p:form) --> (p:form)) --> Box Box (p:form)) -->
   Box (Box (p:form) --> (p:form)) -->
   Box (p:form)) [11] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),8,10;
  ?(q:form).
      (|~ :form->bool)
      (Box (Box (Box (p:form) --> (p:form)) --> Box (p:form)) -->
       (q:form)) /\
      (|~ :form->bool)
      ((q:form) --> Box (Box (p:form) --> (p:form)) --> Box (p:form)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Box (Box p --> p) --> Box (Box p)")),11;
  (|~ :form->bool)
  (Box (Box (Box (p:form) --> (p:form)) --> Box (p:form)) -->
   Box (Box (p:form) --> (p:form)) -->
   Box (p:form)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_imp_trans),12;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC K4LR_lobrule),13;
|miz}));;

let K4LR_proves_GLaxioms = Miz3_inline.prove
 (`!p. GLaxiom p ==> |~ p`,
  ("@binding:GL/k4lr.ml:807:4:K4LR_proves_GLaxioms:0", {miz|!(p:form). (GLaxiom:form->bool) (p:form) ==> (|~ :form->bool) (p:form) [1]
proof
  (!(p:form) (q:form).
       (|~ :form->bool) ((p:form) --> (q:form) --> (p:form))) /\
  (!(p:form) (q:form) (r:form).
       (|~ :form->bool)
       (((p:form) --> (q:form) --> (r:form)) -->
        ((p:form) --> (q:form)) -->
        (p:form) -->
        (r:form))) /\
  (!(p:form).
       (|~ :form->bool)
       ((((p:form) --> (False:form)) --> (False:form)) --> (p:form))) /\
  (!(p:form) (q:form).
       (|~ :form->bool)
       (((p:form) <-> (q:form)) --> (p:form) --> (q:form))) /\
  (!(p:form) (q:form).
       (|~ :form->bool)
       (((p:form) <-> (q:form)) --> (q:form) --> (p:form))) /\
  (!(p:form) (q:form).
       (|~ :form->bool)
       (((p:form) --> (q:form)) -->
        ((q:form) --> (p:form)) -->
        ((p:form) <-> (q:form)))) /\
  (|~ :form->bool) ((True:form) <-> (False:form) --> (False:form)) /\
  (!(p:form).
       (|~ :form->bool) (Not (p:form) <-> (p:form) --> (False:form))) /\
  (!(p:form) (q:form).
       (|~ :form->bool)
       ((p:form) && (q:form) <->
        ((p:form) --> (q:form) --> (False:form)) --> (False:form))) /\
  (!(p:form) (q:form).
       (|~ :form->bool)
       ((p:form) || (q:form) <-> Not (Not (p:form) && Not (q:form)))) /\
  (!(p:form) (q:form).
       (|~ :form->bool)
       (Box ((p:form) --> (q:form)) --> Box (p:form) --> Box (q:form))) /\
  (!(p:form).
       (|~ :form->bool)
       (Box (Box (p:form) --> (p:form)) --> Box (p:form))) [2]
    by MESON_TAC [K4LRproves_RULES; K4LRaxiom_RULES; K4LR_proves_Lob_axiom];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GLaxiom_INDUCT),2;
|miz}));;

let GLproves_subset_K4LRproves = Miz3_inline.prove
 (`!p. |-- p ==> |~ p`,
  ("@binding:GL/k4lr.ml:812:4:GLproves_subset_K4LRproves:0", {miz|!(p:form). (|-- :form->bool) (p:form) ==> (|~ :form->bool) (p:form) [1]
proof
  (!(p:form).
       (GLaxiom:form->bool) (p:form) ==> (|~ :form->bool) (p:form)) /\
  (!(p:form) (q:form).
       (|~ :form->bool) ((p:form) --> (q:form)) /\
       (|~ :form->bool) (p:form)
       ==> (|~ :form->bool) (q:form)) /\
  (!(p:form).
       (|~ :form->bool) (p:form) ==> (|~ :form->bool) (Box (p:form))) [2] by MESON_TAC
  [K4LR_proves_GLaxioms;
  K4LR_modusponens;
  K4LR_necessitation;
  K4LR_proves_Lob_axiom];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GLproves_INDUCT),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* GL = K4LR                                                                 *)
(* ------------------------------------------------------------------------- *)

let GL_equiv_K4LR = Miz3_inline.prove
 (`!p. |-- p <=> |~ p`,
  ("@binding:GL/k4lr.ml:822:4:GL_equiv_K4LR:0", {miz|!(p:form). (|-- :form->bool) (p:form) = (|~ :form->bool) (p:form) [1] by MESON_TAC [GLproves_subset_K4LRproves; K4LRproves_subset_GLproves];
|miz}));;

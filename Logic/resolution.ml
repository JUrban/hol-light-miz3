(* ========================================================================= *)
(* Completeness of first order resolution.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* We want to restrict ourselves to finite lists of literals.                *)
(* ------------------------------------------------------------------------- *)

let atom = new_recursive_definition form_RECURSION
  `(atom False <=> F) /\
   (atom (Atom p l) <=> T) /\
   (atom (q --> r) <=> F) /\
   (atom (!!x q) <=> F)`;;

let literal = new_definition
  `literal p <=> atom(p) \/ ?q. atom(q) /\ (p = Not q)`;;

let clause = new_definition
  `clause cl <=> FINITE cl /\ !p. p IN cl ==> literal p`;;

let LITERAL = Miz3_inline.prove
 (`literal(Atom r args) /\
   literal(Not(Atom r args))`,
  ("@binding:Logic/resolution.ml:21:4:LITERAL:0", {miz|parameter r be num;
parameter args be (term)list;
literal (Atom r args) /\ literal (Not (Atom r args)) by MESON_TAC [literal; atom];
|miz}));;

let ATOM = Miz3_inline.prove
 (`atom p <=> ?q l. p = Atom q l`,
  ("@binding:Logic/resolution.ml:26:4:ATOM:0", {miz|parameter p be form;
atom p <=> (exists q l. p = Atom q l) by MESON_TAC [atom; form_CASES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Negation on literals.                                                     *)
(* ------------------------------------------------------------------------- *)

let negative = new_definition
  `negative p <=> ?q. p = Not q`;;

let positive = new_definition
  `positive p <=> ~(negative p)`;;

let negate = new_definition
  `~~p = if negative p then @q. (Not q = p) else Not p`;;

let PHOLDS_NEGATE = Miz3_inline.prove
 (`pholds d (~~p) <=> ~(pholds d p)`,
  ("@binding:Logic/resolution.ml:43:4:PHOLDS_NEGATE:0", {miz|parameter d be form->bool;
parameter p be form;
(pholds:(form->bool)->form->bool) (d:form->bool)
((~~ :form->form) (p:form)) =
~(pholds:(form->bool)->form->bool) (d:form->bool) (p:form) [1]
proof
  (negative:form->bool) (p:form)
  ==> (pholds:(form->bool)->form->bool) (d:form->bool)
      (@(q:form). (Not:form->form) (q:form) = (p:form)) =
      ~(pholds:(form->bool)->form->bool) (d:form->bool) (p:form) [2]
  proof
    assume (negative:form->bool) (p:form) [3];
    !(q:form).
        (pholds:(form->bool)->form->bool) (d:form->bool)
        (@(q':form).
             (Not:form->form) (q':form) = (Not:form->form) (q:form)) =
        ~(pholds:(form->bool)->form->bool) (d:form->bool)
         ((Not:form->form) (q:form)) [4]
    proof
      let q be form;
    qed from REWRITE_TAC [Not_DEF; form_INJ; SELECT_REFL; PHOLDS];
    (pholds:(form->bool)->form->bool) (d:form->bool)
    (@(q:form). (Not:form->form) (q:form) = (p:form)) =
    ~(pholds:(form->bool)->form->bool) (d:form->bool) (p:form) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [negative]))),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PHOLDS]),3,5;
  ~(negative:form->bool) (p:form)
  ==> (pholds:(form->bool)->form->bool) (d:form->bool)
      ((Not:form->form) (p:form)) =
      ~(pholds:(form->bool)->form->bool) (d:form->bool) (p:form) [6]
  proof
    assume ~(negative:form->bool) (p:form) [7];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [PHOLDS]),7;
  (pholds:(form->bool)->form->bool) (d:form->bool)
  (if (negative:form->bool) (p:form)
   then @(q:form). (Not:form->form) (q:form) = (p:form)
   else (Not:form->form) (p:form)) =
  ~(pholds:(form->bool)->form->bool) (d:form->bool) (p:form) [8]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [negate]),8;
|miz}));;

let HOLDS_NEGATE = Miz3_inline.prove
 (`holds M v (~~p) <=> ~(holds M v p)`,
  ("@binding:Logic/resolution.ml:50:4:HOLDS_NEGATE:0", {miz|parameter M be (?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool);
parameter v be num->?215461;
parameter p be form;
(holds:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool)->(num->?215461)->form->bool)
(M:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool))
(v:num->?215461)
((~~ :form->form) (p:form)) =
~(holds:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool)->(num->?215461)->form->bool)
 (M:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool))
 (v:num->?215461)
 (p:form) [1]
proof
  (negative:form->bool) (p:form)
  ==> (holds:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool)->(num->?215461)->form->bool)
      (M:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool))
      (v:num->?215461)
      (@(q:form). (Not:form->form) (q:form) = (p:form)) =
      ~(holds:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool)->(num->?215461)->form->bool)
       (M:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool))
       (v:num->?215461)
       (p:form) [2]
  proof
    assume (negative:form->bool) (p:form) [3];
    !(q:form).
        (holds:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool)->(num->?215461)->form->bool)
        (M:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool))
        (v:num->?215461)
        (@(q':form).
             (Not:form->form) (q':form) = (Not:form->form) (q:form)) =
        ~(holds:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool)->(num->?215461)->form->bool)
         (M:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool))
         (v:num->?215461)
         ((Not:form->form) (q:form)) [4]
    proof
      let q be form;
    qed from REWRITE_TAC [Not_DEF; form_INJ; SELECT_REFL; HOLDS];
    (holds:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool)->(num->?215461)->form->bool)
    (M:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool))
    (v:num->?215461)
    (@(q:form). (Not:form->form) (q:form) = (p:form)) =
    ~(holds:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool)->(num->?215461)->form->bool)
     (M:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool))
     (v:num->?215461)
     (p:form) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [negative]))),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [HOLDS]),3,5;
  ~(negative:form->bool) (p:form)
  ==> (holds:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool)->(num->?215461)->form->bool)
      (M:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool))
      (v:num->?215461)
      ((Not:form->form) (p:form)) =
      ~(holds:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool)->(num->?215461)->form->bool)
       (M:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool))
       (v:num->?215461)
       (p:form) [6]
  proof
    assume ~(negative:form->bool) (p:form) [7];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [HOLDS]),7;
  (holds:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool)->(num->?215461)->form->bool)
  (M:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool))
  (v:num->?215461)
  (if (negative:form->bool) (p:form)
   then @(q:form). (Not:form->form) (q:form) = (p:form)
   else (Not:form->form) (p:form)) =
  ~(holds:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool)->(num->?215461)->form->bool)
   (M:(?215461->bool)#(num->(?215461)list->?215461)#(num->(?215461)list->bool))
   (v:num->?215461)
   (p:form) [8] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [negate]),8;
|miz}));;

let NEGATE_NEG = Miz3_inline.prove
 (`~~(Not p) = p`,
  ("@binding:Logic/resolution.ml:57:4:NEGATE_NEG:0", {miz|parameter p be form;
~~ (Not p) = p by REWRITE_TAC [negate; negative; Not_DEF; form_INJ; GSYM EXISTS_REFL];
|miz}));;

let NEGATE_ATOM = Miz3_inline.prove
 (`!p. atom p ==> (~~p = Not p)`,
  ("@binding:Logic/resolution.ml:61:4:NEGATE_ATOM:0", {miz|forall p. atom p ==> ~~ p = Not p
proof
  (atom False ==> ~~ False = Not False) /\
  (forall a0 a1.
       atom (Atom a0 a1) ==> ~~ (Atom a0 a1) = Not (Atom a0 a1)) /\
  (forall a0 a1.
       (atom a0 ==> ~~ a0 = Not a0) /\ (atom a1 ==> ~~ a1 = Not a1)
       ==> atom (a0 --> a1)
       ==> ~~ (a0 --> a1) = Not (a0 --> a1)) /\
  (forall a0 a1.
       (atom a1 ==> ~~ a1 = Not a1)
       ==> atom (!! a0 a1)
       ==> ~~ (!! a0 a1) = Not (!! a0 a1)) [sufficient] by REWRITE_TAC [atom; negate; negative; Not_DEF; form_DISTINCT];
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let NEGATE_REFL = Miz3_inline.prove
 (`!p. ~(~~p = p)`,
  ("@binding:Logic/resolution.ml:66:4:NEGATE_REFL:0", {miz|forall p. ~(~~ p = p) by MESON_TAC [PHOLDS_NEGATE];
|miz}));;

let PHOLDS_ATOM = Miz3_inline.prove
 (`!p d. atom(p) ==> (pholds d p = d(p))`,
  ("@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0", {miz|forall p d. atom p ==> (pholds d p <=> d p)
proof
  (forall d. atom False ==> (pholds d False <=> d False)) /\
  (forall a0 a1 d.
       atom (Atom a0 a1) ==> (pholds d (Atom a0 a1) <=> d (Atom a0 a1))) /\
  (forall a0 a1.
       (forall d. atom a0 ==> (pholds d a0 <=> d a0)) /\
       (forall d. atom a1 ==> (pholds d a1 <=> d a1))
       ==> (forall d.
                atom (a0 --> a1)
                ==> (pholds d (a0 --> a1) <=> d (a0 --> a1)))) /\
  (forall a0 a1.
       (forall d. atom a1 ==> (pholds d a1 <=> d a1))
       ==> (forall d.
                atom (!! a0 a1)
                ==> (pholds d (!! a0 a1) <=> d (!! a0 a1)))) [sufficient] by REWRITE_TAC [atom; pholds];
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let NEGATE_NEGATE = Miz3_inline.prove
 (`!p. literal p ==> (~~(~~p) = p)`,
  ("@binding:Logic/resolution.ml:74:4:NEGATE_NEGATE:0", {miz|forall p. literal p ==> ~~ (~~ p) = p
proof
  now [first]
    let p be form;
    assume atom p [hyp];
    thus ~~ (~~ p) = p by ASM_MESON_TAC [NEGATE_ATOM; NEGATE_NEG], hyp;
  end;
  now [second]
    let q p be form;
    assume atom q [hyp2];
    assume p = Not q [hyp3];
    thus ~~ (~~ p) = p by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [NEGATE_ATOM; NEGATE_NEG]), hyp2, hyp3;
  end;
  forall p. atom p \/ (exists q. atom q /\ p = Not q) ==> ~~ (~~ p) = p [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [literal], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic resolution step.                                                    *)
(* ------------------------------------------------------------------------- *)

let resolve = new_definition
  `resolve (p:form) cl1 cl2 = (cl1 DELETE p) UNION (cl2 DELETE ~~p)`;;

(* ------------------------------------------------------------------------- *)
(* Inductive definition of propositional resolution.                         *)
(* ------------------------------------------------------------------------- *)

let presproof_RULES,presproof_INDUCT,presproof_CASES = new_inductive_definition
  `(!cl. cl IN hyps ==> presproof hyps cl) /\
   (!p cl1 cl2.
       presproof hyps cl1 /\ presproof hyps cl2 /\ p IN cl1 /\ ~~p IN cl2
      ==> presproof hyps (resolve p cl1 cl2))`;;

(* ------------------------------------------------------------------------- *)
(* Interpretation of clause as formula (meaningful only if it's a clause).   *)
(* ------------------------------------------------------------------------- *)

let interp = new_definition
  `interp cl = ITLIST (||) (list_of_set cl) False`;;

(* ------------------------------------------------------------------------- *)
(* Compactness variant.                                                      *)
(* ------------------------------------------------------------------------- *)

let UNPSATISFIABLE_FINITE_SUBSET = Miz3_inline.prove
 (`!s. ~(psatisfiable s)
       ==> ?t. FINITE t /\ t SUBSET s /\ ~(psatisfiable t)`,
  ("@binding:Logic/resolution.ml:107:4:UNPSATISFIABLE_FINITE_SUBSET:0", {miz|!(s:form->bool).
    ~(psatisfiable:(form->bool)->bool) (s:form->bool)
    ==> (?(t:form->bool).
             (FINITE:(form->bool)->bool) (t:form->bool) /\
             (t:form->bool) SUBSET (s:form->bool) /\
             ~(psatisfiable:(form->bool)->bool) (t:form->bool)) [1]
proof
  !(s:form->bool).
      ~(?(v:form->bool).
            !(p:form).
                (p:form) IN (s:form->bool)
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (p:form))
      ==> (?(t:form->bool).
               (FINITE:(form->bool)->bool) (t:form->bool) /\
               (t:form->bool) SUBSET (s:form->bool) /\
               ~(?(v:form->bool).
                     !(p:form).
                         (p:form) IN (t:form->bool)
                         ==> (pholds:(form->bool)->form->bool)
                             (v:form->bool)
                             (p:form))) [2] by MESON_TAC [COMPACT_PROP];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psatisfiable]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Monotonicity w.r.t. hyps.                                                 *)
(* ------------------------------------------------------------------------- *)

let PRESPROOF_MONO = Miz3_inline.prove
 (`!hyps1 hyps2 c.
        presproof hyps1 c /\ hyps1 SUBSET hyps2 ==> presproof hyps2 c`,
  ("@binding:Logic/resolution.ml:116:4:PRESPROOF_MONO:0", {miz|forall hyps1 hyps2 c.
    presproof hyps1 c /\ hyps1 SUBSET hyps2 ==> presproof hyps2 c
proof
  let hyps1 be (form->bool)->bool;
  (forall cl.
       cl IN hyps1
       ==> (forall hyps2. hyps1 SUBSET hyps2 ==> presproof hyps2 cl)) /\
  (forall p cl1 cl2.
       (forall hyps2. hyps1 SUBSET hyps2 ==> presproof hyps2 cl1) /\
       (forall hyps2. hyps1 SUBSET hyps2 ==> presproof hyps2 cl2) /\
       p IN cl1 /\
       ~~ p IN cl2
       ==> (forall hyps2.
                hyps1 SUBSET hyps2
                ==> presproof hyps2 (resolve p cl1 cl2))) [sufficient3] by MESON_TAC [presproof_RULES; SUBSET];
  forall c.
      presproof hyps1 c
      ==> (forall hyps2. hyps1 SUBSET hyps2 ==> presproof hyps2 c) [sufficient2] by MATCH_MP_TAC presproof_INDUCT, sufficient3;
  forall c hyps2.
      presproof hyps1 c /\ hyps1 SUBSET hyps2 ==> presproof hyps2 c [sufficient] by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient2;
qed by GEN_REWRITE_TAC I [SWAP_FORALL_THM], sufficient;
|miz}));;

let PRESPROOF_TRANS = Miz3_inline.prove
 (`!hyps hyps' c.
        (!c'. c' IN hyps' ==> presproof hyps c') /\ presproof hyps' c
        ==> presproof hyps c`,
  ("@binding:Logic/resolution.ml:123:4:PRESPROOF_TRANS:0", {miz|forall hyps hyps' c.
    (forall c'. c' IN hyps' ==> presproof hyps c') /\ presproof hyps' c
    ==> presproof hyps c
proof
  forall hyps' hyps c.
      (forall c'. c' IN hyps' ==> presproof hyps c') /\ presproof hyps' c
      ==> presproof hyps c [sufficient]
  proof
    let hyps' be (form->bool)->bool;
    (forall cl.
         cl IN hyps'
         ==> (forall hyps.
                  (forall c'. c' IN hyps' ==> presproof hyps c')
                  ==> presproof hyps cl)) /\
    (forall p cl1 cl2.
         (forall hyps.
              (forall c'. c' IN hyps' ==> presproof hyps c')
              ==> presproof hyps cl1) /\
         (forall hyps.
              (forall c'. c' IN hyps' ==> presproof hyps c')
              ==> presproof hyps cl2) /\
         p IN cl1 /\
         ~~ p IN cl2
         ==> (forall hyps.
                  (forall c'. c' IN hyps' ==> presproof hyps c')
                  ==> presproof hyps (resolve p cl1 cl2))) [sufficient5] by MESON_TAC [presproof_RULES];
    forall c.
        presproof hyps' c
        ==> (forall hyps.
                 (forall c'. c' IN hyps' ==> presproof hyps c')
                 ==> presproof hyps c) [sufficient4] by MATCH_MP_TAC presproof_INDUCT, sufficient5;
    forall c hyps.
        presproof hyps' c
        ==> (forall c'. c' IN hyps' ==> presproof hyps c')
        ==> presproof hyps c [sufficient3] by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient4;
    forall hyps c.
        presproof hyps' c
        ==> (forall c'. c' IN hyps' ==> presproof hyps c')
        ==> presproof hyps c [sufficient2] by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient3;
  qed by ONCE_REWRITE_TAC [IMP_CONJ_ALT], sufficient2;
qed by GEN_REWRITE_TAC I [SWAP_FORALL_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let IMAGE_CLAUSE = Miz3_inline.prove
 (`{interp cl | cl IN hyps} = IMAGE interp hyps`,
  ("@binding:Logic/resolution.ml:136:4:IMAGE_CLAUSE:0", {miz|parameter hyps be (form->bool)->bool;
{interp cl | cl IN hyps} = IMAGE interp hyps by REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_IMAGE; CONJ_ACI];
|miz}));;

let PHOLDS_INTERP = Miz3_inline.prove
 (`!cl d. FINITE cl ==> (pholds d (interp cl) <=> ?p. p IN cl /\ pholds d p)`,
  ("@binding:Logic/resolution.ml:140:4:PHOLDS_INTERP:0", {miz|forall cl d.
    FINITE cl
    ==> (pholds d (interp cl) <=> (exists p. p IN cl /\ pholds d p))
proof
  let cl d be form->bool;
  assume FINITE cl [hyp];
  pholds d (ITLIST (||) [] False) <=>
  (exists p. p IN set_of_list [] /\ pholds d p) [base] by REWRITE_TAC [ITLIST; PHOLDS; set_of_list; NOT_IN_EMPTY];
  now [step]
    let h be form;
    let t be (form)list;
    assume pholds d (ITLIST (||) t False) <=>
    (exists p. p IN set_of_list t /\ pholds d p) [hyp2];
    thus pholds d (ITLIST (||) (CONS h t) False) <=>
    (exists p. p IN set_of_list (CONS h t) /\ pholds d p)
    proof
      pholds d h \/ pholds d (ITLIST (||) t False) <=>
      (exists p. p IN h INSERT set_of_list t /\ pholds d p) [sufficient4] by (ASM_REWRITE_TAC [IN_INSERT] THEN MESON_TAC []), hyp2;
    qed by REWRITE_TAC [ITLIST; PHOLDS; set_of_list; NOT_IN_EMPTY], sufficient4;
  end;
  forall l.
      pholds d (ITLIST (||) l False) <=>
      (exists p. p IN set_of_list l /\ pholds d p) [sufficient3] by LIST_INDUCT_TAC, base, step;
  pholds d (ITLIST (||) (list_of_set cl) False) <=>
  (exists p. p IN set_of_list (list_of_set cl) /\ pholds d p) [sufficient2] by SPEC_TAC
    (`list_of_set(cl:form->bool)`, `l:form list`), sufficient3;
  pholds d (ITLIST (||) (list_of_set cl) False) <=>
  (exists p. p IN cl /\ pholds d p) [sufficient] by FIRST_X_ASSUM
    (fun th ->
       GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV)
         [GSYM (CONJUNCT1 (MATCH_MP LIST_OF_SET_PROPERTIES th))]), hyp, sufficient2;
qed by REWRITE_TAC [interp], sufficient;
|miz}));;

let HOLDS_INTERP = Miz3_inline.prove
 (`!cl M v. FINITE cl
            ==> (holds M v (interp cl) <=> ?p. p IN cl /\ holds M v p)`,
  ("@binding:Logic/resolution.ml:150:4:HOLDS_INTERP:0", {miz|!cl (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)) v. (FINITE cl
==> (holds M v (interp cl) <=> (exists p. p IN cl /\ holds M v p)))
proof
  let cl be form->bool;
  let M be (?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool);
  let v be num->?214107;
  assume FINITE cl [hyp];
  holds M v (ITLIST (||) [] False) <=>
  (exists p. p IN set_of_list [] /\ holds M v p) [base] by REWRITE_TAC [ITLIST; HOLDS; set_of_list; NOT_IN_EMPTY];
  now [step]
    let h be form;
    let t be (form)list;
    assume holds M v (ITLIST (||) t False) <=>
    (exists p. p IN set_of_list t /\ holds M v p) [hyp2];
    thus holds M v (ITLIST (||) (CONS h t) False) <=>
    (exists p. p IN set_of_list (CONS h t) /\ holds M v p)
    proof
      holds M v h \/ holds M v (ITLIST (||) t False) <=>
      (exists p. p IN h INSERT set_of_list t /\ holds M v p) [sufficient4] by (ASM_REWRITE_TAC [IN_INSERT] THEN MESON_TAC []), hyp2;
    qed by REWRITE_TAC [ITLIST; HOLDS; set_of_list; NOT_IN_EMPTY], sufficient4;
  end;
  forall l.
      holds M v (ITLIST (||) l False) <=>
      (exists p. p IN set_of_list l /\ holds M v p) [sufficient3] by LIST_INDUCT_TAC, base, step;
  holds M v (ITLIST (||) (list_of_set cl) False) <=>
  (exists p. p IN set_of_list (list_of_set cl) /\ holds M v p) [sufficient2] by SPEC_TAC
    (`list_of_set(cl:form->bool)`, `l:form list`), sufficient3;
  holds M v (ITLIST (||) (list_of_set cl) False) <=>
  (exists p. p IN cl /\ holds M v p) [sufficient] by FIRST_X_ASSUM
    (fun th ->
       GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV)
         [GSYM (CONJUNCT1 (MATCH_MP LIST_OF_SET_PROPERTIES th))]), hyp, sufficient2;
qed by REWRITE_TAC [interp], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Assuming finite set of hypotheses.                                        *)
(* ------------------------------------------------------------------------- *)

let PRESPROOF_REFUTATION_COMPLETE_FINITE = Miz3_inline.prove
 (`FINITE hyps /\
   (!cl. cl IN hyps ==> clause cl) /\
   ~(psatisfiable {interp cl | cl IN hyps})
   ==> presproof hyps {}`,
  ("@binding:Logic/resolution.ml:165:4:PRESPROOF_REFUTATION_COMPLETE_FINITE:0", {miz|parameter hyps be (form->bool)->bool;
FINITE hyps /\
(!cl. cl IN hyps ==> clause cl) /\
~psatisfiable {interp cl | cl IN hyps}
==> presproof hyps {} [1]
proof
  !n.
      (!m.
           m < n
           ==> (!hyps.
                    FINITE hyps /\
                    CARD (UNIONS hyps) = m /\
                    (!cl. cl IN hyps ==> clause cl) /\
                    ~psatisfiable (IMAGE interp hyps)
                    ==> presproof hyps {}))
      ==> (!hyps.
               FINITE hyps /\
               CARD (UNIONS hyps) = n /\
               (!cl. cl IN hyps ==> clause cl) /\
               ~psatisfiable (IMAGE interp hyps)
               ==> presproof hyps {}) [2]
  proof
    let n be num;
    (!m.
    m < n
    ==> (!hyps.
        FINITE hyps /\
        CARD (UNIONS hyps) = m /\
        (!cl. cl IN hyps ==> clause cl) /\
        ~psatisfiable (IMAGE interp hyps)
        ==> presproof hyps {}))
    ==> (!hyps.
    FINITE hyps /\
    CARD (UNIONS hyps) = n /\
    (!cl. cl IN hyps ==> clause cl) /\
    ~psatisfiable (IMAGE interp hyps)
    ==> presproof hyps {}) [3]
    proof
      assume !m.
                 m < n
                 ==> (!hyps.
                          FINITE hyps /\
                          CARD (UNIONS hyps) = m /\
                          (!cl. cl IN hyps ==> clause cl) /\
                          ~psatisfiable (IMAGE interp hyps)
                          ==> presproof hyps {}) [4];
      !hyps.
          FINITE hyps /\
          CARD (UNIONS hyps) = n /\
          (!cl. cl IN hyps ==> clause cl) /\
          ~psatisfiable (IMAGE interp hyps)
          ==> presproof hyps {} [5]
      proof
        let hyps be (form->bool)->bool;
        {} IN hyps
        ==> FINITE hyps /\
            CARD (UNIONS hyps) = n /\
            (!cl. cl IN hyps ==> clause cl) /\
            ~psatisfiable (IMAGE interp hyps)
        ==> presproof hyps {} [6]
        proof
          assume {} IN hyps [7];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [presproof_RULES]),4,7;
        ~({} IN hyps)
        ==> FINITE hyps /\
            CARD (UNIONS hyps) = n /\
            (!cl. cl IN hyps ==> clause cl) /\
            ~psatisfiable (IMAGE interp hyps)
        ==> presproof hyps {} [8]
        proof
          assume ~({} IN hyps) [9];
          hyps = {}
          ==> FINITE hyps /\
              CARD (UNIONS hyps) = n /\
              (!cl. cl IN hyps ==> clause cl) /\
              ~psatisfiable (IMAGE interp hyps)
          ==> presproof hyps {} [10]
          proof
            assume hyps = {} [11];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [psatisfiable; IMAGE_CLAUSES; NOT_IN_EMPTY]),4,9,11;
          ~(hyps = {})
          ==> FINITE hyps /\
              CARD (UNIONS hyps) = n /\
              (!cl. cl IN hyps ==> clause cl) /\
              ~psatisfiable (IMAGE interp hyps)
          ==> presproof hyps {} [12]
          proof
            assume ~(hyps = {}) [13];
            ~psatisfiable (IMAGE interp hyps)
            ==> (!cl. cl IN hyps ==> clause cl)
            ==> CARD (UNIONS hyps) = n
            ==> FINITE hyps
            ==> presproof hyps {} [14]
            proof
              assume ~psatisfiable (IMAGE interp hyps) [15];
              assume !cl. cl IN hyps ==> clause cl [16];
              assume CARD (UNIONS hyps) = n [17];
              assume FINITE hyps [18];
              FINITE (UNIONS hyps) [19]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause; FINITE_UNIONS]),4,9,13,18,17,16,15;
              FINITE (UNIONS hyps) ==> presproof hyps {} [20]
              proof
                assume FINITE (UNIONS hyps) [21];
                (!p.
                     literal p
                     ==> (!t. t IN hyps ==> ~(p IN t)) \/
                         (!t. t IN hyps ==> ~(~~ p IN t)))
                ==> F [22]
                proof
                  assume !p.
                             literal p
                             ==> (!t. t IN hyps ==> ~(p IN t)) \/
                                 (!t. t IN hyps ==> ~(~~ p IN t)) [23];
                  !p x.
                      p = interp x /\ x IN hyps
                      ==> pholds (\p. p IN UNIONS hyps) p [24]
                  proof
                    let p be form;
                    !cl.
                        p = interp cl /\ cl IN hyps
                        ==> pholds (\p. p IN UNIONS hyps) p [25]
                    proof
                      let cl be form->bool;
                      cl IN hyps
                      ==> pholds (\p. p IN UNIONS hyps) (interp cl) [26]
                      proof
                        assume cl IN hyps [27];
                        FINITE cl [28]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),4,9,13,18,17,16,15,21,23,27;
                        FINITE cl
                        ==> pholds (\p. p IN UNIONS hyps) (interp cl) [29]
                        proof
                          assume FINITE cl [30];
                          ?p. p IN cl [31]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [EXTENSION; NOT_IN_EMPTY]),4,9,13,18,17,16,15,21,23,27,30;
                          !q.
                              q IN cl
                              ==> q IN cl /\
                                  pholds (\p. p IN UNIONS hyps) q [32]
                          proof
                            let q be form;
                            q IN cl
                            ==> q IN cl /\
                                pholds (\p. p IN UNIONS hyps) q [33]
                            proof
                              assume q IN cl [34];
                              literal q [35]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),4,9,13,18,17,16,15,21,23,27,30,34;
                              atom q
                              ==> q IN cl /\
                                  pholds (\p. p IN UNIONS hyps) q [36]
                              proof
                                assume atom q [37];
                                q IN UNIONS hyps [38]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_UNIONS; NEGATE_ATOM; literal]),4,9,13,18,17,16,15,21,23,27,30,34,37;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),4,9,13,18,17,16,15,21,23,27,30,34,37,38;
                              !q'.
                                  q = Not q'
                                  ==> atom q'
                                  ==> q IN cl /\
                                      pholds (\p. p IN UNIONS hyps) q [39]
                              proof
                                let q' be form;
                                assume q = Not q' [40];
                                assume atom q' [41];
                                ~(q' IN UNIONS hyps) [42]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_UNIONS; NEGATE_ATOM; literal]),4,9,13,18,17,16,15,21,23,27,30,34,41,40;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),4,9,13,18,17,16,15,21,23,27,30,34,41,40,42;
                              atom q \/ (?q'. atom q' /\ q = Not q')
                              ==> q IN cl /\
                                  pholds (\p. p IN UNIONS hyps) q [43]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),4,9,13,18,17,16,15,21,23,27,30,34,36,39;
                              literal q
                              ==> q IN cl /\
                                  pholds (\p. p IN UNIONS hyps) q [44]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal]),4,9,13,18,17,16,15,21,23,27,30,34,43;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal q") MP_TAC),4,9,13,18,17,16,15,21,23,27,30,34,35,44;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,9,13,18,17,16,15,21,23,27,30,33;
                          !p.
                              p IN cl
                              ==> p IN cl /\
                                  pholds (\p. p IN UNIONS hyps) p [45]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form")),4,9,13,18,17,16,15,21,23,27,30,32;
                          (?p. p IN cl)
                          ==> (?p.
                                   p IN cl /\
                                   pholds (\p. p IN UNIONS hyps) p) [46]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,9,13,18,17,16,15,21,23,27,30,45;
                          ?p.
                              p IN cl /\
                              pholds (\p. p IN UNIONS hyps) p [47]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?p:form. p IN cl") MP_TAC),4,9,13,18,17,16,15,21,23,27,30,31,46;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PHOLDS_INTERP]),4,9,13,18,17,16,15,21,23,27,30,47;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(cl:form->bool)") ASSUME_TAC),4,9,13,18,17,16,15,21,23,27,28,29;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)),4,9,13,18,17,16,15,21,23,26;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "cl:form->bool")),4,9,13,18,17,16,15,21,23,25;
                  !p.
                      p IN IMAGE interp hyps
                      ==> pholds (\p. p IN UNIONS hyps) p [48]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; LEFT_IMP_EXISTS_THM]),4,9,13,18,17,16,15,21,23,24;
                  ?v. !p. p IN IMAGE interp hyps ==> pholds v p [49]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\p:form. p IN UNIONS hyps")),4,9,13,18,17,16,15,21,23,48;
                  ~(?v. !p. p IN IMAGE interp hyps ==> pholds v p)
                  ==> F [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,9,13,18,17,16,15,21,23,49;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [psatisfiable]))),4,9,13,18,17,16,15,21,23,50;
                ~(!p.
                      literal p
                      ==> (!t. t IN hyps ==> ~(p IN t)) \/
                          (!t. t IN hyps ==> ~(~~ p IN t))) [51]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,9,13,18,17,16,15,21,22;
                ~(!p.
                      literal p
                      ==> (!t. ~(t IN hyps /\ p IN t)) \/
                          (!t. ~(t IN hyps /\ ~~ p IN t))) [52]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ b) <=> a ==> ~b")]),4,9,13,18,17,16,15,21,51;
                ~(!p.
                      literal p
                      ==> ~(p IN UNIONS hyps) \/ ~(~~ p IN UNIONS hyps)) [53]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNIONS; NOT_EXISTS_THM]),4,9,13,18,17,16,15,21,52;
                ~(!p.
                      ~(literal p /\
                        p IN UNIONS hyps /\
                        ~~ p IN UNIONS hyps)) [54]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ b /\\ c) <=> a ==> ~b \\/ ~c")]),4,9,13,18,17,16,15,21,53;
                ~ ~(?p.
                        literal p /\
                        p IN UNIONS hyps /\
                        ~~ p IN UNIONS hyps) [55]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (PURE_ONCE_REWRITE_TAC [NOT_EXISTS_THM]),4,9,13,18,17,16,15,21,54;
                ?p.
                    literal p /\
                    p IN UNIONS hyps /\
                    ~~ p IN UNIONS hyps [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [TAUT (parse_term "p <=> ~ ~ p")]),4,9,13,18,17,16,15,21,55;
                !p.
                    ~~ p IN UNIONS hyps
                    ==> p IN UNIONS hyps
                    ==> atom p
                    ==> (?p.
                             atom p /\
                             p IN UNIONS hyps /\
                             ~~ p IN UNIONS hyps) [57]
                proof
                  let p be form;
                  assume ~~ p IN UNIONS hyps [58];
                  assume p IN UNIONS hyps [59];
                  assume atom p [60];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,9,13,18,17,16,15,21,60,59,58;
                !p q.
                    ~~ p IN UNIONS hyps
                    ==> p IN UNIONS hyps
                    ==> p = Not q
                    ==> atom q
                    ==> (?p.
                             atom p /\
                             p IN UNIONS hyps /\
                             ~~ p IN UNIONS hyps) [61]
                proof
                  let p q be form;
                  assume ~~ p IN UNIONS hyps [62];
                  assume p IN UNIONS hyps [63];
                  assume p = Not q [64];
                  assume atom q [65];
                  ~~ q IN UNIONS hyps [66]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_ATOM]),4,9,13,18,17,16,15,21,65,64,63,62;
                  atom (~~ p) /\
                  ~~ p IN UNIONS hyps /\
                  ~~ (~~ p) IN UNIONS hyps [67]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NEGATE_NEG]),4,9,13,18,17,16,15,21,65,64,63,62,66;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "~~p")),4,9,13,18,17,16,15,21,65,64,63,62,67;
                (?p.
                     (atom p \/ (?q. atom q /\ p = Not q)) /\
                     p IN UNIONS hyps /\
                     ~~ p IN UNIONS hyps)
                ==> (?p.
                         atom p /\
                         p IN UNIONS hyps /\
                         ~~ p IN UNIONS hyps) [68]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),4,9,13,18,17,16,15,21,57,61;
                (?p.
                     literal p /\
                     p IN UNIONS hyps /\
                     ~~ p IN UNIONS hyps)
                ==> (?p.
                         atom p /\
                         p IN UNIONS hyps /\
                         ~~ p IN UNIONS hyps) [69]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal]),4,9,13,18,17,16,15,21,68;
                ?p. atom p /\ p IN UNIONS hyps /\ ~~ p IN UNIONS hyps [70] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?p. literal p /\\ p IN UNIONS hyps /\\ ~~p IN UNIONS hyps")
  MP_TAC),4,9,13,18,17,16,15,21,56,69;
                !p.
                    ~~ p IN UNIONS hyps
                    ==> p IN UNIONS hyps
                    ==> atom p
                    ==> presproof hyps {} [71]
                proof
                  let p be form;
                  assume ~~ p IN UNIONS hyps [72];
                  assume p IN UNIONS hyps [73];
                  assume atom p [74];
                  !hyps'.
                      {cl | cl IN hyps /\ ~(p IN cl) /\ ~(~~ p IN cl)} UNION
                      {cl | ?cl1 cl2.
                                cl1 IN hyps /\
                                cl2 IN hyps /\
                                p IN cl1 /\
                                ~(~~ p IN cl1) /\
                                ~~ p IN cl2 /\
                                ~(p IN cl2) /\
                                cl = resolve p cl1 cl2} =
                      hyps'
                      ==> (!hyps'.
                               CARD (UNIONS hyps') < CARD (UNIONS hyps) /\
                               FINITE hyps' /\
                               (!cl. cl IN hyps' ==> clause cl) /\
                               ~psatisfiable (IMAGE interp hyps')
                               ==> presproof hyps' {})
                      ==> presproof hyps {} [75]
                  proof
                    let hyps' be (form->bool)->bool;
                    assume {cl | cl IN hyps /\
                                 ~(p IN cl) /\
                                 ~(~~ p IN cl)} UNION
                           {cl | ?cl1 cl2.
                                     cl1 IN hyps /\
                                     cl2 IN hyps /\
                                     p IN cl1 /\
                                     ~(~~ p IN cl1) /\
                                     ~~ p IN cl2 /\
                                     ~(p IN cl2) /\
                                     cl = resolve p cl1 cl2} =
                           hyps' [76];
                    !cl. cl IN hyps' ==> presproof hyps cl [77]
                    proof
                      let cl be form->bool;
                      cl IN hyps /\ ~(p IN cl) /\ ~(~~ p IN cl) \/
                      (?cl1 cl2.
                           cl1 IN hyps /\
                           cl2 IN hyps /\
                           p IN cl1 /\
                           ~(~~ p IN cl1) /\
                           ~~ p IN cl2 /\
                           ~(p IN cl2) /\
                           cl = resolve p cl1 cl2)
                      ==> presproof hyps cl [78]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [presproof_RULES]),9,13,18,16,15,21,74,73,72,76;
                      cl IN
                      {cl | cl IN hyps /\ ~(p IN cl) /\ ~(~~ p IN cl)} UNION
                      {cl | ?cl1 cl2.
                                cl1 IN hyps /\
                                cl2 IN hyps /\
                                p IN cl1 /\
                                ~(~~ p IN cl1) /\
                                ~~ p IN cl2 /\
                                ~(p IN cl2) /\
                                cl = resolve p cl1 cl2}
                      ==> presproof hyps cl [79]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_ELIM_THM]),9,13,18,16,15,21,74,73,72,76,78;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,16,15,21,74,73,72,76,79;
                    !c'. c' IN hyps' ==> presproof hyps c' [80]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "cl:form->bool")),9,13,18,16,15,21,74,73,72,76,77;
                    presproof hyps' {} ==> presproof hyps {} [81]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [IMP_CONJ] PRESPROOF_TRANS)),9,13,18,16,15,21,74,73,72,76,80;
                    FINITE hyps /\
                    {cl | cl IN hyps /\ ~(p IN cl) /\ ~(~~ p IN cl)} SUBSET
                    hyps [82]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM]),9,13,18,16,15,21,74,73,72,76;
                    ?t.
                        FINITE t /\
                        {cl | cl IN hyps /\ ~(p IN cl) /\ ~(~~ p IN cl)} SUBSET
                        t [83]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "hyps:(form->bool)->bool")),9,13,18,16,15,21,74,73,72,76,82;
                    FINITE
                    {cl | cl IN hyps /\ ~(p IN cl) /\ ~(~~ p IN cl)} [84]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),9,13,18,16,15,21,74,73,72,76,83;
                    !x.
                        (?cl1 cl2.
                             cl1 IN hyps /\
                             cl2 IN hyps /\
                             p IN cl1 /\
                             ~(~~ p IN cl1) /\
                             ~~ p IN cl2 /\
                             ~(p IN cl2) /\
                             x = resolve p cl1 cl2)
                        ==> (?p1 p2.
                                 x = resolve p p1 p2 /\
                                 (?cl1 cl2.
                                      (cl1 IN hyps /\ cl2 IN hyps) /\
                                      p1,p2 = cl1,cl2)) [85]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [PAIR_EQ]),9,13,18,16,15,21,74,73,72,76;
                    !x.
                        (?cl1 cl2.
                             cl1 IN hyps /\
                             cl2 IN hyps /\
                             p IN cl1 /\
                             ~(~~ p IN cl1) /\
                             ~~ p IN cl2 /\
                             ~(p IN cl2) /\
                             x = resolve p cl1 cl2)
                        ==> (?p1 p2.
                                 x =
                                 (\(cl1,cl2). resolve p cl1 cl2)
                                 (p1,p2) /\
                                 (?cl1 cl2.
                                      (cl1 IN hyps /\ cl2 IN hyps) /\
                                      p1,p2 = cl1,cl2)) [86]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV)),9,13,18,16,15,21,74,73,72,76,85;
                    !x.
                        (?cl1 cl2.
                             cl1 IN hyps /\
                             cl2 IN hyps /\
                             p IN cl1 /\
                             ~(~~ p IN cl1) /\
                             ~~ p IN cl2 /\
                             ~(p IN cl2) /\
                             x = resolve p cl1 cl2)
                        ==> (?x'.
                                 x = (\(cl1,cl2). resolve p cl1 cl2) x' /\
                                 (?cl1 cl2.
                                      (cl1 IN hyps /\ cl2 IN hyps) /\
                                      x' = cl1,cl2)) [87]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [EXISTS_PAIR_THM]),9,13,18,16,15,21,74,73,72,76,86;
                    {cl | ?cl1 cl2.
                              cl1 IN hyps /\
                              cl2 IN hyps /\
                              p IN cl1 /\
                              ~(~~ p IN cl1) /\
                              ~~ p IN cl2 /\
                              ~(p IN cl2) /\
                              cl = resolve p cl1 cl2} SUBSET
                    IMAGE (\(cl1,cl2). resolve p cl1 cl2)
                    {cl1,cl2 | cl1 IN hyps /\ cl2 IN hyps} [88]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_THM]),9,13,18,16,15,21,74,73,72,76,87;
                    FINITE
                    (IMAGE (\(cl1,cl2). resolve p cl1 cl2)
                    {cl1,cl2 | cl1 IN hyps /\ cl2 IN hyps}) /\
                    {cl | ?cl1 cl2.
                              cl1 IN hyps /\
                              cl2 IN hyps /\
                              p IN cl1 /\
                              ~(~~ p IN cl1) /\
                              ~~ p IN cl2 /\
                              ~(p IN cl2) /\
                              cl = resolve p cl1 cl2} SUBSET
                    IMAGE (\(cl1,cl2). resolve p cl1 cl2)
                    {cl1,cl2 | cl1 IN hyps /\ cl2 IN hyps} [89]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMAGE; FINITE_PRODUCT]),9,13,18,16,15,21,74,73,72,76,88;
                    ?t.
                        FINITE t /\
                        {cl | ?cl1 cl2.
                                  cl1 IN hyps /\
                                  cl2 IN hyps /\
                                  p IN cl1 /\
                                  ~(~~ p IN cl1) /\
                                  ~~ p IN cl2 /\
                                  ~(p IN cl2) /\
                                  cl = resolve p cl1 cl2} SUBSET
                        t [90]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "IMAGE (\\(cl1,cl2). resolve p cl1 cl2)\n                      {(cl1,cl2) | cl1 IN hyps /\\ cl2 IN hyps}")),9,13,18,16,15,21,74,73,72,76,89;
                    FINITE
                    {cl | ?cl1 cl2.
                              cl1 IN hyps /\
                              cl2 IN hyps /\
                              p IN cl1 /\
                              ~(~~ p IN cl1) /\
                              ~~ p IN cl2 /\
                              ~(p IN cl2) /\
                              cl = resolve p cl1 cl2} [91]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),9,13,18,16,15,21,74,73,72,76,90;
                    FINITE
                    {cl | cl IN hyps /\ ~(p IN cl) /\ ~(~~ p IN cl)} /\
                    FINITE
                    {cl | ?cl1 cl2.
                              cl1 IN hyps /\
                              cl2 IN hyps /\
                              p IN cl1 /\
                              ~(~~ p IN cl1) /\
                              ~~ p IN cl2 /\
                              ~(p IN cl2) /\
                              cl = resolve p cl1 cl2} [92]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,74,73,72,76,84,91;
                    FINITE
                    ({cl | cl IN hyps /\ ~(p IN cl) /\ ~(~~ p IN cl)} UNION
                     {cl | ?cl1 cl2.
                               cl1 IN hyps /\
                               cl2 IN hyps /\
                               p IN cl1 /\
                               ~(~~ p IN cl1) /\
                               ~~ p IN cl2 /\
                               ~(p IN cl2) /\
                               cl = resolve p cl1 cl2}) [93]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_UNION]),9,13,18,16,15,21,74,73,72,76,92;
                    FINITE hyps' [94]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,16,15,21,74,73,72,76,93;
                    !cl. cl IN hyps' ==> clause cl [95]
                    proof
                      let cl be form->bool;
                      ~(~~ p IN cl)
                      ==> ~(p IN cl)
                      ==> cl IN hyps
                      ==> clause cl [96]
                      proof
                        assume ~(~~ p IN cl) [97];
                        assume ~(p IN cl) [98];
                        assume cl IN hyps [99];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),9,13,18,16,15,21,74,73,72,76,99,98,97;
                      !cl2 cl1.
                          cl = resolve p cl1 cl2
                          ==> ~(p IN cl2)
                          ==> ~~ p IN cl2
                          ==> ~(~~ p IN cl1)
                          ==> p IN cl1
                          ==> cl2 IN hyps
                          ==> cl1 IN hyps
                          ==> clause cl [100]
                      proof
                        let cl2 cl1 be form->bool;
                        assume cl = resolve p cl1 cl2 [101];
                        assume ~(p IN cl2) [102];
                        assume ~~ p IN cl2 [103];
                        assume ~(~~ p IN cl1) [104];
                        assume p IN cl1 [105];
                        assume cl2 IN hyps [106];
                        assume cl1 IN hyps [107];
                        (FINITE cl1 /\ FINITE cl2) /\
                        (!p'.
                             p' IN cl1 /\ ~(p' = p) \/
                             p' IN cl2 /\ ~(p' = ~~ p)
                             ==> literal p') [108]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),9,13,18,16,15,21,74,73,72,76,107,106,105,104,103,102,101;
                        FINITE (cl1 DELETE p UNION cl2 DELETE ~~ p) /\
                        (!p'.
                             p' IN cl1 DELETE p UNION cl2 DELETE ~~ p
                             ==> literal p') [109]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_UNION; FINITE_DELETE; IN_UNION; IN_DELETE]),9,13,18,16,15,21,74,73,72,76,107,106,105,104,103,102,101,108;
                        clause (resolve p cl1 cl2) [110]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [clause; resolve]),9,13,18,16,15,21,74,73,72,76,107,106,105,104,103,102,101,109;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),9,13,18,16,15,21,74,73,72,76,107,106,105,104,103,102,101,110;
                      cl IN hyps /\ ~(p IN cl) /\ ~(~~ p IN cl) \/
                      (?cl1 cl2.
                           cl1 IN hyps /\
                           cl2 IN hyps /\
                           p IN cl1 /\
                           ~(~~ p IN cl1) /\
                           ~~ p IN cl2 /\
                           ~(p IN cl2) /\
                           cl = resolve p cl1 cl2)
                      ==> clause cl [111]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),9,13,18,16,15,21,74,73,72,76,96,100;
                      cl IN
                      {cl | cl IN hyps /\ ~(p IN cl) /\ ~(~~ p IN cl)} UNION
                      {cl | ?cl1 cl2.
                                cl1 IN hyps /\
                                cl2 IN hyps /\
                                p IN cl1 /\
                                ~(~~ p IN cl1) /\
                                ~~ p IN cl2 /\
                                ~(p IN cl2) /\
                                cl = resolve p cl1 cl2}
                      ==> clause cl [112]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_ELIM_THM]),9,13,18,16,15,21,74,73,72,76,111;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,16,15,21,74,73,72,76,112;
                    !x.
                        (?t.
                             (t IN hyps /\ ~(p IN t) /\ ~(~~ p IN t) \/
                              (?cl1 cl2.
                                   cl1 IN hyps /\
                                   cl2 IN hyps /\
                                   p IN cl1 /\
                                   ~(~~ p IN cl1) /\
                                   ~~ p IN cl2 /\
                                   ~(p IN cl2) /\
                                   (!x.
                                        (x IN t) =
                                        (x IN cl1 /\ ~(x = p) \/
                                         x IN cl2 /\ ~(x = ~~ p))))) /\
                             x IN t)
                        ==> ((?t. t IN hyps /\ x IN t) /\ ~(x = p)) /\
                            ~(x = ~~ p) [113]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),9,13,18,16,15,21,74,73,72,76;
                    !x.
                        (?t.
                             (t IN hyps /\ ~(p IN t) /\ ~(~~ p IN t) \/
                              (?cl1 cl2.
                                   cl1 IN hyps /\
                                   cl2 IN hyps /\
                                   p IN cl1 /\
                                   ~(~~ p IN cl1) /\
                                   ~~ p IN cl2 /\
                                   ~(p IN cl2) /\
                                   t = resolve p cl1 cl2)) /\
                             x IN t)
                        ==> ((?t. t IN hyps /\ x IN t) /\ ~(x = p)) /\
                            ~(x = ~~ p) [114]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; resolve; IN_UNION; IN_DELETE]),9,13,18,16,15,21,74,73,72,76,113;
                    UNIONS
                    ({cl | cl IN hyps /\ ~(p IN cl) /\ ~(~~ p IN cl)} UNION
                     {cl | ?cl1 cl2.
                               cl1 IN hyps /\
                               cl2 IN hyps /\
                               p IN cl1 /\
                               ~(~~ p IN cl1) /\
                               ~~ p IN cl2 /\
                               ~(p IN cl2) /\
                               cl = resolve p cl1 cl2}) SUBSET
                    UNIONS hyps DELETE p DELETE ~~ p [115]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNIONS; IN_UNION; IN_DELETE; IN_ELIM_THM]),9,13,18,16,15,21,74,73,72,76,114;
                    UNIONS hyps' SUBSET
                    UNIONS hyps DELETE p DELETE ~~ p [116]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,16,15,21,74,73,72,76,115;
                    FINITE (UNIONS hyps DELETE p DELETE ~~ p) [117]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FINITE_UNIONS; FINITE_DELETE]),9,13,18,16,15,21,74,73,72,76;
                    UNIONS hyps' SUBSET
                    UNIONS hyps DELETE p DELETE ~~ p /\
                    FINITE (UNIONS hyps DELETE p DELETE ~~ p) [118]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,74,73,72,76,116,117;
                    CARD (UNIONS hyps') <=
                    CARD (UNIONS hyps DELETE p DELETE ~~ p) [119]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),9,13,18,16,15,21,74,73,72,76,118;
                    CARD (UNIONS hyps) - 1 - 1 < CARD (UNIONS hyps) [120]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [HAS_SIZE;
  HAS_SIZE_0;
  MEMBER_NOT_EMPTY;
  ARITH_RULE (parse_term "~(n = 0) ==> n - 1 - 1 < n")]),9,13,18,16,15,21,74,73,72,76;
                    (if ~~ p IN UNIONS hyps DELETE p
                     then CARD (UNIONS hyps) - 1 - 1
                     else CARD (UNIONS hyps) - 1) <
                    CARD (UNIONS hyps) [121]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_DELETE; NEGATE_REFL]),9,13,18,16,15,21,74,73,72,76,120;
                    CARD (UNIONS hyps DELETE p DELETE ~~ p) <
                    CARD (UNIONS hyps) [122]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_DELETE; FINITE_DELETE]),9,13,18,16,15,21,74,73,72,76,121;
                    CARD (UNIONS hyps') <=
                    CARD (UNIONS hyps DELETE p DELETE ~~ p) /\
                    CARD (UNIONS hyps DELETE p DELETE ~~ p) <
                    CARD (UNIONS hyps) [123]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,74,73,72,76,119,122;
                    ?n.
                        CARD (UNIONS hyps') <= n /\
                        n < CARD (UNIONS hyps) [124]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CARD(((UNIONS hyps) DELETE p) DELETE ~~p)")),9,13,18,16,15,21,74,73,72,76,123;
                    CARD (UNIONS hyps') < CARD (UNIONS hyps) [125]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LET_TRANS),9,13,18,16,15,21,74,73,72,76,124;
                    (!cl. cl IN hyps' ==> clause cl)
                    ==> ~psatisfiable (IMAGE interp hyps') [126]
                    proof
                      assume !cl. cl IN hyps' ==> clause cl [127];
                      !d.
                          (!p x.
                               p = interp x /\ x IN hyps'
                               ==> pholds d (interp x))
                          ==> (?v.
                                   !p x.
                                       p = interp x /\ x IN hyps
                                       ==> pholds v (interp x)) [128]
                      proof
                        let d be form->bool;
                        (!cl.
                             cl IN hyps'
                             ==> FINITE cl /\
                                 (!p. p IN cl ==> literal p))
                        ==> {cl | cl IN hyps /\
                                  ~(p IN cl) /\
                                  ~(~~ p IN cl)} UNION
                            {cl | ?cl1 cl2.
                                      cl1 IN hyps /\
                                      cl2 IN hyps /\
                                      p IN cl1 /\
                                      ~(~~ p IN cl1) /\
                                      ~~ p IN cl2 /\
                                      ~(p IN cl2) /\
                                      cl = resolve p cl1 cl2} =
                            hyps'
                        ==> ~~ p IN UNIONS hyps
                        ==> p IN UNIONS hyps
                        ==> atom p
                        ==> FINITE (UNIONS hyps)
                        ==> (!cl.
                                 cl IN hyps
                                 ==> FINITE cl /\
                                     (!p. p IN cl ==> literal p))
                        ==> (!x. x IN hyps' ==> pholds d (interp x))
                        ==> (?v. !x. x IN hyps ==> pholds v (interp x)) [129]
                        proof
                          assume !cl.
                                     cl IN hyps'
                                     ==> FINITE cl /\
                                         (!p. p IN cl ==> literal p) [130];
                          assume {cl | cl IN hyps /\
                                       ~(p IN cl) /\
                                       ~(~~ p IN cl)} UNION
                                 {cl | ?cl1 cl2.
                                           cl1 IN hyps /\
                                           cl2 IN hyps /\
                                           p IN cl1 /\
                                           ~(~~ p IN cl1) /\
                                           ~~ p IN cl2 /\
                                           ~(p IN cl2) /\
                                           cl = resolve p cl1 cl2} =
                                 hyps' [131];
                          assume ~~ p IN UNIONS hyps [132];
                          assume p IN UNIONS hyps [133];
                          assume atom p [134];
                          assume FINITE (UNIONS hyps) [135];
                          assume !cl.
                                     cl IN hyps
                                     ==> FINITE cl /\
                                         (!p. p IN cl ==> literal p) [136];
                          (!x.
                               x IN hyps'
                               ==> (?p. p IN x /\ pholds d p))
                          ==> (?v.
                                   !x.
                                       x IN hyps
                                       ==> (?p. p IN x /\ pholds v p)) [137]
                          proof
                            assume !x.
                                       x IN hyps'
                                       ==> (?p. p IN x /\ pholds d p) [138];
                            (!cl.
                                 cl IN hyps /\ p IN cl /\ ~(~~ p IN cl)
                                 ==> (?q.
                                          q IN cl DELETE p /\
                                          pholds d q))
                            ==> (?v.
                                     !x.
                                         x IN hyps
                                         ==> (?p. p IN x /\ pholds v p)) [139]
                            proof
                              assume !cl.
                                         cl IN hyps /\
                                         p IN cl /\
                                         ~(~~ p IN cl)
                                         ==> (?q.
                                                  q IN cl DELETE p /\
                                                  pholds d q) [140];
                              !cl.
                                  cl IN hyps
                                  ==> (?p'.
                                           p' IN cl /\
                                           pholds
                                           (\x.
                                                if x = p
                                                then F
                                                else d x)
                                           p') [141]
                              proof
                                let cl be form->bool;
                                cl IN hyps
                                ==> (?p'.
                                         p' IN cl /\
                                         pholds
                                         (\x. if x = p then F else d x)
                                         p') [142]
                                proof
                                  assume cl IN hyps [143];
                                  ~~ p IN cl
                                  ==> (?p'.
                                           p' IN cl /\
                                           pholds
                                           (\x.
                                                if x = p
                                                then F
                                                else d x)
                                           p') [144]
                                  proof
                                    assume ~~ p IN cl [145];
                                    ~~ p IN cl /\
                                    pholds
                                    (\x. if x = p then F else d x)
                                    (~~ p) [146]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [PHOLDS_NEGATE;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,138,140,143,145;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "~~p")),9,13,18,136,135,134,133,132,131,130,138,140,143,145,146;
                                  ~(~~ p IN cl)
                                  ==> (?p'.
                                           p' IN cl /\
                                           pholds
                                           (\x.
                                                if x = p
                                                then F
                                                else d x)
                                           p') [147]
                                  proof
                                    assume ~(~~ p IN cl) [148];
                                    p IN cl
                                    ==> (?p'.
                                             p' IN cl /\
                                             pholds
                                             (\x.
                                                  if x = p
                                                  then F
                                                  else d x)
                                             p') [149]
                                    proof
                                      assume p IN cl [150];
                                      !q.
                                          q IN cl DELETE p /\
                                          pholds d q
                                          ==> q IN cl /\
                                              pholds
                                              (\x.
                                                   if x = p
                                                   then F
                                                   else d x)
                                              q [151]
                                      proof
                                        let q be form;
                                        pholds d q
                                        ==> ~(q = p)
                                        ==> q IN cl
                                        ==> q IN cl /\
                                            pholds
                                            (\x.
                                                 if x = p
                                                 then F
                                                 else d x)
                                            q [152]
                                        proof
                                          assume pholds d q [153];
                                          assume ~(q = p) [154];
                                          assume q IN cl [155];
                                          literal q [156]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,13,18,136,135,134,133,132,131,130,138,143,148,150,155,154,153;
                                          atom q ==> d q [157]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,138,143,148,150,155,154,153;
                                          atom q
                                          ==> pholds
                                              (\x.
                                                   if x = p
                                                   then F
                                                   else d x)
                                              q [158]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,138,143,148,150,155,154,153,157;
                                          !r.
                                              atom r
                                              ==> pholds d (Not r)
                                              ==> ~(Not r = p)
                                              ==> Not r IN cl
                                              ==> pholds
                                                  (\x.
                                                       if x = p
                                                       then F
                                                       else d x)
                                                  (Not r) [159]
                                          proof
                                            let r be form;
                                            assume atom r [160];
                                            assume pholds d (Not r) [161];
                                            assume ~(Not r = p) [162];
                                            assume Not r IN cl [163];
                                            r = p ==> ~F [164]
                                            proof
                                              assume r = p [165];
                                            qed
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),9,13,18,136,135,134,133,132,131,130,138,143,148,150,163,162,161,160,165;
                                            ~(r = p) ==> ~d r [166]
                                            proof
                                              assume ~(r = p) [167];
                                            qed
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,138,143,148,150,163,162,161,160,167;
                                            ~(if r = p then F else d r) [168]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,136,135,134,133,132,131,130,138,143,148,150,163,162,161,160,164,166;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,138,143,148,150,163,162,161,160,168;
                                          (?q'. atom q' /\ q = Not q')
                                          ==> pholds
                                              (\x.
                                                   if x = p
                                                   then F
                                                   else d x)
                                              q [169]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:form")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))),9,13,18,136,135,134,133,132,131,130,138,143,148,150,155,154,153,159;
                                          atom q \/
                                          (?q'. atom q' /\ q = Not q')
                                          ==> pholds
                                              (\x.
                                                   if x = p
                                                   then F
                                                   else d x)
                                              q [170]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),9,13,18,136,135,134,133,132,131,130,138,143,148,150,155,154,153,158,169;
                                          literal q
                                          ==> pholds
                                              (\x.
                                                   if x = p
                                                   then F
                                                   else d x)
                                              q [171]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal]),9,13,18,136,135,134,133,132,131,130,138,143,148,150,155,154,153,170;
                                          pholds
                                          (\x.
                                               if x = p then F else d x)
                                          q [172]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal q") MP_TAC),9,13,18,136,135,134,133,132,131,130,138,143,148,150,155,154,153,156,171;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,136,135,134,133,132,131,130,138,143,148,150,155,154,153,172;
                                        (q IN cl /\ ~(q = p)) /\
                                        pholds d q
                                        ==> q IN cl /\
                                            pholds
                                            (\x.
                                                 if x = p
                                                 then F
                                                 else d x)
                                            q [173]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,13,18,136,135,134,133,132,131,130,138,143,148,150,152;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE]),9,13,18,136,135,134,133,132,131,130,138,143,148,150,173;
                                      (?q.
                                           q IN cl DELETE p /\
                                           pholds d q)
                                      ==> (?p'.
                                               p' IN cl /\
                                               pholds
                                               (\x.
                                                    if x = p
                                                    then F
                                                    else d x)
                                               p') [174]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),9,13,18,136,135,134,133,132,131,130,138,143,148,150,151;
                                      (cl IN hyps /\
                                       p IN cl /\
                                       ~(~~ p IN cl)
                                       ==> (?q.
                                                q IN cl DELETE p /\
                                                pholds d q))
                                      ==> (?p'.
                                               p' IN cl /\
                                               pholds
                                               (\x.
                                                    if x = p
                                                    then F
                                                    else d x)
                                               p') [175]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,136,135,134,133,132,131,130,138,143,148,150,174;
                                      (!cl.
                                           cl IN hyps /\
                                           p IN cl /\
                                           ~(~~ p IN cl)
                                           ==> (?q.
                                                    q IN cl DELETE p /\
                                                    pholds d q))
                                      ==> (?p'.
                                               p' IN cl /\
                                               pholds
                                               (\x.
                                                    if x = p
                                                    then F
                                                    else d x)
                                               p') [176]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "cl:form->bool")))),9,13,18,136,135,134,133,132,131,130,138,143,148,150,175;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!cl. cl IN hyps /\\ p IN cl /\\ ~(~~p IN cl)\n             ==> (?q. q IN cl DELETE p /\\ pholds d q)")),9,13,18,136,135,134,133,132,131,130,138,140,143,148,150,176;
                                    ~(p IN cl)
                                    ==> (?p'.
                                             p' IN cl /\
                                             pholds
                                             (\x.
                                                  if x = p
                                                  then F
                                                  else d x)
                                             p') [177]
                                    proof
                                      assume ~(p IN cl) [178];
                                      !q.
                                          q IN cl /\ pholds d q
                                          ==> q IN cl /\
                                              pholds
                                              (\x.
                                                   if x = p
                                                   then F
                                                   else d x)
                                              q [179]
                                      proof
                                        let q be form;
                                        pholds d q
                                        ==> q IN cl
                                        ==> q IN cl /\
                                            pholds
                                            (\x.
                                                 if x = p
                                                 then F
                                                 else d x)
                                            q [180]
                                        proof
                                          assume pholds d q [181];
                                          assume q IN cl [182];
                                          literal q [183]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,13,18,136,135,134,133,132,131,130,140,143,148,178,182,181;
                                          q = p ==> atom q ==> F [184]
                                          proof
                                            assume q = p [185];
                                          qed
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,140,143,148,178,182,181,185;
                                          ~(q = p) ==> atom q ==> d q [186]
                                          proof
                                            assume ~(q = p) [187];
                                          qed
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,140,143,148,178,182,181,187;
                                          atom q
                                          ==> (if q = p then F else d q) [188]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,136,135,134,133,132,131,130,140,143,148,178,182,181,184,186;
                                          atom q
                                          ==> pholds
                                              (\x.
                                                   if x = p
                                                   then F
                                                   else d x)
                                              q [189]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,140,143,148,178,182,181,188;
                                          !r.
                                              atom r
                                              ==> pholds d (Not r)
                                              ==> Not r IN cl
                                              ==> pholds
                                                  (\x.
                                                       if x = p
                                                       then F
                                                       else d x)
                                                  (Not r) [190]
                                          proof
                                            let r be form;
                                            assume atom r [191];
                                            assume pholds d (Not r) [192];
                                            assume Not r IN cl [193];
                                            r = p ==> ~F [194]
                                            proof
                                              assume r = p [195];
                                            qed
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),9,13,18,136,135,134,133,132,131,130,140,143,148,178,193,192,191,195;
                                            ~(r = p) ==> ~d r [196]
                                            proof
                                              assume ~(r = p) [197];
                                            qed
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,140,143,148,178,193,192,191,197;
                                            ~(if r = p then F else d r) [198]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,136,135,134,133,132,131,130,140,143,148,178,193,192,191,194,196;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,140,143,148,178,193,192,191,198;
                                          (?q'. atom q' /\ q = Not q')
                                          ==> pholds
                                              (\x.
                                                   if x = p
                                                   then F
                                                   else d x)
                                              q [199]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:form")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))),9,13,18,136,135,134,133,132,131,130,140,143,148,178,182,181,190;
                                          atom q \/
                                          (?q'. atom q' /\ q = Not q')
                                          ==> pholds
                                              (\x.
                                                   if x = p
                                                   then F
                                                   else d x)
                                              q [200]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),9,13,18,136,135,134,133,132,131,130,140,143,148,178,182,181,189,199;
                                          literal q
                                          ==> pholds
                                              (\x.
                                                   if x = p
                                                   then F
                                                   else d x)
                                              q [201]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal]),9,13,18,136,135,134,133,132,131,130,140,143,148,178,182,181,200;
                                          pholds
                                          (\x.
                                               if x = p then F else d x)
                                          q [202]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal q") MP_TAC),9,13,18,136,135,134,133,132,131,130,140,143,148,178,182,181,183,201;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,136,135,134,133,132,131,130,140,143,148,178,182,181,202;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,13,18,136,135,134,133,132,131,130,140,143,148,178,180;
                                      !p'.
                                          p' IN cl /\ pholds d p'
                                          ==> p' IN cl /\
                                              pholds
                                              (\x.
                                                   if x = p
                                                   then F
                                                   else d x)
                                              p' [203]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form")),9,13,18,136,135,134,133,132,131,130,140,143,148,178,179;
                                      (?p. p IN cl /\ pholds d p)
                                      ==> (?p'.
                                               p' IN cl /\
                                               pholds
                                               (\x.
                                                    if x = p
                                                    then F
                                                    else d x)
                                               p') [204]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),9,13,18,136,135,134,133,132,131,130,140,143,148,178,203;
                                      (cl IN
                                       {cl | cl IN hyps /\
                                             ~(p IN cl) /\
                                             ~(~~ p IN cl)}
                                       ==> (?p. p IN cl /\ pholds d p))
                                      ==> (?p'.
                                               p' IN cl /\
                                               pholds
                                               (\x.
                                                    if x = p
                                                    then F
                                                    else d x)
                                               p') [205]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),9,13,18,136,135,134,133,132,131,130,140,143,148,178,204;
                                      (cl IN
                                       {cl | cl IN hyps /\
                                             ~(p IN cl) /\
                                             ~(~~ p IN cl)} \/
                                       cl IN
                                       {cl | ?cl1 cl2.
                                                 cl1 IN hyps /\
                                                 cl2 IN hyps /\
                                                 p IN cl1 /\
                                                 ~(~~ p IN cl1) /\
                                                 ~~ p IN cl2 /\
                                                 ~(p IN cl2) /\
                                                 cl = resolve p cl1 cl2}
                                       ==> (?p. p IN cl /\ pholds d p))
                                      ==> (?p'.
                                               p' IN cl /\
                                               pholds
                                               (\x.
                                                    if x = p
                                                    then F
                                                    else d x)
                                               p') [206]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "((a ==> c) ==> d) ==> (a \\/ b ==> c) ==> d"))),9,13,18,136,135,134,133,132,131,130,140,143,148,178,205;
                                      (cl IN
                                       {cl | cl IN hyps /\
                                             ~(p IN cl) /\
                                             ~(~~ p IN cl)} UNION
                                       {cl | ?cl1 cl2.
                                                 cl1 IN hyps /\
                                                 cl2 IN hyps /\
                                                 p IN cl1 /\
                                                 ~(~~ p IN cl1) /\
                                                 ~~ p IN cl2 /\
                                                 ~(p IN cl2) /\
                                                 cl = resolve p cl1 cl2}
                                       ==> (?p. p IN cl /\ pholds d p))
                                      ==> (?p'.
                                               p' IN cl /\
                                               pholds
                                               (\x.
                                                    if x = p
                                                    then F
                                                    else d x)
                                               p') [207]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION]),9,13,18,136,135,134,133,132,131,130,140,143,148,178,206;
                                      (cl IN hyps'
                                       ==> (?p. p IN cl /\ pholds d p))
                                      ==> (?p'.
                                               p' IN cl /\
                                               pholds
                                               (\x.
                                                    if x = p
                                                    then F
                                                    else d x)
                                               p') [208]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,136,135,134,133,132,131,130,140,143,148,178,207;
                                      (!x.
                                           x IN hyps'
                                           ==> (?p.
                                                    p IN x /\
                                                    pholds d p))
                                      ==> (?p'.
                                               p' IN cl /\
                                               pholds
                                               (\x.
                                                    if x = p
                                                    then F
                                                    else d x)
                                               p') [209]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "cl:form->bool")))),9,13,18,136,135,134,133,132,131,130,140,143,148,178,208;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!x. x IN hyps' ==> (?p. p IN x /\\ pholds d p)")),9,13,18,136,135,134,133,132,131,130,138,140,143,148,178,209;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p:form IN cl")),9,13,18,136,135,134,133,132,131,130,138,140,143,148,149,177;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "~~p IN cl")),9,13,18,136,135,134,133,132,131,130,138,140,143,144,147;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),9,13,18,136,135,134,133,132,131,130,138,140,142;
                              !x.
                                  x IN hyps
                                  ==> (?p'.
                                           p' IN x /\
                                           pholds
                                           (\x.
                                                if x = p
                                                then F
                                                else d x)
                                           p') [210]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "cl:form->bool")),9,13,18,136,135,134,133,132,131,130,138,140,141;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x:form. if x = p then F else d(x)")),9,13,18,136,135,134,133,132,131,130,138,140,210;
                            ~(!cl.
                                  cl IN hyps /\
                                  p IN cl /\
                                  ~(~~ p IN cl)
                                  ==> (?q.
                                           q IN cl DELETE p /\
                                           pholds d q))
                            ==> (?v.
                                     !x.
                                         x IN hyps
                                         ==> (?p. p IN x /\ pholds v p)) [211]
                            proof
                              assume ~(!cl.
                                           cl IN hyps /\
                                           p IN cl /\
                                           ~(~~ p IN cl)
                                           ==> (?q.
                                                    q IN cl DELETE p /\
                                                    pholds d q)) [212];
                              !cl1.
                                  (!q.
                                       ~(q IN cl1 DELETE p /\
                                         pholds d q))
                                  ==> ~(~~ p IN cl1)
                                  ==> p IN cl1
                                  ==> cl1 IN hyps
                                  ==> (?v.
                                           !x.
                                               x IN hyps
                                               ==> (?p.
                                                        p IN x /\
                                                        pholds v p)) [213]
                              proof
                                let cl1 be form->bool;
                                assume !q.
                                           ~(q IN cl1 DELETE p /\
                                             pholds d q) [214];
                                assume ~(~~ p IN cl1) [215];
                                assume p IN cl1 [216];
                                assume cl1 IN hyps [217];
                                (!cl.
                                     cl IN hyps /\
                                     ~~ p IN cl /\
                                     ~(p IN cl)
                                     ==> (?q.
                                              q IN cl DELETE ~~ p /\
                                              pholds d q))
                                ==> (?v.
                                         !x.
                                             x IN hyps
                                             ==> (?p.
                                                      p IN x /\
                                                      pholds v p)) [218]
                                proof
                                  assume !cl.
                                             cl IN hyps /\
                                             ~~ p IN cl /\
                                             ~(p IN cl)
                                             ==> (?q.
                                                      q IN
                                                      cl DELETE ~~ p /\
                                                      pholds d q) [219];
                                  !cl.
                                      cl IN hyps
                                      ==> (?p'.
                                               p' IN cl /\
                                               pholds
                                               (\x.
                                                    if x = p
                                                    then T
                                                    else d x)
                                               p') [220]
                                  proof
                                    let cl be form->bool;
                                    cl IN hyps
                                    ==> (?p'.
                                             p' IN cl /\
                                             pholds
                                             (\x.
                                                  if x = p
                                                  then T
                                                  else d x)
                                             p') [221]
                                    proof
                                      assume cl IN hyps [222];
                                      p IN cl
                                      ==> (?p'.
                                               p' IN cl /\
                                               pholds
                                               (\x.
                                                    if x = p
                                                    then T
                                                    else d x)
                                               p') [223]
                                      proof
                                        assume p IN cl [224];
                                        p IN cl /\
                                        pholds
                                        (\x. if x = p then T else d x)
                                        p [225]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [PHOLDS_NEGATE;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,219,222,224;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:form")),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,219,222,224,225;
                                      ~(p IN cl)
                                      ==> (?p'.
                                               p' IN cl /\
                                               pholds
                                               (\x.
                                                    if x = p
                                                    then T
                                                    else d x)
                                               p') [226]
                                      proof
                                        assume ~(p IN cl) [227];
                                        ~~ p IN cl
                                        ==> (?p'.
                                                 p' IN cl /\
                                                 pholds
                                                 (\x.
                                                      if x = p
                                                      then T
                                                      else d x)
                                                 p') [228]
                                        proof
                                          assume ~~ p IN cl [229];
                                          !q.
                                              q IN cl DELETE ~~ p /\
                                              pholds d q
                                              ==> q IN cl /\
                                                  pholds
                                                  (\x.
                                                       if x = p
                                                       then T
                                                       else d x)
                                                  q [230]
                                          proof
                                            let q be form;
                                            pholds d q
                                            ==> ~(q = ~~ p)
                                            ==> q IN cl
                                            ==> q IN cl /\
                                                pholds
                                                (\x.
                                                     if x = p
                                                     then T
                                                     else d x)
                                                q [231]
                                            proof
                                              assume pholds d q [232];
                                              assume ~(q = ~~ p) [233];
                                              assume q IN cl [234];
                                              literal q [235]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,234,233,232;
                                              q = p ==> atom q ==> T [236]
                                              proof
                                                assume q = p [237];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,234,233,232,237;
                                              ~(q = p)
                                              ==> atom q
                                              ==> d q [238]
                                              proof
                                                assume ~(q = p) [239];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,234,233,232,239;
                                              atom q
                                              ==> (if q = p
                                                   then T
                                                   else d q) [240]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,234,233,232,236,238;
                                              atom q
                                              ==> pholds
                                                  (\x.
                                                       if x = p
                                                       then T
                                                       else d x)
                                                  q [241]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,234,233,232,240;
                                              !r.
                                                  atom r
                                                  ==> pholds d (Not r)
                                                  ==> ~(Not r = ~~ p)
                                                  ==> Not r IN cl
                                                  ==> pholds
                                                      (\x.
                                                           if x = p
                                                           then T
                                                           else 
                                                          d x)
                                                      (Not r) [242]
                                              proof
                                                let r be form;
                                                assume atom r [243];
                                                assume pholds d (Not r) [244];
                                                assume ~(Not r = ~~ p) [245];
                                                assume Not r IN cl [246];
                                                r = p ==> ~T [247]
                                                proof
                                                  assume r = p [248];
                                                  F [249]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0";
  NEGATE_ATOM]),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,246,245,244,243,248;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,246,245,244,243,248,249;
                                                ~(r = p) ==> ~d r [250]
                                                proof
                                                  assume ~(r = p) [251];
                                                qed
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0";
  NEGATE_ATOM]),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,246,245,244,243,251;
                                                ~(if r = p
                                                  then T
                                                  else d r) [252]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,246,245,244,243,247,250;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,246,245,244,243,252;
                                              (?q'.
                                                   atom q' /\
                                                   q = Not q')
                                              ==> pholds
                                                  (\x.
                                                       if x = p
                                                       then T
                                                       else d x)
                                                  q [253]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:form")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,234,233,232,242;
                                              atom q \/
                                              (?q'.
                                                   atom q' /\
                                                   q = Not q')
                                              ==> pholds
                                                  (\x.
                                                       if x = p
                                                       then T
                                                       else d x)
                                                  q [254]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,234,233,232,241,253;
                                              literal q
                                              ==> pholds
                                                  (\x.
                                                       if x = p
                                                       then T
                                                       else d x)
                                                  q [255]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal]),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,234,233,232,254;
                                              pholds
                                              (\x.
                                                   if x = p
                                                   then T
                                                   else d x)
                                              q [256]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal q") MP_TAC),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,234,233,232,235,255;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,234,233,232,256;
                                            (q IN cl /\ ~(q = ~~ p)) /\
                                            pholds d q
                                            ==> q IN cl /\
                                                pholds
                                                (\x.
                                                     if x = p
                                                     then T
                                                     else d x)
                                                q [257]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,231;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE]),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,257;
                                          (?q.
                                               q IN cl DELETE ~~ p /\
                                               pholds d q)
                                          ==> (?p'.
                                                   p' IN cl /\
                                                   pholds
                                                   (\x.
                                                        if x = p
                                                        then T
                                                        else d x)
                                                   p') [258]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,230;
                                          (cl IN hyps /\
                                           ~~ p IN cl /\
                                           ~(p IN cl)
                                           ==> (?q.
                                                    q IN cl DELETE ~~ p /\
                                                    pholds d q))
                                          ==> (?p'.
                                                   p' IN cl /\
                                                   pholds
                                                   (\x.
                                                        if x = p
                                                        then T
                                                        else d x)
                                                   p') [259]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,258;
                                          (!cl.
                                               cl IN hyps /\
                                               ~~ p IN cl /\
                                               ~(p IN cl)
                                               ==> (?q.
                                                        q IN
                                                        cl DELETE ~~ p /\
                                                        pholds d q))
                                          ==> (?p'.
                                                   p' IN cl /\
                                                   pholds
                                                   (\x.
                                                        if x = p
                                                        then T
                                                        else d x)
                                                   p') [260]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "cl:form->bool")))),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,222,227,229,259;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!cl. cl IN hyps /\\ ~~p IN cl /\\ ~(p IN cl)\n             ==> (?q. q IN cl DELETE ~~p /\\ pholds d q)")),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,219,222,227,229,260;
                                        ~(~~ p IN cl)
                                        ==> (?p'.
                                                 p' IN cl /\
                                                 pholds
                                                 (\x.
                                                      if x = p
                                                      then T
                                                      else d x)
                                                 p') [261]
                                        proof
                                          assume ~(~~ p IN cl) [262];
                                          !q.
                                              q IN cl /\ pholds d q
                                              ==> q IN cl /\
                                                  pholds
                                                  (\x.
                                                       if x = p
                                                       then T
                                                       else d x)
                                                  q [263]
                                          proof
                                            let q be form;
                                            pholds d q
                                            ==> q IN cl
                                            ==> q IN cl /\
                                                pholds
                                                (\x.
                                                     if x = p
                                                     then T
                                                     else d x)
                                                q [264]
                                            proof
                                              assume pholds d q [265];
                                              assume q IN cl [266];
                                              literal q [267]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,266,265;
                                              q = p ==> atom q ==> T [268]
                                              proof
                                                assume q = p [269];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,266,265,269;
                                              ~(q = p)
                                              ==> atom q
                                              ==> d q [270]
                                              proof
                                                assume ~(q = p) [271];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,266,265,271;
                                              atom q
                                              ==> (if q = p
                                                   then T
                                                   else d q) [272]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,266,265,268,270;
                                              atom q
                                              ==> pholds
                                                  (\x.
                                                       if x = p
                                                       then T
                                                       else d x)
                                                  q [273]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,266,265,272;
                                              !r.
                                                  atom r
                                                  ==> pholds d (Not r)
                                                  ==> Not r IN cl
                                                  ==> pholds
                                                      (\x.
                                                           if x = p
                                                           then T
                                                           else 
                                                          d x)
                                                      (Not r) [274]
                                              proof
                                                let r be form;
                                                assume atom r [275];
                                                assume pholds d (Not r) [276];
                                                assume Not r IN cl [277];
                                                r = p ==> ~T [278]
                                                proof
                                                  assume r = p [279];
                                                  F [280]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_ATOM]),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,277,276,275,279;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,277,276,275,279,280;
                                                ~(r = p) ==> ~d r [281]
                                                proof
                                                  assume ~(r = p) [282];
                                                qed
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,277,276,275,282;
                                                ~(if r = p
                                                  then T
                                                  else d r) [283]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,277,276,275,278,281;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,277,276,275,283;
                                              (?q'.
                                                   atom q' /\
                                                   q = Not q')
                                              ==> pholds
                                                  (\x.
                                                       if x = p
                                                       then T
                                                       else d x)
                                                  q [284]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:form")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,266,265,274;
                                              atom q \/
                                              (?q'.
                                                   atom q' /\
                                                   q = Not q')
                                              ==> pholds
                                                  (\x.
                                                       if x = p
                                                       then T
                                                       else d x)
                                                  q [285]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,266,265,273,284;
                                              literal q
                                              ==> pholds
                                                  (\x.
                                                       if x = p
                                                       then T
                                                       else d x)
                                                  q [286]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal]),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,266,265,285;
                                              pholds
                                              (\x.
                                                   if x = p
                                                   then T
                                                   else d x)
                                              q [287]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal q") MP_TAC),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,266,265,267,286;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,266,265,287;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,264;
                                          !p'.
                                              p' IN cl /\ pholds d p'
                                              ==> p' IN cl /\
                                                  pholds
                                                  (\x.
                                                       if x = p
                                                       then T
                                                       else d x)
                                                  p' [288]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form")),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,263;
                                          (?p. p IN cl /\ pholds d p)
                                          ==> (?p'.
                                                   p' IN cl /\
                                                   pholds
                                                   (\x.
                                                        if x = p
                                                        then T
                                                        else d x)
                                                   p') [289]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,288;
                                          (cl IN
                                           {cl | cl IN hyps /\
                                                 ~(p IN cl) /\
                                                 ~(~~ p IN cl)}
                                           ==> (?p.
                                                    p IN cl /\
                                                    pholds d p))
                                          ==> (?p'.
                                                   p' IN cl /\
                                                   pholds
                                                   (\x.
                                                        if x = p
                                                        then T
                                                        else d x)
                                                   p') [290]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,289;
                                          (cl IN
                                           {cl | cl IN hyps /\
                                                 ~(p IN cl) /\
                                                 ~(~~ p IN cl)} \/
                                           cl IN
                                           {cl | ?cl1 cl2.
                                                     cl1 IN hyps /\
                                                     cl2 IN hyps /\
                                                     p IN cl1 /\
                                                     ~(~~ p IN cl1) /\
                                                     ~~ p IN cl2 /\
                                                     ~(p IN cl2) /\
                                                     cl =
                                                     resolve p cl1 cl2}
                                           ==> (?p.
                                                    p IN cl /\
                                                    pholds d p))
                                          ==> (?p'.
                                                   p' IN cl /\
                                                   pholds
                                                   (\x.
                                                        if x = p
                                                        then T
                                                        else d x)
                                                   p') [291]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "((a ==> c) ==> d) ==> (a \\/ b ==> c) ==> d"))),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,290;
                                          (cl IN
                                           {cl | cl IN hyps /\
                                                 ~(p IN cl) /\
                                                 ~(~~ p IN cl)} UNION
                                           {cl | ?cl1 cl2.
                                                     cl1 IN hyps /\
                                                     cl2 IN hyps /\
                                                     p IN cl1 /\
                                                     ~(~~ p IN cl1) /\
                                                     ~~ p IN cl2 /\
                                                     ~(p IN cl2) /\
                                                     cl =
                                                     resolve p cl1 cl2}
                                           ==> (?p.
                                                    p IN cl /\
                                                    pholds d p))
                                          ==> (?p'.
                                                   p' IN cl /\
                                                   pholds
                                                   (\x.
                                                        if x = p
                                                        then T
                                                        else d x)
                                                   p') [292]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION]),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,291;
                                          (cl IN hyps'
                                           ==> (?p.
                                                    p IN cl /\
                                                    pholds d p))
                                          ==> (?p'.
                                                   p' IN cl /\
                                                   pholds
                                                   (\x.
                                                        if x = p
                                                        then T
                                                        else d x)
                                                   p') [293]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,292;
                                          (!x.
                                               x IN hyps'
                                               ==> (?p.
                                                        p IN x /\
                                                        pholds d p))
                                          ==> (?p'.
                                                   p' IN cl /\
                                                   pholds
                                                   (\x.
                                                        if x = p
                                                        then T
                                                        else d x)
                                                   p') [294]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "cl:form->bool")))),9,13,18,136,135,134,133,132,131,130,217,216,215,214,219,222,227,262,293;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!x. x IN hyps' ==> (?p. p IN x /\\ pholds d p)")),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,219,222,227,262,294;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "~~p IN cl")),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,219,222,227,228,261;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p:form IN cl")),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,219,222,223,226;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,219,221;
                                  !x.
                                      x IN hyps
                                      ==> (?p'.
                                               p' IN x /\
                                               pholds
                                               (\x.
                                                    if x = p
                                                    then T
                                                    else d x)
                                               p') [295]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "cl:form->bool")),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,219,220;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x:form. if x = p then T else d(x)")),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,219,295;
                                ~(!cl.
                                      cl IN hyps /\
                                      ~~ p IN cl /\
                                      ~(p IN cl)
                                      ==> (?q.
                                               q IN cl DELETE ~~ p /\
                                               pholds d q))
                                ==> (?v.
                                         !x.
                                             x IN hyps
                                             ==> (?p.
                                                      p IN x /\
                                                      pholds v p)) [296]
                                proof
                                  assume ~(!cl.
                                               cl IN hyps /\
                                               ~~ p IN cl /\
                                               ~(p IN cl)
                                               ==> (?q.
                                                        q IN
                                                        cl DELETE ~~ p /\
                                                        pholds d q)) [297];
                                  !cl2.
                                      (!q.
                                           ~(q IN cl2 DELETE ~~ p /\
                                             pholds d q))
                                      ==> ~(p IN cl2)
                                      ==> ~~ p IN cl2
                                      ==> cl2 IN hyps
                                      ==> (?v.
                                               !x.
                                                   x IN hyps
                                                   ==> (?p.
                                                            p IN x /\
                                                            pholds v p)) [298]
                                  proof
                                    let cl2 be form->bool;
                                    assume !q.
                                               ~(q IN cl2 DELETE ~~ p /\
                                                 pholds d q) [299];
                                    assume ~(p IN cl2) [300];
                                    assume ~~ p IN cl2 [301];
                                    assume cl2 IN hyps [302];
                                    ?cl1' cl2'.
                                        cl1' IN hyps /\
                                        cl2' IN hyps /\
                                        p IN cl1' /\
                                        ~(~~ p IN cl1') /\
                                        ~~ p IN cl2' /\
                                        ~(p IN cl2') /\
                                        resolve p cl1 cl2 =
                                        resolve p cl1' cl2' [303]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,13,18,136,135,134,133,132,131,130,217,216,215,214,302,301,300,299;
                                    resolve p cl1 cl2 IN
                                    {cl | ?cl1 cl2.
                                              cl1 IN hyps /\
                                              cl2 IN hyps /\
                                              p IN cl1 /\
                                              ~(~~ p IN cl1) /\
                                              ~~ p IN cl2 /\
                                              ~(p IN cl2) /\
                                              cl = resolve p cl1 cl2} [304]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),9,13,18,136,135,134,133,132,131,130,217,216,215,214,302,301,300,299,303;
                                    ~(?p'.
                                          (p' IN cl1 DELETE p \/
                                           p' IN cl2 DELETE ~~ p) /\
                                          pholds d p') [305]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,13,18,136,135,134,133,132,131,130,217,216,215,214,302,301,300,299;
                                    ~(?p'.
                                          p' IN resolve p cl1 cl2 /\
                                          pholds d p') [306]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; IN_UNION]),9,13,18,136,135,134,133,132,131,130,217,216,215,214,302,301,300,299,305;
                                    resolve p cl1 cl2 IN
                                    {cl | ?cl1 cl2.
                                              cl1 IN hyps /\
                                              cl2 IN hyps /\
                                              p IN cl1 /\
                                              ~(~~ p IN cl1) /\
                                              ~~ p IN cl2 /\
                                              ~(p IN cl2) /\
                                              cl = resolve p cl1 cl2} /\
                                    ~(?p'.
                                          p' IN resolve p cl1 cl2 /\
                                          pholds d p') [307]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,136,135,134,133,132,131,130,217,216,215,214,302,301,300,299,304,306;
                                    ~(resolve p cl1 cl2 IN
                                      {cl | cl IN hyps /\
                                            ~(p IN cl) /\
                                            ~(~~ p IN cl)} \/
                                      resolve p cl1 cl2 IN
                                      {cl | ?cl1 cl2.
                                                cl1 IN hyps /\
                                                cl2 IN hyps /\
                                                p IN cl1 /\
                                                ~(~~ p IN cl1) /\
                                                ~~ p IN cl2 /\
                                                ~(p IN cl2) /\
                                                cl = resolve p cl1 cl2}
                                      ==> (?p'.
                                               p' IN resolve p cl1 cl2 /\
                                               pholds d p')) [308]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "b /\\ ~c ==> ~(a \\/ b ==> c)"))),9,13,18,136,135,134,133,132,131,130,217,216,215,214,302,301,300,299,307;
                                    (resolve p cl1 cl2 IN
                                     {cl | cl IN hyps /\
                                           ~(p IN cl) /\
                                           ~(~~ p IN cl)} UNION
                                     {cl | ?cl1 cl2.
                                               cl1 IN hyps /\
                                               cl2 IN hyps /\
                                               p IN cl1 /\
                                               ~(~~ p IN cl1) /\
                                               ~~ p IN cl2 /\
                                               ~(p IN cl2) /\
                                               cl = resolve p cl1 cl2}
                                     ==> (?p'.
                                              p' IN resolve p cl1 cl2 /\
                                              pholds d p'))
                                    ==> F [309]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION]),9,13,18,136,135,134,133,132,131,130,217,216,215,214,302,301,300,299,308;
                                    (resolve p cl1 cl2 IN hyps'
                                     ==> (?p'.
                                              p' IN resolve p cl1 cl2 /\
                                              pholds d p'))
                                    ==> F [310]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,136,135,134,133,132,131,130,217,216,215,214,302,301,300,299,309;
                                    ~(!x.
                                          x IN hyps'
                                          ==> (?p.
                                                   p IN x /\ pholds d p)) [311]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "resolve p cl1 cl2")))),9,13,18,136,135,134,133,132,131,130,217,216,215,214,302,301,300,299,310;
                                    (!x.
                                         x IN hyps'
                                         ==> (?p. p IN x /\ pholds d p))
                                    ==> (?v.
                                             !x.
                                                 x IN hyps
                                                 ==> (?p.
                                                          p IN x /\
                                                          pholds v p)) [312]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~a ==> a ==> b"))),9,13,18,136,135,134,133,132,131,130,217,216,215,214,302,301,300,299,311;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!x. x IN hyps' ==> (?p. p IN x /\\ pholds d p)")),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,302,301,300,299,312;
                                  (?cl.
                                       (cl IN hyps /\
                                        ~~ p IN cl /\
                                        ~(p IN cl)) /\
                                       (!q.
                                            ~(q IN cl DELETE ~~ p /\
                                              pholds d q)))
                                  ==> (?v.
                                           !x.
                                               x IN hyps
                                               ==> (?p.
                                                        p IN x /\
                                                        pholds v p)) [313]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "cl2:form->bool") STRIP_ASSUME_TAC)),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,298;
                                  (?cl.
                                       ~(cl IN hyps /\
                                         ~~ p IN cl /\
                                         ~(p IN cl)
                                         ==> (?q.
                                                  q IN cl DELETE ~~ p /\
                                                  pholds d q)))
                                  ==> (?v.
                                           !x.
                                               x IN hyps
                                               ==> (?p.
                                                        p IN x /\
                                                        pholds v p)) [314]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP; NOT_EXISTS_THM]),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,313;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_FORALL_THM]))),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,297,314;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term
     "!cl. cl IN hyps /\\ ~~p IN cl /\\ ~(p IN cl)\n         ==> ?q. q IN (cl DELETE ~~p) /\\ pholds d q")),9,13,18,136,135,134,133,132,131,130,138,217,216,215,214,218,296;
                              (?cl.
                                   (cl IN hyps /\
                                    p IN cl /\
                                    ~(~~ p IN cl)) /\
                                   (!q.
                                        ~(q IN cl DELETE p /\
                                          pholds d q)))
                              ==> (?v.
                                       !x.
                                           x IN hyps
                                           ==> (?p.
                                                    p IN x /\
                                                    pholds v p)) [315]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "cl1:form->bool") STRIP_ASSUME_TAC)),9,13,18,136,135,134,133,132,131,130,138,213;
                              (?cl.
                                   ~(cl IN hyps /\
                                     p IN cl /\
                                     ~(~~ p IN cl)
                                     ==> (?q.
                                              q IN cl DELETE p /\
                                              pholds d q)))
                              ==> (?v.
                                       !x.
                                           x IN hyps
                                           ==> (?p.
                                                    p IN x /\
                                                    pholds v p)) [316]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP; NOT_EXISTS_THM]),9,13,18,136,135,134,133,132,131,130,138,315;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_FORALL_THM]))),9,13,18,136,135,134,133,132,131,130,138,212,316;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term
     "!cl. cl IN hyps /\\ p IN cl /\\ ~(~~p IN cl)\n         ==> ?q. q IN (cl DELETE p) /\\ pholds d q")),9,13,18,136,135,134,133,132,131,130,138,139,211;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PHOLDS_INTERP]),9,13,18,136,135,134,133,132,131,130,137;
                        (!x. x IN hyps' ==> pholds d (interp x))
                        ==> (?v. !x. x IN hyps ==> pholds v (interp x)) [317]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [clause])),9,13,18,16,21,74,73,72,76,127,129;
                        (!x p.
                             p = interp x
                             ==> x IN hyps'
                             ==> pholds d (interp x))
                        ==> (?v.
                                 !x p.
                                     p = interp x
                                     ==> x IN hyps
                                     ==> pholds v (interp x)) [318]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL]),9,13,18,16,21,74,73,72,76,127,317;
                        (!x p.
                             p = interp x /\ x IN hyps'
                             ==> pholds d (interp x))
                        ==> (?v.
                                 !x p.
                                     p = interp x /\ x IN hyps
                                     ==> pholds v (interp x)) [319]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [IMP_CONJ]),9,13,18,16,21,74,73,72,76,127,318;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),9,13,18,16,21,74,73,72,76,127,319;
                      !v.
                          (!p x.
                               p = interp x /\ x IN hyps'
                               ==> pholds v (interp x))
                          ==> (?v.
                                   !p x.
                                       p = interp x /\ x IN hyps
                                       ==> pholds v (interp x)) [320]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "d:form->bool")),9,13,18,16,21,74,73,72,76,127,128;
                      psatisfiable (IMAGE interp hyps')
                      ==> psatisfiable (IMAGE interp hyps) [321]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [psatisfiable; IN_IMAGE; LEFT_IMP_EXISTS_THM]),9,13,18,16,21,74,73,72,76,127,320;
                      ~psatisfiable (IMAGE interp hyps)
                      ==> ~psatisfiable (IMAGE interp hyps') [322]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~a ==> ~b <=> b ==> a")]),9,13,18,16,21,74,73,72,76,127,321;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~psatisfiable (IMAGE interp hyps)")),9,13,18,16,15,21,74,73,72,76,127,322;
                    CARD (UNIONS hyps') < CARD (UNIONS hyps) /\
                    ((!cl. cl IN hyps' ==> clause cl)
                     ==> ~psatisfiable (IMAGE interp hyps')) [323]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,74,73,72,76,125,126;
                    (!cl. cl IN hyps' ==> clause cl) /\
                    CARD (UNIONS hyps') < CARD (UNIONS hyps) /\
                    ((!cl. cl IN hyps' ==> clause cl)
                     ==> ~psatisfiable (IMAGE interp hyps')) [324]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,74,73,72,76,95,323;
                    FINITE hyps' /\
                    (!cl. cl IN hyps' ==> clause cl) /\
                    CARD (UNIONS hyps') < CARD (UNIONS hyps) /\
                    ((!cl. cl IN hyps' ==> clause cl)
                     ==> ~psatisfiable (IMAGE interp hyps')) [325]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,74,73,72,76,94,324;
                    (presproof hyps' {} ==> presproof hyps {}) /\
                    FINITE hyps' /\
                    (!cl. cl IN hyps' ==> clause cl) /\
                    CARD (UNIONS hyps') < CARD (UNIONS hyps) /\
                    ((!cl. cl IN hyps' ==> clause cl)
                     ==> ~psatisfiable (IMAGE interp hyps')) [326]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,74,73,72,76,81,325;
                    (CARD (UNIONS hyps') < CARD (UNIONS hyps) /\
                     FINITE hyps' /\
                     (!cl. cl IN hyps' ==> clause cl) /\
                     ~psatisfiable (IMAGE interp hyps')
                     ==> presproof hyps' {})
                    ==> presproof hyps {} [327]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(e ==> f) /\\ b /\\ c /\\ a /\\ (c ==> d)\n    ==> (a /\\ b /\\ c /\\ d ==> e) ==> f"))),9,13,18,16,15,21,74,73,72,76,326;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "hyps':(form->bool)->bool")))),9,13,18,16,15,21,74,73,72,76,327;
                  (!hyps'.
                       CARD (UNIONS hyps') < CARD (UNIONS hyps) /\
                       FINITE hyps' /\
                       (!cl. cl IN hyps' ==> clause cl) /\
                       ~psatisfiable (IMAGE interp hyps')
                       ==> presproof hyps' {})
                  ==> presproof hyps {} [328]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "hyps' = {cl | cl IN hyps /\\ ~(p IN cl) /\\ ~(~~p IN cl)} UNION\n                      {cl | ?cl1 cl2. cl1 IN hyps /\\ cl2 IN hyps /\\\n                                      p IN cl1 /\\ ~(~~p IN cl1) /\\\n                                      ~~p IN cl2 /\\ ~(p IN cl2) /\\\n                                      (cl = resolve p cl1 cl2)}")),9,13,18,16,15,21,74,73,72,75;
                  (!hyps.
                       CARD (UNIONS hyps) < n /\
                       FINITE hyps /\
                       (!cl. cl IN hyps ==> clause cl) /\
                       ~psatisfiable (IMAGE interp hyps)
                       ==> presproof hyps {})
                  ==> presproof hyps {} [329] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "CARD (UNIONS hyps :form->bool) = n")
  ((o) SUBST1_TAC SYM)),9,13,18,17,16,15,21,74,73,72,328;
                  (!hyps m.
                       m = CARD (UNIONS hyps)
                       ==> CARD (UNIONS hyps) < n /\
                           FINITE hyps /\
                           (!cl. cl IN hyps ==> clause cl) /\
                           ~psatisfiable (IMAGE interp hyps)
                       ==> presproof hyps {})
                  ==> presproof hyps {} [330]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL]),9,13,18,17,16,15,21,74,73,72,329;
                  (!m hyps.
                       m = CARD (UNIONS hyps)
                       ==> CARD (UNIONS hyps) < n /\
                           FINITE hyps /\
                           (!cl. cl IN hyps ==> clause cl) /\
                           ~psatisfiable (IMAGE interp hyps)
                       ==> presproof hyps {})
                  ==> presproof hyps {} [331]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),9,13,18,17,16,15,21,74,73,72,330;
                  (!m hyps.
                       m = CARD (UNIONS hyps)
                       ==> m < n /\
                           FINITE hyps /\
                           (!cl. cl IN hyps ==> clause cl) /\
                           ~psatisfiable (IMAGE interp hyps)
                       ==> presproof hyps {})
                  ==> presproof hyps {} [332]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),9,13,18,17,16,15,21,74,73,72,331;
                  (!m hyps.
                       CARD (UNIONS hyps) = m
                       ==> m < n /\
                           FINITE hyps /\
                           (!cl. cl IN hyps ==> clause cl) /\
                           ~psatisfiable (IMAGE interp hyps)
                       ==> presproof hyps {})
                  ==> presproof hyps {} [333]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [EQ_SYM_EQ]),9,13,18,17,16,15,21,74,73,72,332;
                  (!m hyps.
                       m < n
                       ==> FINITE hyps /\
                           CARD (UNIONS hyps) = m /\
                           (!cl. cl IN hyps ==> clause cl) /\
                           ~psatisfiable (IMAGE interp hyps)
                       ==> presproof hyps {})
                  ==> presproof hyps {} [334]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT
     (parse_term
        "(a ==> b /\\ c /\\ d ==> e) <=>\n                         (c ==> a /\\ b /\\ d ==> e)")]),9,13,18,17,16,15,21,74,73,72,333;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_FORALL_THM]))),4,9,13,18,17,16,15,21,74,73,72,334;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?p. atom p /\\ p IN UNIONS hyps /\\ ~~p IN UNIONS hyps")
  (X_CHOOSE_THEN (parse_term "p:form") STRIP_ASSUME_TAC)),4,9,13,18,17,16,15,21,70,71;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(UNIONS hyps :form->bool)") ASSUME_TAC),4,9,13,18,17,16,15,19,20;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,9,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "hyps:(form->bool)->bool = {}")),4,9,10,12;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "{}:form->bool IN hyps")),4,6,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "hyps:(form->bool)->bool")),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !n hyps.
      FINITE hyps /\
      CARD (UNIONS hyps) = n /\
      (!cl. cl IN hyps ==> clause cl) /\
      ~psatisfiable (IMAGE interp hyps)
      ==> presproof hyps {} [335]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
  FINITE hyps /\
  (!cl. cl IN hyps ==> clause cl) /\
  ~psatisfiable (IMAGE interp hyps)
  ==> presproof hyps {} [336] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!n hyps. FINITE hyps /\\\n             (CARD(UNIONS hyps) = n) /\\\n             (!cl. cl IN hyps ==> clause cl) /\\\n             ~(psatisfiable (IMAGE interp hyps))\n             ==> presproof hyps {}")
  (fun th -> MESON_TAC [th])),335;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMAGE_CLAUSE]),336;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Via compactness etc., avoid the finiteness assumption for simplicity.     *)
(* ------------------------------------------------------------------------- *)

let PRESPROOF_REFUTATION_COMPLETE = Miz3_inline.prove
 (`(!cl. cl IN hyps ==> clause cl) /\
   ~(psatisfiable {interp cl | cl IN hyps})
   ==> presproof hyps {}`,
  ("@binding:Logic/resolution.ml:393:4:PRESPROOF_REFUTATION_COMPLETE:0", {miz|parameter hyps be (form->bool)->bool;
(forall cl. cl IN hyps ==> clause cl) /\
~psatisfiable {interp cl | cl IN hyps}
==> presproof hyps {}
proof
  assume (forall cl. cl IN hyps ==> clause cl) /\
  ~psatisfiable {interp cl | cl IN hyps} [hyp];
  forall cl. cl IN hyps ==> clause cl [part] by MESON_TAC, hyp;
  ~psatisfiable {interp cl | cl IN hyps} [part2] by MESON_TAC, hyp;
  exists t.
      FINITE t /\ t SUBSET {interp cl | cl IN hyps} /\ ~psatisfiable t [fact] by MATCH_MP UNPSATISFIABLE_FINITE_SUBSET, part2;
  now [sufficient3]
    let t be form->bool;
    assume FINITE t [hyp2];
    assume t SUBSET {interp cl | cl IN hyps} [hyp3];
    assume ~psatisfiable t [hyp4];
    thus exists hyps1. presproof hyps1 {} /\ hyps1 SUBSET hyps
    proof
      exists h. FINITE h /\ h SUBSET hyps /\ t SUBSET {interp cl | cl IN h} [first]
      proof
        FINITE t /\ t SUBSET IMAGE interp hyps [sufficient5] by ASM_REWRITE_TAC [GSYM IMAGE_CLAUSE], hyp2, hyp3;
        exists h. FINITE h /\ h SUBSET hyps /\ t SUBSET IMAGE interp h [sufficient4] by MATCH_MP_TAC FINITE_SUBSET_IMAGE_IMP, sufficient5;
      qed by REWRITE_TAC [IMAGE_CLAUSE], sufficient4;
      (exists h. FINITE h /\ h SUBSET hyps /\ t SUBSET {interp cl | cl IN h})
      ==> (exists hyps1. presproof hyps1 {} /\ hyps1 SUBSET hyps) [second]
      proof
        forall h.
            FINITE h /\ h SUBSET hyps /\ t SUBSET {interp cl | cl IN h}
            ==> presproof h {} [sufficient7]
        proof
          let h be (form->bool)->bool;
          assume FINITE h /\ h SUBSET hyps /\ t SUBSET {interp cl | cl IN h} [hyp5];
          FINITE h [part3] by MESON_TAC, hyp5;
          h SUBSET hyps [part4] by MESON_TAC, hyp5;
          t SUBSET {interp cl | cl IN h} [part5] by MESON_TAC, hyp5;
          (forall cl. cl IN h ==> clause cl) /\
          ~psatisfiable {interp cl | cl IN h} [sufficient9]
          proof
            thus forall cl. cl IN h ==> clause cl by ASM_MESON_TAC [SUBSET], part, part2, hyp2, hyp3, hyp4, part3, part4, part5;
            thus ~psatisfiable {interp cl | cl IN h}
            proof
              t SUBSET {interp cl | cl IN h}
              ==> ~psatisfiable t
              ==> ~psatisfiable {interp cl | cl IN h} [sufficient10] by REWRITE_TAC
                [PSATISFIABLE_MONO; TAUT `b ==> ~c ==> ~a <=> a /\ b ==> c`];
            qed by MAP_EVERY UNDISCH_TAC
              [`~(psatisfiable t)`;
              `t SUBSET {interp cl | cl IN h}`], part, part2, hyp2, hyp3, hyp4, part3, part4, part5, sufficient10;
          end;
          FINITE h /\
          (forall cl. cl IN h ==> clause cl) /\
          ~psatisfiable {interp cl | cl IN h} [sufficient8] by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, hyp4, part3, part4, part5, sufficient9;
        qed by MATCH_MP_TAC PRESPROOF_REFUTATION_COMPLETE_FINITE, sufficient8;
        forall h.
            FINITE h /\ h SUBSET hyps /\ t SUBSET {interp cl | cl IN h}
            ==> presproof h {} /\ h SUBSET hyps [sufficient6] by SIMP_TAC [], part, part2, hyp2, hyp3, hyp4, sufficient7;
      qed by MATCH_MP_TAC MONO_EXISTS, sufficient6;
    qed by SUBGOAL_THEN
      `?h. FINITE h /\ h SUBSET hyps /\ t SUBSET {interp cl | cl IN h}`
      MP_TAC, part, part2, hyp2, hyp3, hyp4, first, second;
  end;
  (exists t.
       FINITE t /\ t SUBSET {interp cl | cl IN hyps} /\ ~psatisfiable t)
  ==> (exists hyps1. presproof hyps1 {} /\ hyps1 SUBSET hyps) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `t:form->bool` STRIP_ASSUME_TAC), part, part2, sufficient3;
  exists hyps1. presproof hyps1 {} /\ hyps1 SUBSET hyps [sufficient] by MATCH_MP_TAC, sufficient2, fact;
qed by MATCH_MP_TAC PRESPROOF_MONO, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The key lifting lemma.                                                    *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("instance_of",(12,"right"));;

let instance_of = new_definition
  `cl1 instance_of cl2 <=> ?i. cl1 = IMAGE (formsubst i) cl2`;;

let FVS = new_definition
  `FVS(cl) = UNIONS {FV(p) | p IN cl}`;;

let NEGATIVE_FORMSUBST = Miz3_inline.prove
 (`!p. negative (formsubst i p) = negative p`,
  ("@binding:Logic/resolution.ml:425:4:NEGATIVE_FORMSUBST:0", {miz|parameter i be num->term;
forall p. negative (formsubst i p) <=> negative p
proof
  forall a0 a1.
      ((exists q. formsubst i a0 = q --> False) <=>
       (exists q. a0 = q --> False)) /\
      ((exists q. formsubst i a1 = q --> False) <=>
       (exists q. a1 = q --> False))
      ==> (formsubst i a1 = False <=> a1 = False) [sufficient5]
  proof
    let a0 be form;
    now [sufficient6]
      let r be form;
      thus ((exists q. formsubst i a0 = q --> False) <=>
       (exists q. a0 = q --> False)) /\
      ((exists q. formsubst i r = q --> False) <=>
       (exists q. r = q --> False))
      ==> (formsubst i r = False <=> r = False)
      proof
        assume ((exists q. formsubst i a0 = q --> False) <=>
         (exists q. a0 = q --> False)) /\
        ((exists q. formsubst i r = q --> False) <=>
         (exists q. r = q --> False)) [hyp];
        (formsubst i False = False <=> False = False) /\
        (forall a0 a1. formsubst i (Atom a0 a1) = False <=> Atom a0 a1 = False) /\
        (forall a0 a1.
             (formsubst i a0 = False <=> a0 = False) /\
             (formsubst i a1 = False <=> a1 = False)
             ==> (formsubst i (a0 --> a1) = False <=> a0 --> a1 = False)) /\
        (forall a0 a1.
             (formsubst i a1 = False <=> a1 = False)
             ==> (formsubst i (!! a0 a1) = False <=> !! a0 a1 = False)) [sufficient8] by REWRITE_TAC [formsubst; LET_DEF; LET_END_DEF; form_DISTINCT];
        forall r. formsubst i r = False <=> r = False [sufficient7] by MATCH_MP_TAC form_INDUCTION, sufficient8;
      qed by SPEC_TAC (`r:form`, `r:form`), hyp, sufficient7;
    end;
  qed by X_GEN_TAC `r:form`, sufficient6;
  forall a0 a1.
      ((exists q. formsubst i a0 = q --> False) <=>
       (exists q. a0 = q --> False)) /\
      ((exists q. formsubst i a1 = q --> False) <=>
       (exists q. a1 = q --> False))
      ==> ((exists q. formsubst i a0 --> formsubst i a1 = q --> False) <=>
           (exists q. a0 --> a1 = q --> False)) [sufficient4] by SIMP_TAC [form_INJ; LEFT_EXISTS_AND_THM; GSYM EXISTS_REFL], sufficient5;
  (forall a0 a1.
       ((exists q. formsubst i a0 = q --> False) <=>
        (exists q. a0 = q --> False)) /\
       ((exists q. formsubst i a1 = q --> False) <=>
        (exists q. a1 = q --> False))
       ==> ((exists q. formsubst i a0 --> formsubst i a1 = q --> False) <=>
            (exists q. a0 --> a1 = q --> False))) /\
  (forall a0 a1.
       ((exists q. formsubst i a1 = q --> False) <=>
        (exists q. a1 = q --> False))
       ==> ~(exists q.
                 !!
                 (if exists y.
                         y IN FV (!! a0 a1) /\
                         a0 IN FVT (valmod (a0,V a0) i y)
                  then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
                  else a0)
                 (formsubst
                  (valmod
                   (a0,
                    V
                    (if exists y.
                            y IN FV (!! a0 a1) /\
                            a0 IN FVT (valmod (a0,V a0) i y)
                     then VARIANT
                          (FV (formsubst (valmod (a0,V a0) i) a1))
                     else a0))
                  i)
                 a1) =
                 q --> False)) [sufficient3] by REWRITE_TAC [form_DISTINCT], sufficient4;
  (forall a0 a1.
       ((exists q. formsubst i a0 = q --> False) <=>
        (exists q. a0 = q --> False)) /\
       ((exists q. formsubst i a1 = q --> False) <=>
        (exists q. a1 = q --> False))
       ==> ((exists q. formsubst i a0 --> formsubst i a1 = q --> False) <=>
            (exists q. a0 --> a1 = q --> False))) /\
  (forall a0 a1.
       ((exists q. formsubst i a1 = q --> False) <=>
        (exists q. a1 = q --> False))
       ==> ~(exists q.
                 (let v' = valmod (a0,V a0) i in
                  let z =
                      (if exists y.
                              y IN FV (!! a0 a1) /\ a0 IN FVT (v' y)
                       then VARIANT (FV (formsubst v' a1))
                       else a0) in
                  !! z (formsubst (valmod (a0,V z) i) a1)) =
                 q --> False)) [sufficient2] by CONV_TAC (TOP_DEPTH_CONV let_CONV), sufficient3;
  (negative (formsubst i False) <=> negative False) /\
  (forall a0 a1.
       negative (formsubst i (Atom a0 a1)) <=> negative (Atom a0 a1)) /\
  (forall a0 a1.
       (negative (formsubst i a0) <=> negative a0) /\
       (negative (formsubst i a1) <=> negative a1)
       ==> (negative (formsubst i (a0 --> a1)) <=> negative (a0 --> a1))) /\
  (forall a0 a1.
       (negative (formsubst i a1) <=> negative a1)
       ==> (negative (formsubst i (!! a0 a1)) <=> negative (!! a0 a1))) [sufficient] by REWRITE_TAC [negative; form_DISTINCT; Not_DEF; formsubst], sufficient2;
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let FORMSUBST_NEGATE = Miz3_inline.prove
 (`!p i. formsubst i (~~p) = ~~(formsubst i p)`,
  ("@binding:Logic/resolution.ml:435:4:FORMSUBST_NEGATE:0", {miz|forall p i. formsubst i (~~ p) = ~~ (formsubst i p)
proof
  let p be form;
  let i be num->term;
  formsubst i (if negative p then @q. Not q = p else Not p) =
  (if negative p then @q. Not q = formsubst i p else Not (formsubst i p)) [sufficient]
  proof
    cases;
    suppose negative p [case_hyp];
      formsubst i (@q. Not q = p) =
      (if true then @q. Not q = formsubst i p else Not (formsubst i p)) [reduced]
      proof
        formsubst i (@q. q --> False = p) = (@q. q --> False = formsubst i p) [sufficient2]
        proof
          now [sufficient3]
            let q be form;
            thus formsubst i (@q'. q' --> False = Not q) =
            (@q'. q' --> False = formsubst i (Not q)) by REWRITE_TAC [Not_DEF; form_INJ; formsubst];
          end;
        qed by FIRST_ASSUM
          ((o) (X_CHOOSE_THEN `q:form` SUBST1_TAC)
             (GEN_REWRITE_RULE I [negative])), case_hyp, sufficient3;
      qed by REWRITE_TAC [Not_DEF; formsubst], sufficient2;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~negative p [case_hyp2];
    qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [Not_DEF; formsubst]), case_hyp2;
  end;
qed by REWRITE_TAC [negate; NEGATIVE_FORMSUBST], sufficient;
|miz}));;

let FORMSUBST_ATOM = Miz3_inline.prove
 (`!p i. atom (formsubst i p) = atom p`,
  ("@binding:Logic/resolution.ml:443:4:FORMSUBST_ATOM:0", {miz|forall p i. atom (formsubst i p) <=> atom p
proof
  (forall i. atom (formsubst i False) <=> atom False) /\
  (forall a0 a1 i. atom (formsubst i (Atom a0 a1)) <=> atom (Atom a0 a1)) /\
  (forall a0 a1.
       (forall i. atom (formsubst i a0) <=> atom a0) /\
       (forall i. atom (formsubst i a1) <=> atom a1)
       ==> (forall i.
                atom (formsubst i (a0 --> a1)) <=> atom (a0 --> a1))) /\
  (forall a0 a1.
       (forall i. atom (formsubst i a1) <=> atom a1)
       ==> (forall i. atom (formsubst i (!! a0 a1)) <=> atom (!! a0 a1))) [sufficient] by REWRITE_TAC [formsubst; atom; LET_DEF; LET_END_DEF];
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let FORMSUBST_NOT = Miz3_inline.prove
 (`!i p. formsubst i (Not p) = Not(formsubst i p)`,
  ("@binding:Logic/resolution.ml:448:4:FORMSUBST_NOT:0", {miz|forall i p. formsubst i (Not p) = Not (formsubst i p) by REWRITE_TAC [Not_DEF; formsubst];
|miz}));;

let NOT_NOT_ATOM = Miz3_inline.prove
 (`!p. ~atom(Not p)`,
  ("@binding:Logic/resolution.ml:452:4:NOT_NOT_ATOM:0", {miz|forall p. ~atom (Not p) by REWRITE_TAC [Not_DEF; atom; form_INJ];
|miz}));;

let FORMSUBST_LITERAL = Miz3_inline.prove
 (`!p i. literal (formsubst i p) = literal p`,
  ("@binding:Logic/resolution.ml:456:4:FORMSUBST_LITERAL:0", {miz|forall p i. literal (formsubst i p) <=> literal p
proof
  now [sufficient5]
    let s r be form;
    thus (forall i.
         atom (formsubst i s) \/
         (exists q. atom q /\ formsubst i s = q --> False) <=>
         atom s \/ (exists q. atom q /\ s = q --> False)) /\
    (forall i.
         atom (formsubst i r) \/
         (exists q. atom q /\ formsubst i r = q --> False) <=>
         atom r \/ (exists q. atom q /\ r = q --> False))
    ==> (forall i.
             (exists q.
                  atom q /\ formsubst i s --> formsubst i r = q --> False) <=>
             (exists q. atom q /\ s --> r = q --> False))
    proof
      assume (forall i.
           atom (formsubst i s) \/
           (exists q. atom q /\ formsubst i s = q --> False) <=>
           atom s \/ (exists q. atom q /\ s = q --> False)) /\
      (forall i.
           atom (formsubst i r) \/
           (exists q. atom q /\ formsubst i r = q --> False) <=>
           atom r \/ (exists q. atom q /\ r = q --> False)) [hyp];
      (forall i.
           (exists q.
                atom q /\ formsubst i s --> formsubst i False = q --> False) <=>
           (exists q. atom q /\ s --> False = q --> False)) /\
      (forall a0 a1 i.
           (exists q.
                atom q /\
                formsubst i s --> formsubst i (Atom a0 a1) = q --> False) <=>
           (exists q. atom q /\ s --> Atom a0 a1 = q --> False)) /\
      (forall a0 a1.
           (forall i.
                (exists q.
                     atom q /\ formsubst i s --> formsubst i a0 = q --> False) <=>
                (exists q. atom q /\ s --> a0 = q --> False)) /\
           (forall i.
                (exists q.
                     atom q /\ formsubst i s --> formsubst i a1 = q --> False) <=>
                (exists q. atom q /\ s --> a1 = q --> False))
           ==> (forall i.
                    (exists q.
                         atom q /\
                         formsubst i s --> formsubst i (a0 --> a1) =
                         q --> False) <=>
                    (exists q. atom q /\ s --> a0 --> a1 = q --> False))) /\
      (forall a0 a1.
           (forall i.
                (exists q.
                     atom q /\ formsubst i s --> formsubst i a1 = q --> False) <=>
                (exists q. atom q /\ s --> a1 = q --> False))
           ==> (forall i.
                    (exists q.
                         atom q /\
                         formsubst i s --> formsubst i (!! a0 a1) =
                         q --> False) <=>
                    (exists q. atom q /\ s --> !! a0 a1 = q --> False))) [sufficient7] by (REWRITE_TAC [formsubst; LET_DEF; LET_END_DEF; form_DISTINCT; form_INJ] THEN MESON_TAC [FORMSUBST_NOT; FORMSUBST_ATOM]), hyp;
      forall r i.
          (exists q. atom q /\ formsubst i s --> formsubst i r = q --> False) <=>
          (exists q. atom q /\ s --> r = q --> False) [sufficient6] by MATCH_MP_TAC form_INDUCTION, sufficient7;
    qed by SPEC_TAC (`r:form`, `r:form`), hyp, sufficient6;
  end;
  forall a0 a1.
      (forall i.
           atom (formsubst i a0) \/
           (exists q. atom q /\ formsubst i a0 = q --> False) <=>
           atom a0 \/ (exists q. atom q /\ a0 = q --> False)) /\
      (forall i.
           atom (formsubst i a1) \/
           (exists q. atom q /\ formsubst i a1 = q --> False) <=>
           atom a1 \/ (exists q. atom q /\ a1 = q --> False))
      ==> (forall i.
               (exists q.
                    atom q /\
                    formsubst i a0 --> formsubst i a1 = q --> False) <=>
               (exists q. atom q /\ a0 --> a1 = q --> False)) [sufficient4] by MAP_EVERY X_GEN_TAC [`s:form`; `r:form`], sufficient5;
  (forall a0 a1 i.
       literal (Atom a0 (MAP (termsubst i) a1)) <=> literal (Atom a0 a1)) /\
  (forall a0 a1.
       (forall i. literal (formsubst i a0) <=> literal a0) /\
       (forall i. literal (formsubst i a1) <=> literal a1)
       ==> (forall i.
                literal (formsubst i a0 --> formsubst i a1) <=>
                literal (a0 --> a1))) /\
  (forall a0 a1.
       (forall i. literal (formsubst i a1) <=> literal a1)
       ==> (forall i.
                literal
                (!!
                 (if exists y.
                         y IN FV (!! a0 a1) /\
                         a0 IN FVT (valmod (a0,V a0) i y)
                  then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
                  else a0)
                (formsubst
                 (valmod
                  (a0,
                   V
                   (if exists y.
                           y IN FV (!! a0 a1) /\
                           a0 IN FVT (valmod (a0,V a0) i y)
                    then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
                    else a0))
                 i)
                a1)) <=>
                literal (!! a0 a1))) [sufficient3] by REWRITE_TAC [literal; form_DISTINCT; atom; Not_DEF], sufficient4;
  (forall a0 a1 i.
       literal (Atom a0 (MAP (termsubst i) a1)) <=> literal (Atom a0 a1)) /\
  (forall a0 a1.
       (forall i. literal (formsubst i a0) <=> literal a0) /\
       (forall i. literal (formsubst i a1) <=> literal a1)
       ==> (forall i.
                literal (formsubst i a0 --> formsubst i a1) <=>
                literal (a0 --> a1))) /\
  (forall a0 a1.
       (forall i. literal (formsubst i a1) <=> literal a1)
       ==> (forall i.
                literal
                (let v' = valmod (a0,V a0) i in
                 let z =
                     (if exists y. y IN FV (!! a0 a1) /\ a0 IN FVT (v' y)
                      then VARIANT (FV (formsubst v' a1))
                      else a0) in
                 !! z (formsubst (valmod (a0,V z) i) a1)) <=>
                literal (!! a0 a1))) [sufficient2] by CONV_TAC (TOP_DEPTH_CONV let_CONV), sufficient3;
  (forall i. literal (formsubst i False) <=> literal False) /\
  (forall a0 a1 i.
       literal (formsubst i (Atom a0 a1)) <=> literal (Atom a0 a1)) /\
  (forall a0 a1.
       (forall i. literal (formsubst i a0) <=> literal a0) /\
       (forall i. literal (formsubst i a1) <=> literal a1)
       ==> (forall i.
                literal (formsubst i (a0 --> a1)) <=> literal (a0 --> a1))) /\
  (forall a0 a1.
       (forall i. literal (formsubst i a1) <=> literal a1)
       ==> (forall i.
                literal (formsubst i (!! a0 a1)) <=> literal (!! a0 a1))) [sufficient] by REWRITE_TAC [formsubst], sufficient2;
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let QFREE_NOT = Miz3_inline.prove
 (`!p. qfree(Not p) = qfree p`,
  ("@binding:Logic/resolution.ml:467:4:QFREE_NOT:0", {miz|forall p. qfree (Not p) <=> qfree p by REWRITE_TAC [Not_DEF; qfree];
|miz}));;

let QFREE_ATOM = Miz3_inline.prove
 (`!p. atom p ==> qfree p`,
  ("@binding:Logic/resolution.ml:471:4:QFREE_ATOM:0", {miz|forall p. atom p ==> qfree p
proof
  (atom False ==> qfree False) /\
  (forall a0 a1. atom (Atom a0 a1) ==> qfree (Atom a0 a1)) /\
  (forall a0 a1.
       (atom a0 ==> qfree a0) /\ (atom a1 ==> qfree a1)
       ==> atom (a0 --> a1)
       ==> qfree (a0 --> a1)) /\
  (forall a0 a1.
       (atom a1 ==> qfree a1) ==> atom (!! a0 a1) ==> qfree (!! a0 a1)) [sufficient] by REWRITE_TAC [atom; qfree];
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let QFREE_LITERAL = Miz3_inline.prove
 (`!p. literal p ==> qfree p`,
  ("@binding:Logic/resolution.ml:475:4:QFREE_LITERAL:0", {miz|!(p:form).
    (literal:form->bool) (p:form) ==> (qfree:form->bool) (p:form) [1]
proof
  !(p:form).
      (atom:form->bool) (p:form) \/
      (?(q:form).
           (atom:form->bool) (q:form) /\
           (p:form) = (Not:form->form) (q:form))
      ==> (qfree:form->bool) (p:form) [2]
    by MESON_TAC [QFREE_ATOM; QFREE_NOT];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [literal]),2;
|miz}));;

let QFREE_NEGATE = Miz3_inline.prove
 (`!p. qfree(~~p) = qfree p`,
  ("@binding:Logic/resolution.ml:479:4:QFREE_NEGATE:0", {miz|forall p. qfree (~~ p) <=> qfree p
proof
  let p be form;
  qfree (if negative p then @q. Not q = p else Not p) <=> qfree p [sufficient]
  proof
    cases;
    suppose negative p [case_hyp];
      qfree (@q. Not q = p) <=> qfree p [reduced]
      proof
        now [sufficient2]
          let q be form;
          thus qfree (@q'. Not q' = Not q) <=> qfree (Not q) by REWRITE_TAC [QFREE_NOT; Not_DEF; form_INJ];
        end;
      qed by FIRST_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (GEN_REWRITE_RULE I [negative])), case_hyp, sufficient2;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~negative p [case_hyp2];
    qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [QFREE_NOT]), case_hyp2;
  end;
qed by REWRITE_TAC [negate], sufficient;
|miz}));;

let LIFTING_LEMMA = Miz3_inline.prove
 (`!A B A' B' C' p.
        clause A /\ clause B /\ (FVS(A) INTER FVS(B) = {}) /\
        A' instance_of A /\ B' instance_of B /\
        p IN A' /\ ~~p IN B' /\ (C' = resolve p A' B')
        ==> ?A1 B1. A1 SUBSET A /\ B1 SUBSET B /\ ~(A1 = {}) /\ ~(B1 = {}) /\
                    (?i. Unifies i (A1 UNION {~~l | l IN B1})) /\
                    !j. ismgu (A1 UNION {~~l | l IN B1}) j
                        ==> C' instance_of (IMAGE (formsubst j)
                                           ((A DIFF A1) UNION (B DIFF B1)))`,
  ("@binding:Logic/resolution.ml:486:4:LIFTING_LEMMA:0", {miz|!A B A' B' C' p. (clause A /\
clause B /\
FVS A INTER FVS B = {} /\
A' instance_of A /\
B' instance_of B /\
p IN A' /\
~~ p IN B' /\
C' = resolve p A' B'
==> (exists A1 B1.
         A1 SUBSET A /\
         B1 SUBSET B /\
         ~(A1 = {}) /\
         ~(B1 = {}) /\
         (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
         (forall j.
              ismgu (A1 UNION {~~ l | l IN B1}) j
              ==> C' instance_of
                  IMAGE (formsubst j) (A DIFF A1 UNION B DIFF B1))))
proof
  forall A B A' B' C' p.
      (FINITE A /\ (forall p. p IN A ==> literal p)) /\
      (FINITE B /\ (forall p. p IN B ==> literal p)) /\
      FVS A INTER FVS B = {} /\
      A' instance_of A /\
      B' instance_of B /\
      p IN A' /\
      ~~ p IN B' /\
      C' = resolve p A' B'
      ==> (exists A1 B1.
               A1 SUBSET A /\
               B1 SUBSET B /\
               ~(A1 = {}) /\
               ~(B1 = {}) /\
               (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
               (forall j.
                    ismgu (A1 UNION {~~ l | l IN B1}) j
                    ==> C' instance_of
                        IMAGE (formsubst j) (A DIFF A1 UNION B DIFF B1))) [sufficient]
  proof
    let A B A' B' C' be form->bool;
    let p be form;
    assume (FINITE A /\ (forall p. p IN A ==> literal p)) /\
    (FINITE B /\ (forall p. p IN B ==> literal p)) /\
    FVS A INTER FVS B = {} /\
    A' instance_of A /\
    B' instance_of B /\
    p IN A' /\
    ~~ p IN B' /\
    C' = resolve p A' B' [hyp];
    exists i. A' = IMAGE (formsubst i) A /\ B' = IMAGE (formsubst i) B [first]
    proof
      now [sufficient4]
        let ia be num->term;
        thus exists i.
            IMAGE (formsubst ia) A = IMAGE (formsubst i) A /\
            B' = IMAGE (formsubst i) B
        proof
          now [sufficient7]
            let ib be num->term;
            thus exists i.
                IMAGE (formsubst ia) A = IMAGE (formsubst i) A /\
                IMAGE (formsubst ib) B = IMAGE (formsubst i) B
            proof
              take \x. if x IN FVS A then ia x else ib x;
              (forall x.
                   (exists x'. x = formsubst ia x' /\ x' IN A) <=>
                   (exists x'.
                        x = formsubst (\x. if x IN FVS A then ia x else ib x) x' /\
                        x' IN A)) /\
              (forall x.
                   (exists x'. x = formsubst ib x' /\ x' IN B) <=>
                   (exists x'.
                        x = formsubst (\x. if x IN FVS A then ia x else ib x) x' /\
                        x' IN B)) [sufficient8]
              proof
                thus forall x.
                    (exists x'. x = formsubst ia x' /\ x' IN A) <=>
                    (exists x'.
                         x = formsubst (\x. if x IN FVS A then ia x else ib x) x' /\
                         x' IN A)
                proof
                  now [sufficient20]
                    let r be form;
                    thus (exists x'. r = formsubst ia x' /\ x' IN A) <=>
                    (exists x'.
                         r = formsubst (\x. if x IN FVS A then ia x else ib x) x' /\
                         x' IN A)
                    proof
                      now [sufficient23]
                        let q be form;
                        thus r = formsubst ia q /\ q IN A <=>
                        r = formsubst (\x. if x IN FVS A then ia x else ib x) q /\ q IN A
                        proof
                          q IN A
                          ==> (r = formsubst ia q <=>
                               r = formsubst (\x. if x IN FVS A then ia x else ib x) q) [sufficient24]
                          proof
                            assume q IN A [hyp4];
                            forall x.
                                x IN FV q ==> ia x = (\x. if x IN FVS A then ia x else ib x) x [sufficient26]
                            proof
                              let x be num;
                              assume x IN FV q [hyp5];
                              x IN FVS A [sufficient28] by (REWRITE_TAC [FVS; IN_UNIONS; IN_ELIM_THM] THEN ASM_MESON_TAC []), hyp, hyp4, hyp5;
                              ia x = (if x IN FVS A then ia x else ib x) [sufficient27] by SUBGOAL_THEN `x IN FVS(A)` (fun th -> REWRITE_TAC [th]), hyp, hyp4, hyp5, sufficient28;
                            qed by REWRITE_TAC [], sufficient27;
                            formsubst ia q = formsubst (\x. if x IN FVS A then ia x else ib x) q [sufficient25] by MATCH_MP_TAC FORMSUBST_VALUATION, sufficient26;
                          qed by AP_TERM_TAC, sufficient25;
                        qed by MATCH_MP_TAC
                          (TAUT `(b ==> (a <=> a')) ==> (a /\ b <=> a' /\ b)`), sufficient24;
                      end;
                      forall x.
                          r = formsubst ia x /\ x IN A <=>
                          r = formsubst (\x. if x IN FVS A then ia x else ib x) x /\ x IN A [sufficient22] by X_GEN_TAC `q:form`, hyp, sufficient23;
                      (\x'. r = formsubst ia x' /\ x' IN A) =
                      (\x'.
                           r = formsubst (\x. if x IN FVS A then ia x else ib x) x' /\
                           x' IN A) [sufficient21] by REWRITE_TAC [FUN_EQ_THM], sufficient22;
                    qed by AP_TERM_TAC, sufficient21;
                  end;
                qed by X_GEN_TAC `r:form`, hyp, sufficient20;
                thus forall x.
                    (exists x'. x = formsubst ib x' /\ x' IN B) <=>
                    (exists x'.
                         x = formsubst (\x. if x IN FVS A then ia x else ib x) x' /\
                         x' IN B)
                proof
                  now [sufficient9]
                    let r be form;
                    thus (exists x'. r = formsubst ib x' /\ x' IN B) <=>
                    (exists x'.
                         r = formsubst (\x. if x IN FVS A then ia x else ib x) x' /\
                         x' IN B)
                    proof
                      now [sufficient12]
                        let q be form;
                        thus r = formsubst ib q /\ q IN B <=>
                        r = formsubst (\x. if x IN FVS A then ia x else ib x) q /\ q IN B
                        proof
                          q IN B
                          ==> (r = formsubst ib q <=>
                               r = formsubst (\x. if x IN FVS A then ia x else ib x) q) [sufficient13]
                          proof
                            assume q IN B [hyp2];
                            forall x.
                                x IN FV q ==> ib x = (\x. if x IN FVS A then ia x else ib x) x [sufficient15]
                            proof
                              let x be num;
                              assume x IN FV q [hyp3];
                              (forall x. ~(x IN FVS A /\ x IN FVS B)) ==> ~(x IN FVS A) [sufficient19] by (REWRITE_TAC [FVS; IN_UNIONS; IN_ELIM_THM] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3;
                              FVS A INTER FVS B = {} ==> ~(x IN FVS A) [sufficient18] by REWRITE_TAC [EXTENSION; IN_INTER; NOT_IN_EMPTY], sufficient19;
                              ~(x IN FVS A) [sufficient17] by MATCH_MP_TAC, sufficient18, hyp;
                              ib x = (if x IN FVS A then ia x else ib x) [sufficient16] by SUBGOAL_THEN `~(x IN FVS(A))` (fun th -> REWRITE_TAC [th]), hyp, hyp2, hyp3, sufficient17;
                            qed by REWRITE_TAC [], sufficient16;
                            formsubst ib q = formsubst (\x. if x IN FVS A then ia x else ib x) q [sufficient14] by MATCH_MP_TAC FORMSUBST_VALUATION, sufficient15;
                          qed by AP_TERM_TAC, sufficient14;
                        qed by MATCH_MP_TAC
                          (TAUT `(b ==> (a <=> a')) ==> (a /\ b <=> a' /\ b)`), sufficient13;
                      end;
                      forall x.
                          r = formsubst ib x /\ x IN B <=>
                          r = formsubst (\x. if x IN FVS A then ia x else ib x) x /\ x IN B [sufficient11] by X_GEN_TAC `q:form`, hyp, sufficient12;
                      (\x'. r = formsubst ib x' /\ x' IN B) =
                      (\x'.
                           r = formsubst (\x. if x IN FVS A then ia x else ib x) x' /\
                           x' IN B) [sufficient10] by REWRITE_TAC [FUN_EQ_THM], sufficient11;
                    qed by AP_TERM_TAC, sufficient10;
                  end;
                qed by X_GEN_TAC `r:form`, hyp, sufficient9;
              end;
            qed by REWRITE_TAC [EXTENSION; IN_IMAGE], sufficient8;
          end;
          (exists i. B' = IMAGE (formsubst i) B)
          ==> (exists i.
                   IMAGE (formsubst ia) A = IMAGE (formsubst i) A /\
                   B' = IMAGE (formsubst i) B) [sufficient6] by DISCH_THEN (X_CHOOSE_THEN `ib:num->term` SUBST1_TAC), hyp, sufficient7;
          B' instance_of B
          ==> (exists i.
                   IMAGE (formsubst ia) A = IMAGE (formsubst i) A /\
                   B' = IMAGE (formsubst i) B) [sufficient5] by REWRITE_TAC [instance_of], sufficient6;
        qed by MATCH_MP_TAC, sufficient5, hyp;
      end;
      (exists i. A' = IMAGE (formsubst i) A)
      ==> (exists i.
               A' = IMAGE (formsubst i) A /\ B' = IMAGE (formsubst i) B) [sufficient3] by DISCH_THEN (X_CHOOSE_THEN `ia:num->term` SUBST1_TAC), hyp, sufficient4;
      A' instance_of A
      ==> (exists i.
               A' = IMAGE (formsubst i) A /\ B' = IMAGE (formsubst i) B) [sufficient2] by REWRITE_TAC [instance_of], sufficient3;
    qed by MATCH_MP_TAC, sufficient2, hyp;
    now [second]
      let i be num->term;
      assume IMAGE (formsubst i) A = A' [hyp6];
      assume IMAGE (formsubst i) B = B' [hyp7];
      thus exists A1 B1.
          A1 SUBSET A /\
          B1 SUBSET B /\
          ~(A1 = {}) /\
          ~(B1 = {}) /\
          (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
          (forall j.
               ismgu (A1 UNION {~~ l | l IN B1}) j
               ==> C' instance_of
                   IMAGE (formsubst j) (A DIFF A1 UNION B DIFF B1))
      proof
        set A1 = {q | q IN A /\ formsubst i q = p} [definition];
        {q | q IN A /\ formsubst i q = p} = A1 [fold] by SYM, definition;
        set B1 = {r | r IN B /\ formsubst i r = ~~ p} [definition2];
        {r | r IN B /\ formsubst i r = ~~ p} = B1 [fold2] by SYM, definition2;
        Unifies i (A1 UNION {~~ l | l IN B1}) [fact]
        proof
          now [branch7]
            let p' q be form;
            assume p' IN A [hyp11];
            assume formsubst i p' = p [hyp12];
            assume q IN A [hyp13];
            assume formsubst i q = p [hyp14];
            thus formsubst i p' = formsubst i q by ASM_REWRITE_TAC [FORMSUBST_NEGATE], hyp, hyp6, hyp7, fold, fold2, hyp11, hyp12, hyp13, hyp14;
          end;
          now [branch8]
            let l p' q be form;
            assume p' IN A [hyp15];
            assume formsubst i p' = p [hyp16];
            assume l IN B [hyp17];
            assume formsubst i l = ~~ p [hyp18];
            assume q = ~~ l [hyp19];
            thus formsubst i p' = formsubst i q by (ASM_REWRITE_TAC [FORMSUBST_NEGATE] THEN ASM_MESON_TAC [NEGATE_NEGATE; FORMSUBST_LITERAL]), hyp, hyp6, hyp7, fold, fold2, hyp15, hyp16, hyp17, hyp18, hyp19;
          end;
          now [branch9]
            let l p' q be form;
            assume l IN B [hyp20];
            assume formsubst i l = ~~ p [hyp21];
            assume p' = ~~ l [hyp22];
            assume q IN A [hyp23];
            assume formsubst i q = p [hyp24];
            thus formsubst i p' = formsubst i q by (ASM_REWRITE_TAC [FORMSUBST_NEGATE] THEN ASM_MESON_TAC [NEGATE_NEGATE; FORMSUBST_LITERAL]), hyp, hyp6, hyp7, fold, fold2, hyp20, hyp21, hyp22, hyp23, hyp24;
          end;
          now [branch10]
            let l' l p' q be form;
            assume l IN B [hyp25];
            assume formsubst i l = ~~ p [hyp26];
            assume p' = ~~ l [hyp27];
            assume l' IN B [hyp28];
            assume formsubst i l' = ~~ p [hyp29];
            assume q = ~~ l' [hyp30];
            thus formsubst i p' = formsubst i q by ASM_REWRITE_TAC [FORMSUBST_NEGATE], hyp, hyp6, hyp7, fold, fold2, hyp25, hyp26, hyp27, hyp28, hyp29, hyp30;
          end;
          forall p' q.
              (p' IN A /\ formsubst i p' = p \/
               (exists l. (l IN B /\ formsubst i l = ~~ p) /\ p' = ~~ l)) /\
              (q IN A /\ formsubst i q = p \/
               (exists l. (l IN B /\ formsubst i l = ~~ p) /\ q = ~~ l))
              ==> formsubst i p' = formsubst i q [sufficient51] by REPEAT STRIP_TAC, hyp, hyp6, hyp7, fold, fold2, branch7, branch8, branch9, branch10;
          Unifies i
          ({q | q IN A /\ formsubst i q = p} UNION
           {~~ l | l IN {r | r IN B /\ formsubst i r = ~~ p}}) [sufficient50] by REWRITE_TAC [Unifies_DEF; IN_UNION; IN_ELIM_THM], sufficient51;
        qed by MAP_EVERY EXPAND_TAC ["A1"; "B1"], hyp, hyp6, hyp7, fold, fold2, sufficient50;
        A1 SUBSET A [branch] by (EXPAND_TAC "A1" THEN SIMP_TAC [SUBSET; IN_ELIM_THM]), hyp, hyp6, hyp7, fold, fold2, fact;
        B1 SUBSET B [branch2] by (EXPAND_TAC "B1" THEN SIMP_TAC [SUBSET; IN_ELIM_THM]), hyp, hyp6, hyp7, fold, fold2, fact;
        ~(A1 = {}) [branch3]
        proof
          p IN IMAGE (formsubst i) A
          ==> ~(forall x. ~(x IN A /\ formsubst i x = p)) [sufficient34] by (REWRITE_TAC [IN_IMAGE] THEN MESON_TAC []), hyp, hyp6, hyp7, fold, fold2, fact;
          p IN A' ==> ~(forall x. ~(x IN A /\ formsubst i x = p)) [sufficient33] by EXPAND_TAC "A'", hyp, hyp6, hyp7, fold, fold2, fact, sufficient34;
          ~(forall x. ~(x IN A /\ formsubst i x = p)) [sufficient32] by MATCH_MP_TAC, sufficient33, hyp;
          ~({q | q IN A /\ formsubst i q = p} = {}) [sufficient31] by REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY], sufficient32;
        qed by EXPAND_TAC "A1", hyp, hyp6, hyp7, fold, fold2, fact, sufficient31;
        ~(B1 = {}) [branch4]
        proof
          ~~ p IN IMAGE (formsubst i) B
          ==> ~(forall x. ~(x IN B /\ formsubst i x = ~~ p)) [sufficient38] by (REWRITE_TAC [IN_IMAGE] THEN MESON_TAC []), hyp, hyp6, hyp7, fold, fold2, fact;
          ~~ p IN B' ==> ~(forall x. ~(x IN B /\ formsubst i x = ~~ p)) [sufficient37] by EXPAND_TAC "B'", hyp, hyp6, hyp7, fold, fold2, fact, sufficient38;
          ~(forall x. ~(x IN B /\ formsubst i x = ~~ p)) [sufficient36] by MATCH_MP_TAC, sufficient37, hyp;
          ~({r | r IN B /\ formsubst i r = ~~ p} = {}) [sufficient35] by REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY], sufficient36;
        qed by EXPAND_TAC "B1", hyp, hyp6, hyp7, fold, fold2, fact, sufficient35;
        exists i. Unifies i (A1 UNION {~~ l | l IN B1}) [branch5] by (EXISTS_TAC `i:num->term` THEN ASM_REWRITE_TAC []), hyp, hyp6, hyp7, fold, fold2, fact;
        A1 SUBSET A /\ B1 SUBSET B /\ ~(A1 = {}) /\ ~(B1 = {})
        ==> (forall j.
                 ismgu (A1 UNION {~~ l | l IN B1}) j
                 ==> C' instance_of
                     IMAGE (formsubst j) (A DIFF A1 UNION B DIFF B1)) [branch6]
        proof
          assume A1 SUBSET A /\ B1 SUBSET B /\ ~(A1 = {}) /\ ~(B1 = {}) [hyp8];
          let j be num->term;
          now [sufficient40]
            assume Unifies j (A1 UNION {~~ l | l IN B1}) [hyp9];
            thus (forall j'.
                 Unifies j' (A1 UNION {~~ l | l IN B1})
                 ==> (exists k.
                          forall p.
                              qfree p
                              ==> formsubst j' p = formsubst k (formsubst j p)))
            ==> C' instance_of IMAGE (formsubst j) (A DIFF A1 UNION B DIFF B1)
            proof
              now [sufficient43]
                let k be num->term;
                assume forall p. qfree p ==> formsubst k (formsubst j p) = formsubst i p [hyp10];
                thus resolve p A' B' instance_of
                IMAGE (formsubst j) (A DIFF A1 UNION B DIFF B1)
                proof
                  exists i.
                      resolve p A' B' =
                      IMAGE (formsubst i)
                      (IMAGE (formsubst j) (A DIFF A1 UNION B DIFF B1)) [sufficient44]
                  proof
                    take k;
                    IMAGE (formsubst i) A DELETE p = IMAGE (formsubst i) (A DIFF A1) [first2]
                    proof
                      IMAGE (formsubst i) A DELETE p =
                      IMAGE (formsubst i) (A DIFF {q | q IN A /\ formsubst i q = p}) [sufficient47] by (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_DELETE; IN_DIFF; IN_ELIM_THM] THEN MESON_TAC []), hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, hyp10;
                    qed by EXPAND_TAC "A1", hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, hyp10, sufficient47;
                    IMAGE (formsubst i) (A DIFF A1) UNION IMAGE (formsubst i) B DELETE ~~ p =
                    IMAGE (formsubst k o formsubst j) (A DIFF A1) UNION
                    IMAGE (formsubst k o formsubst j) (B DIFF B1) [second2]
                    proof
                      IMAGE (formsubst i) B DELETE ~~ p = IMAGE (formsubst i) (B DIFF B1) [first3]
                      proof
                        IMAGE (formsubst i) B DELETE ~~ p =
                        IMAGE (formsubst i) (B DIFF {r | r IN B /\ formsubst i r = ~~ p}) [sufficient48] by (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_DELETE; IN_DIFF; IN_ELIM_THM] THEN MESON_TAC []), hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, hyp10;
                      qed by EXPAND_TAC "B1", hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, hyp10, sufficient48;
                      IMAGE (formsubst i) (A DIFF A1) UNION IMAGE (formsubst i) (B DIFF B1) =
                      IMAGE (formsubst k o formsubst j) (A DIFF A1) UNION
                      IMAGE (formsubst k o formsubst j) (B DIFF B1) [second3]
                      proof
                        forall q.
                            q IN A DIFF A1 UNION B DIFF B1
                            ==> formsubst k (formsubst j q) = formsubst i q [first4] by (REWRITE_TAC [IN_UNION; IN_DIFF] THEN ASM_MESON_TAC [QFREE_LITERAL]), hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, hyp10;
                        (forall q.
                             q IN A DIFF A1 UNION B DIFF B1
                             ==> formsubst k (formsubst j q) = formsubst i q)
                        ==> IMAGE (formsubst i) (A DIFF A1 UNION B DIFF B1) =
                            IMAGE (formsubst k o formsubst j) (A DIFF A1 UNION B DIFF B1) [second4]
                        proof
                          set s = A DIFF A1 UNION B DIFF B1 [definition3];
                          A DIFF A1 UNION B DIFF B1 = s [fold3] by SYM, definition3;
                          (forall q. q IN s ==> formsubst k (formsubst j q) = formsubst i q)
                          ==> IMAGE (formsubst i) s = IMAGE (formsubst k o formsubst j) s [result] by (REWRITE_TAC [EXTENSION; IN_IMAGE; o_THM] THEN MESON_TAC []), hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, hyp10, fold3;
                        qed by SUBS, definition3, result;
                        IMAGE (formsubst i) (A DIFF A1 UNION B DIFF B1) =
                        IMAGE (formsubst k o formsubst j) (A DIFF A1 UNION B DIFF B1) [sufficient49] by SUBGOAL_THEN
                          `!q. q IN (A DIFF A1 UNION B DIFF B1)
                                            ==> (formsubst k (formsubst j q) = formsubst i q)`
                          MP_TAC, hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, hyp10, first4, second4;
                      qed by REWRITE_TAC [GSYM IMAGE_UNION], sufficient49;
                    qed by SUBGOAL_THEN
                      `IMAGE (formsubst i) B DELETE ~~p =
                                    IMAGE (formsubst i) (B DIFF B1)`
                      SUBST1_TAC, hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, hyp10, first3, second3;
                    IMAGE (formsubst i) A DELETE p UNION IMAGE (formsubst i) B DELETE ~~ p =
                    IMAGE (formsubst k o formsubst j) (A DIFF A1) UNION
                    IMAGE (formsubst k o formsubst j) (B DIFF B1) [sufficient46] by SUBGOAL_THEN
                      `IMAGE (formsubst i) A DELETE p =
                                    IMAGE (formsubst i) (A DIFF A1)`
                      SUBST1_TAC, hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, hyp10, first2, second2;
                    resolve p (IMAGE (formsubst i) A) (IMAGE (formsubst i) B) =
                    IMAGE (formsubst k) (IMAGE (formsubst j) (A DIFF A1 UNION B DIFF B1)) [sufficient45] by REWRITE_TAC [IMAGE_UNION; GSYM IMAGE_o; resolve], sufficient46;
                  qed by MAP_EVERY EXPAND_TAC ["A'"; "B'"], hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, hyp10, sufficient45;
                qed by ASM_REWRITE_TAC [instance_of], hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, hyp10, sufficient44;
              end;
              (exists k.
                   forall p. qfree p ==> formsubst i p = formsubst k (formsubst j p))
              ==> resolve p A' B' instance_of
                  IMAGE (formsubst j) (A DIFF A1 UNION B DIFF B1) [sufficient42] by DISCH_THEN (X_CHOOSE_THEN `k:num->term` ((o) ASSUME_TAC GSYM)), hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, sufficient43;
              (Unifies i (A1 UNION {~~ l | l IN B1})
               ==> (exists k.
                        forall p.
                            qfree p ==> formsubst i p = formsubst k (formsubst j p)))
              ==> C' instance_of IMAGE (formsubst j) (A DIFF A1 UNION B DIFF B1) [sufficient41] by ASM_REWRITE_TAC [], hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, sufficient42;
            qed by DISCH_THEN ((o) MP_TAC (SPEC `i:num->term`)), hyp, hyp6, hyp7, fold, fold2, fact, hyp8, hyp9, sufficient41;
          end;
          Unifies j (A1 UNION {~~ l | l IN B1}) /\
          (forall j'.
               Unifies j' (A1 UNION {~~ l | l IN B1})
               ==> (exists k.
                        forall p.
                            qfree p
                            ==> formsubst j' p = formsubst k (formsubst j p)))
          ==> C' instance_of IMAGE (formsubst j) (A DIFF A1 UNION B DIFF B1) [sufficient39] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, hyp6, hyp7, fold, fold2, fact, hyp8, sufficient40;
        qed by REWRITE_TAC [ISMGU], sufficient39;
        A1 SUBSET A /\
        B1 SUBSET B /\
        ~(A1 = {}) /\
        ~(B1 = {}) /\
        (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
        (A1 SUBSET A /\ B1 SUBSET B /\ ~(A1 = {}) /\ ~(B1 = {})
         ==> (forall j.
                  ismgu (A1 UNION {~~ l | l IN B1}) j
                  ==> C' instance_of
                      IMAGE (formsubst j) (A DIFF A1 UNION B DIFF B1))) [sufficient30] by REPEAT CONJ_TAC, hyp, hyp6, hyp7, fold, fold2, fact, branch, branch2, branch3, branch4, branch5, branch6;
        A1 SUBSET A /\
        B1 SUBSET B /\
        ~(A1 = {}) /\
        ~(B1 = {}) /\
        (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
        (forall j.
             ismgu (A1 UNION {~~ l | l IN B1}) j
             ==> C' instance_of IMAGE (formsubst j) (A DIFF A1 UNION B DIFF B1)) [sufficient29] by MATCH_MP_TAC
          (TAUT
             `a /\ b /\ c /\ d /\ e /\
                             (a /\ b /\ c /\ d ==> f)
                             ==> a /\ b /\ c /\ d /\ e /\ f`), sufficient30;
      qed by MAP_EVERY EXISTS_TAC [`A1:form->bool`; `B1:form->bool`], hyp, hyp6, hyp7, fold, fold2, sufficient29;
    end;
  qed by SUBGOAL_THEN
    `?i. (A' = IMAGE (formsubst i) A) /\
                      (B' = IMAGE (formsubst i) B)`
    (X_CHOOSE_THEN `i:num->term` ((o) STRIP_ASSUME_TAC GSYM)), hyp, first, second;
qed by REWRITE_TAC [clause], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Method for renaming away (we rely on nothing but the basic property).     *)
(* ------------------------------------------------------------------------- *)

let FVS_CLAUSE_FINITE = Miz3_inline.prove
 (`!cl. clause(cl) ==> FINITE(FVS cl)`,
  ("@binding:Logic/resolution.ml:574:4:FVS_CLAUSE_FINITE:0", {miz|forall cl. clause cl ==> FINITE (FVS cl)
proof
  forall cl.
      FINITE cl /\ (forall p. p IN cl ==> literal p)
      ==> FINITE (UNIONS {FV p | p IN cl}) [sufficient]
  proof
    let cl be form->bool;
    assume FINITE cl /\ (forall p. p IN cl ==> literal p) [hyp];
    FINITE {FV p | p IN cl} /\
    (forall t. t IN {FV p | p IN cl} ==> FINITE t) [sufficient2]
    proof
      thus FINITE {FV p | p IN cl}
      proof
        FINITE (IMAGE FV cl) [first] by ASM_SIMP_TAC [FINITE_IMAGE], hyp;
        FINITE (IMAGE FV cl) ==> FINITE {FV p | p IN cl} [second]
        proof
          IMAGE FV cl = {FV p | p IN cl} [sufficient4] by (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC []), hyp;
          FINITE (IMAGE FV cl) <=> FINITE {FV p | p IN cl} [sufficient3] by AP_TERM_TAC, sufficient4;
        qed by MATCH_MP_TAC EQ_IMP, sufficient3;
      qed by SUBGOAL_THEN `FINITE (IMAGE FV cl)` MP_TAC, hyp, first, second;
      thus forall t. t IN {FV p | p IN cl} ==> FINITE t by SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM; FV_FINITE];
    end;
  qed by MATCH_MP_TAC
    (MATCH_MP (TAUT `(a ==> (b <=> c)) ==> a /\ c ==> b`)
       (SPEC_ALL FINITE_FINITE_UNIONS)), sufficient2;
qed by REWRITE_TAC [clause; FVS], sufficient;
|miz}));;

let RENAME_AWAY = Miz3_inline.prove
 (`!cl s. FINITE(s) /\ clause(cl)
          ==> ?i. renaming(i) /\ (FVS(IMAGE (formsubst i) cl) INTER s = {})`,
  ("@binding:Logic/resolution.ml:587:4:RENAME_AWAY:0", {miz|!cl s.
    FINITE s /\ clause cl
    ==> (?i. renaming i /\ FVS (IMAGE (formsubst i) cl) INTER s = {}) [1]
proof
  !cl s.
      clause cl
      ==> FINITE s
      ==> (?i. renaming i /\ FVS (IMAGE (formsubst i) cl) INTER s = {}) [2]
  proof
    let cl be form->bool;
    let s be num->bool;
    assume clause cl [3];
    assume FINITE s [4];
    FINITE (s UNION FVS cl) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [FINITE_UNION; FVS_CLAUSE_FINITE]),4,3;
    !x s. (?n. !x. x IN s ==> x < n) ==> (?n. !x'. x' = x \/ x' IN s ==> x' < n) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC
  [ARITH_RULE (parse_term "(x < a ==> x < a + b + 1) /\\ b < a + b + 1")]),4,3;
    !x s. (?n. !x. x IN s ==> x < n) ==> (?n. !x'. x' IN x INSERT s ==> x' < n) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_INSERT]),4,3,6;
    (?n. !x. x IN {} ==> x < n) /\
    (!x s. (?n. !x. x IN s ==> x < n) ==> (?n. !x'. x' IN x INSERT s ==> x' < n)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_IN_EMPTY]),4,3,7;
    !s. FINITE s ==> (?n. !x. x IN s ==> x < n) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_INDUCT),4,3,8;
    FINITE (s UNION FVS cl) ==> (?n. !x. x IN s UNION FVS cl ==> x < n) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "s UNION FVS(cl)"), (parse_term "s:num->bool"))),4,3,9;
    ?n. !x. x IN s UNION FVS cl ==> x < n [11]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(s UNION FVS(cl))") MP_TAC),4,3,5,10;
    ?n. !x. x IN s \/ x IN FVS cl ==> x < n [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM IN_UNION]),4,3,11;
    !N.
    (!x. x IN s \/ x IN FVS cl ==> x < N)
    ==> (?i. renaming i /\ FVS (IMAGE (formsubst i) cl) INTER s = {}) [13]
    proof
      let N be num;
      assume !x. x IN s \/ x IN FVS cl ==> x < N [14];
      !x.
          termsubst
          (termsubst
           (\x.
                if x < N
                then V (x + N)
                else if x < 2 * N then V (x - N) else V x) o
           (\x.
                if x < N
                then V (x + N)
                else if x < 2 * N then V (x - N) else V x))
          x =
          x [15]
      proof
        let x be term;
        !x'.
            x' IN FVT x
            ==> (termsubst
                 (\x.
                      if x < N
                      then V (x + N)
                      else if x < 2 * N then V (x - N) else V x) o
                 (\x.
                      if x < N
                      then V (x + N)
                      else if x < 2 * N then V (x - N) else V x))
                x' =
                V x' [16]
        proof
          let x' be num;
          x' IN FVT x
          ==> (termsubst
               (\x.
                    if x < N
                    then V (x + N)
                    else if x < 2 * N then V (x - N) else V x) o
               (\x.
                    if x < N
                    then V (x + N)
                    else if x < 2 * N then V (x - N) else V x))
              x' =
              V x' [17]
          proof
            assume x' IN FVT x [18];
            x' + N < N ==> x' < N ==> V ((x' + N) + N) = V x' [19]
            proof
              assume x' + N < N [20];
              assume x' < N [21];
              x' + N < N /\ x' < N ==> (x' + N) + N = x' [22]
                from ARITH_TAC;
              (x' + N) + N = x' [23]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),21,20,22;
            qed by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),21,20,23;
            x' + N < 2 * N
            ==> ~(x' + N < N)
            ==> x' < N
            ==> V ((x' + N) - N) = V x' [24]
            proof
              assume x' + N < 2 * N [25];
              assume ~(x' + N < N) [26];
              assume x' < N [27];
              x' + N < 2 * N /\ ~(x' + N < N) /\ x' < N
              ==> (x' + N) - N = x' [28] from ARITH_TAC;
              (x' + N) - N = x' [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),27,26,25,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),27,26,25,29;
            ~(x' + N < 2 * N)
            ==> ~(x' + N < N)
            ==> x' < N
            ==> V (x' + N) = V x' [30]
            proof
              assume ~(x' + N < 2 * N) [31];
              assume ~(x' + N < N) [32];
              assume x' < N [33];
              ~(x' + N < 2 * N) /\ ~(x' + N < N) /\ x' < N
              ==> x' + N = x' [34] from ARITH_TAC;
              x' + N = x' [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),33,32,31,34;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),33,32,31,35;
            x' - N < N
            ==> x' < 2 * N
            ==> ~(x' < N)
            ==> V (x' - N + N) = V x' [36]
            proof
              assume x' - N < N [37];
              assume x' < 2 * N [38];
              assume ~(x' < N) [39];
              x' - N < N /\ x' < 2 * N /\ ~(x' < N) ==> x' - N + N = x' [40]
                from ARITH_TAC;
              x' - N + N = x' [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),39,38,37,40;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),39,38,37,41;
            x' - N < 2 * N
            ==> ~(x' - N < N)
            ==> x' < 2 * N
            ==> ~(x' < N)
            ==> V (x' - N - N) = V x' [42]
            proof
              assume x' - N < 2 * N [43];
              assume ~(x' - N < N) [44];
              assume x' < 2 * N [45];
              assume ~(x' < N) [46];
              x' - N < 2 * N /\
              ~(x' - N < N) /\
              x' < 2 * N /\
              ~(x' < N)
              ==> x' - N - N = x' [47] from ARITH_TAC;
              x' - N - N = x' [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),46,45,44,43,47;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),46,45,44,43,48;
            ~(x' - N < 2 * N)
            ==> ~(x' - N < N)
            ==> x' < 2 * N
            ==> ~(x' < N)
            ==> V (x' - N) = V x' [49]
            proof
              assume ~(x' - N < 2 * N) [50];
              assume ~(x' - N < N) [51];
              assume x' < 2 * N [52];
              assume ~(x' < N) [53];
              ~(x' - N < 2 * N) /\
              ~(x' - N < N) /\
              x' < 2 * N /\
              ~(x' < N)
              ==> x' - N = x' [54] from ARITH_TAC;
              x' - N = x' [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),53,52,51,50,54;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),53,52,51,50,55;
            x' < N
            ==> ~(x' < 2 * N)
            ==> ~(x' < N)
            ==> V (x' + N) = V x' [56]
            proof
              assume x' < N [57];
              assume ~(x' < 2 * N) [58];
              assume ~(x' < N) [59];
              x' < N /\ ~(x' < 2 * N) /\ ~(x' < N) ==> x' + N = x' [60]
                from ARITH_TAC;
              x' + N = x' [61]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),59,58,57,60;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),59,58,57,61;
            x' < 2 * N
            ==> ~(x' < N)
            ==> ~(x' < 2 * N)
            ==> ~(x' < N)
            ==> V (x' - N) = V x' [62]
            proof
              assume x' < 2 * N [63];
              assume ~(x' < N) [64];
              assume ~(x' < 2 * N) [65];
              assume ~(x' < N) [66];
              x' < 2 * N /\ ~(x' < N) /\ ~(x' < 2 * N) /\ ~(x' < N)
              ==> x' - N = x' [67] from ARITH_TAC;
              x' - N = x' [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),66,65,66,63,67;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),66,65,66,63,68;
            termsubst
            (\x.
                 if x < N
                 then V (x + N)
                 else if x < 2 * N then V (x - N) else V x)
            (if x' < N
             then V (x' + N)
             else if x' < 2 * N then V (x' - N) else V x') =
            V x' [69]
              by MIZ3_HOL_BRANCHES [] 8 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC [termsubst]))),19,24,30,36,42,49,56,62;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [termsubst; o_THM]),4,3,14,18,69;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,3,14,17;
        !x'.
            x' IN FVT x
            ==> (termsubst
                 (\x.
                      if x < N
                      then V (x + N)
                      else if x < 2 * N then V (x - N) else V x) o
                 (\x.
                      if x < N
                      then V (x + N)
                      else if x < 2 * N then V (x - N) else V x))
                x' =
                V x' [70]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_TAC),4,3,14,16;
        termsubst
        (termsubst
         (\x.
              if x < N
              then V (x + N)
              else if x < 2 * N then V (x - N) else V x) o
         (\x.
              if x < N
              then V (x + N)
              else if x < 2 * N then V (x - N) else V x))
        x =
        termsubst V x [71]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TERMSUBST_VALUATION),4,3,14,70;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM TERMSUBST_TRIV]),4,3,14,71;
      !x.
          termsubst
          (\x.
               if x < N
               then V (x + N)
               else if x < 2 * N then V (x - N) else V x)
          (termsubst
           (\x.
                if x < N
                then V (x + N)
                else if x < 2 * N then V (x - N) else V x)
          x) =
          x [72]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_TERMSUBST]),4,3,14,15;
      termsubst
      (\x.
           if x < N
           then V (x + N)
           else if x < 2 * N then V (x - N) else V x) o
      termsubst
      (\x.
           if x < N
           then V (x + N)
           else if x < 2 * N then V (x - N) else V x) =
      I [73]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM; I_DEF]),4,3,14,72;
      termsubst
      (\x.
           if x < N
           then V (x + N)
           else if x < 2 * N then V (x - N) else V x) o
      termsubst
      (\x.
           if x < N
           then V (x + N)
           else if x < 2 * N then V (x - N) else V x) =
      I /\
      termsubst
      (\x.
           if x < N
           then V (x + N)
           else if x < 2 * N then V (x - N) else V x) o
      termsubst
      (\x.
           if x < N
           then V (x + N)
           else if x < 2 * N then V (x - N) else V x) =
      I [74]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC []),4,3,14,73;
      ?j.
          termsubst j o
          termsubst
          (\x.
               if x < N
               then V (x + N)
               else if x < 2 * N then V (x - N) else V x) =
          I /\
          termsubst
          (\x.
               if x < N
               then V (x + N)
               else if x < 2 * N then V (x - N) else V x) o
          termsubst j =
          I [75]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x. if x < N then V(x + N) else if x < 2 * N then V(x - N)\n                    else V(x)")),4,3,14,74;
      renaming
      (\x.
           if x < N
           then V (x + N)
           else if x < 2 * N then V (x - N) else V x) [76]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [renaming]),4,3,14,75;
      !x p x'.
          (p =
           formsubst
           (\x.
                if x < N
                then V (x + N)
                else if x < 2 * N then V (x - N) else V x)
           x' /\
           x' IN cl) /\
          x = FV p
          ==> FV
              (formsubst
               (\x.
                    if x < N
                    then V (x + N)
                    else if x < 2 * N then V (x - N) else V x)
              x') INTER
              s =
              {} [77]
      proof
        let x be num->bool;
        !p x'.
            (p =
             formsubst
             (\x.
                  if x < N
                  then V (x + N)
                  else if x < 2 * N then V (x - N) else V x)
             x' /\
             x' IN cl) /\
            x = FV p
            ==> FV
                (formsubst
                 (\x.
                      if x < N
                      then V (x + N)
                      else if x < 2 * N then V (x - N) else V x)
                x') INTER
                s =
                {} [78]
        proof
          let p be form;
          !r.
              (p =
               formsubst
               (\x.
                    if x < N
                    then V (x + N)
                    else if x < 2 * N then V (x - N) else V x)
               r /\
               r IN cl) /\
              x = FV p
              ==> FV
                  (formsubst
                   (\x.
                        if x < N
                        then V (x + N)
                        else if x < 2 * N then V (x - N) else V x)
                  r) INTER
                  s =
                  {} [79]
          proof
            let r be form;
            x = FV p
            ==> r IN cl
            ==> p =
                formsubst
                (\x.
                     if x < N
                     then V (x + N)
                     else if x < 2 * N then V (x - N) else V x)
                r
            ==> FV
                (formsubst
                 (\x.
                      if x < N
                      then V (x + N)
                      else if x < 2 * N then V (x - N) else V x)
                r) INTER
                s =
                {} [80]
            proof
              assume x = FV p [81];
              assume r IN cl [82];
              assume p =
                     formsubst
                     (\x.
                          if x < N
                          then V (x + N)
                          else if x < 2 * N then V (x - N) else V x)
                     r [83];
              !x'. x' IN FV r ==> x' < N [84]
              proof
                let x' be num;
                assume x' IN FV r [85];
                x' IN s \/ (?t. (?p. p IN cl /\ t = FV p) /\ x' IN t) [86]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,14,83,82,81,85;
                x' IN s \/ x' IN FVS cl [87]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FVS; IN_UNIONS; IN_ELIM_THM]),4,3,14,83,82,81,85,86;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,14,83,82,81,85,87;
              !x. x IN FV r ==> x < N [88]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,14,83,82,81,84;
              (!x. x IN FV r ==> x < N)
              ==> FV
                  (formsubst
                   (\x.
                        if x < N
                        then V (x + N)
                        else if x < 2 * N then V (x - N) else V x)
                  r) INTER
                  s =
                  {} [89]
              proof
                assume !x. x IN FV r ==> x < N [90];
                !x.
                    ~(x IN
                      FV
                      (formsubst
                       (\x.
                            if x < N
                            then V (x + N)
                            else if x < 2 * N then V (x - N) else V x)
                      r) /\
                      x IN s) [91]
                proof
                  let x be num;
                  (x :num) IN s
                  ==> (?y.
                           y IN FV r /\
                           (x :num) IN
                           FVT
                           (if y < N
                            then V (y + N)
                            else if y < 2 * N then V (y - N) else V y))
                  ==> F [92]
                  proof
                    assume (x :num) IN s [93];
                    !y.
                        y IN FV r /\
                        (x :num) IN
                        FVT
                        (if y < N
                         then V (y + N)
                         else if y < 2 * N then V (y - N) else V y)
                        ==> F [94]
                    proof
                      let y be num;
                      y < N ==> ~(y IN FV r /\ (x :num) = y + N) [95]
                      proof
                        assume y < N [96];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "~(x + N < N)");
  ARITH_RULE (parse_term "y < 2 * N ==> y - N < N")]),4,3,14,83,82,81,90,93,96;
                      y < 2 * N
                      ==> ~(y < N)
                      ==> ~(y IN FV r /\ (x :num) = y - N) [97]
                      proof
                        assume y < 2 * N [98];
                        assume ~(y < N) [99];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "~(x + N < N)");
  ARITH_RULE (parse_term "y < 2 * N ==> y - N < N")]),4,3,14,83,82,81,90,93,99,98;
                      ~(y < 2 * N)
                      ==> ~(y < N)
                      ==> ~(y IN FV r /\ (x :num) = y) [100]
                      proof
                        assume ~(y < 2 * N) [101];
                        assume ~(y < N) [102];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "~(x + N < N)");
  ARITH_RULE (parse_term "y < 2 * N ==> y - N < N")]),4,3,14,83,82,81,90,93,102,101;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT
  (then_ COND_CASES_TAC (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY]))),4,3,14,83,82,81,90,93,95,97,100;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "y:num") MP_TAC)),4,3,14,83,82,81,90,93,94;
                  ~((?y.
                         y IN FV r /\
                         (x :num) IN
                         FVT
                         (if y < N
                          then V (y + N)
                          else if y < 2 * N then V (y - N) else V y)) /\
                    (x :num) IN s) [103]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),4,3,14,83,82,81,90,92;
                  ~((x :num) IN
                    {(x :num) | ?y.
                                    y IN FV r /\
                                    (x :num) IN
                                    FVT
                                    (if y < N
                                     then V (y + N)
                                     else if y < 2 * N
                                          then V (y - N)
                                          else V y)} /\
                    (x :num) IN s) [104]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),4,3,14,83,82,81,90,103;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FV]),4,3,14,83,82,81,90,104;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INTER; NOT_IN_EMPTY]),4,3,14,83,82,81,90,91;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x. x IN FV(r) ==> x < N:num") ASSUME_TAC),4,3,14,83,82,81,88,89;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,3,14,80;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "r:form")),4,3,14,79;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_TAC),4,3,14,78;
      !x.
          x IN
          {FV p | p IN
                  IMAGE
                  (formsubst
                  (\x.
                       if x < N
                       then V (x + N)
                       else if x < 2 * N then V (x - N) else V x))
                  cl}
          ==> x INTER s = {} [105]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [IN_IMAGE; LEFT_AND_EXISTS_THM; IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),4,3,14,77;
      FVS
      (IMAGE
       (formsubst
       (\x.
            if x < N
            then V (x + N)
            else if x < 2 * N then V (x - N) else V x))
      cl) INTER
      s =
      {} [106]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"((UNIONS s) INTER y = {}) <=> !x. x IN s ==> (x INTER y = {})\"),\n      (SET_TAC [])) in\nREWRITE_TAC [FVS; lemma]"),4,3,14,105;
      renaming
      (\x.
           if x < N
           then V (x + N)
           else if x < 2 * N then V (x - N) else V x) /\
      FVS
      (IMAGE
       (formsubst
       (\x.
            if x < N
            then V (x + N)
            else if x < 2 * N then V (x - N) else V x))
      cl) INTER
      s =
      {} [107]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,14,76,106;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x. if x < N then V(x + N) else if x < 2 * N then V(x - N)\n                  else V(x)")),4,3,14,107;
    (?n. !x. x IN s \/ x IN FVS cl ==> x < n)
    ==> (?i. renaming i /\ FVS (IMAGE (formsubst i) cl) INTER s = {}) [108]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N:num"))),4,3,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?n. !x. x IN s \\/ x IN FVS cl ==> x < n") MP_TAC),4,3,12,108;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let rename = new_specification ["rename"]
  (REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] RENAME_AWAY);;

(* ------------------------------------------------------------------------- *)
(* General resolution.                                                       *)
(* ------------------------------------------------------------------------- *)

let resproof_RULES,resproof_INDUCT,resproof_CASES = new_inductive_definition
  `(!cl. cl IN hyps ==> resproof hyps cl) /\
   (!cl1 cl2 cl2' ps1 ps2 i.
        resproof hyps cl1 /\ resproof hyps cl2 /\
        (IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2') /\
        ps1 SUBSET cl1 /\ ps2 SUBSET cl2' /\ ~(ps1 = {}) /\ ~(ps2 = {}) /\
        (?i. Unifies i (ps1 UNION {~~p | p IN ps2})) /\
        (mgu (ps1 UNION {~~p | p IN ps2}) = i)
        ==> resproof hyps
               (IMAGE (formsubst i) ((cl1 DIFF ps1) UNION (cl2' DIFF ps2))))`;;

(* ------------------------------------------------------------------------- *)
(* Refutation completeness of resolution.                                    *)
(* ------------------------------------------------------------------------- *)

let PHOLDS_FORMSUBST = Miz3_inline.prove
 (`!p i d. qfree(p)
           ==> (pholds d (formsubst i p) <=> pholds (d o formsubst i) p)`,
  ("@binding:Logic/resolution.ml:660:4:PHOLDS_FORMSUBST:0", {miz|forall p i d.
    qfree p
    ==> (pholds d (formsubst i p) <=> pholds (d o formsubst i) p)
proof
  (forall i d.
       qfree False
       ==> (pholds d (formsubst i False) <=>
            pholds (d o formsubst i) False)) /\
  (forall a0 a1 i d.
       qfree (Atom a0 a1)
       ==> (pholds d (formsubst i (Atom a0 a1)) <=>
            pholds (d o formsubst i) (Atom a0 a1))) /\
  (forall a0 a1.
       (forall i d.
            qfree a0
            ==> (pholds d (formsubst i a0) <=>
                 pholds (d o formsubst i) a0)) /\
       (forall i d.
            qfree a1
            ==> (pholds d (formsubst i a1) <=>
                 pholds (d o formsubst i) a1))
       ==> (forall i d.
                qfree (a0 --> a1)
                ==> (pholds d (formsubst i (a0 --> a1)) <=>
                     pholds (d o formsubst i) (a0 --> a1)))) /\
  (forall a0 a1.
       (forall i d.
            qfree a1
            ==> (pholds d (formsubst i a1) <=>
                 pholds (d o formsubst i) a1))
       ==> (forall i d.
                qfree (!! a0 a1)
                ==> (pholds d (formsubst i (!! a0 a1)) <=>
                     pholds (d o formsubst i) (!! a0 a1)))) [sufficient] by SIMP_TAC [o_THM; qfree; pholds; formsubst];
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let QFREE_INTERP = Miz3_inline.prove
 (`!cl. clause cl ==> qfree(interp cl)`,
  ("@binding:Logic/resolution.ml:666:4:QFREE_INTERP:0", {miz|forall cl. clause cl ==> qfree (interp cl)
proof
  forall cl.
      FINITE cl /\ (forall p. p IN cl ==> literal p)
      ==> qfree (ITLIST (||) (list_of_set cl) False) [sufficient]
  proof
    let cl be form->bool;
    assume FINITE cl /\ (forall p. p IN cl ==> literal p) [hyp];
    forall p. MEM p (list_of_set cl) ==> qfree p [first] by ASM_MESON_TAC [MEM_LIST_OF_SET; QFREE_LITERAL], hyp;
    (forall p. MEM p (list_of_set cl) ==> qfree p)
    ==> qfree (ITLIST (||) (list_of_set cl) False) [second]
    proof
      (forall p. MEM p [] ==> qfree p) ==> qfree (ITLIST (||) [] False) [base] by REWRITE_TAC [MEM; ITLIST; Or_DEF; qfree];
      now [step]
        let h be form;
        let t be (form)list;
        assume (forall p. MEM p t ==> qfree p) ==> qfree (ITLIST (||) t False) [hyp2];
        thus (forall p. MEM p (CONS h t) ==> qfree p)
        ==> qfree (ITLIST (||) (CONS h t) False) by (REWRITE_TAC [MEM; ITLIST; Or_DEF; qfree] THEN ASM_MESON_TAC []), hyp, hyp2;
      end;
      forall l.
          (forall p. MEM p l ==> qfree p) ==> qfree (ITLIST (||) l False) [sufficient2] by LIST_INDUCT_TAC, base, step;
    qed by SPEC_TAC
      (`list_of_set cl :form list`, `l:form list`), hyp, sufficient2;
  qed by SUBGOAL_THEN `!p. MEM p (list_of_set cl) ==> qfree p` MP_TAC, hyp, first, second;
qed by REWRITE_TAC [clause; interp], sufficient;
|miz}));;

let PHOLDS_INTERP_IMAGE = Miz3_inline.prove
 (`!cl v d. clause cl
            ==> (pholds d (interp (IMAGE (formsubst v) cl)) <=>
                 pholds d (formsubst v (interp cl)))`,
  ("@binding:Logic/resolution.ml:675:4:PHOLDS_INTERP_IMAGE:0", {miz|!cl v d.
    clause cl
    ==> pholds d (interp (IMAGE (formsubst v) cl)) =
        pholds d (formsubst v (interp cl)) [1]
proof
  !d cl v.
      clause cl
      ==> pholds d (interp (IMAGE (formsubst v) cl)) =
          pholds d (formsubst v (interp cl)) [2]
  proof
    let d cl be form->bool;
    let v be num->term;
    assume clause cl [3];
    (!p. p IN cl ==> literal p)
    ==> FINITE cl
    ==> pholds d (interp (IMAGE (formsubst v) cl)) =
    pholds d (formsubst v (interp cl)) [4]
    proof
      assume !p. p IN cl ==> literal p [5];
      assume FINITE cl [6];
      (?p. (?x. p = formsubst v x /\ x IN cl) /\ pholds d p) =
      (?p. p IN cl /\ pholds (d o formsubst v) p) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PHOLDS_FORMSUBST; QFREE_LITERAL]),3,6,5;
      (?p. p IN IMAGE (formsubst v) cl /\ pholds d p) =
      (?p. p IN cl /\ pholds (d o formsubst v) p) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),3,6,5,7;
      pholds d (interp (IMAGE (formsubst v) cl)) =
      pholds (d o formsubst v) (interp cl) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [PHOLDS_INTERP; QFREE_LITERAL; FINITE_IMAGE]),3,6,5,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [QFREE_INTERP; PHOLDS_FORMSUBST]),3,6,5,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) STRIP_ASSUME_TAC (REWRITE_RULE [clause]))),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let IMAGE_FORMSUBST_CLAUSE = Miz3_inline.prove
 (`!v cl. clause(cl) ==> clause(IMAGE (formsubst v) cl)`,
  ("@binding:Logic/resolution.ml:685:4:IMAGE_FORMSUBST_CLAUSE:0", {miz|!(v:num->term) (cl:form->bool).
    (clause:(form->bool)->bool) (cl:form->bool)
    ==> (clause:(form->bool)->bool)
        ((IMAGE:(form->form)->(form->bool)->form->bool)
         ((formsubst:(num->term)->form->form) (v:num->term))
        (cl:form->bool)) [1]
proof
  !(v:num->term) (cl:form->bool).
      (FINITE:(form->bool)->bool) (cl:form->bool) /\
      (!(p:form).
           (p:form) IN (cl:form->bool)
           ==> (literal:form->bool) (p:form))
      ==> (!(p:form).
               (?(x:form).
                    (p:form) =
                    (formsubst:(num->term)->form->form) (v:num->term)
                    (x:form) /\
                    (x:form) IN (cl:form->bool))
               ==> (literal:form->bool) (p:form)) [2]
    by MESON_TAC [FORMSUBST_LITERAL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [clause; IN_IMAGE; FINITE_IMAGE]),2;
|miz}));;

let INSTANCE_OF_EMPTY = Miz3_inline.prove
 (`!cl. {} instance_of cl ==> (cl = {})`,
  ("@binding:Logic/resolution.ml:690:4:INSTANCE_OF_EMPTY:0", {miz|!(cl:form->bool).
    {} instance_of (cl:form->bool) ==> (cl:form->bool) = {} [1]
proof
  !(cl:form->bool).
      (?(i:num->term).
           !(x:form).
               ~(?(x':form).
                     (x:form) =
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (x':form) /\
                     (x':form) IN (cl:form->bool)))
      ==> (!(x:form). ~((x:form) IN (cl:form->bool))) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [instance_of; EXTENSION; NOT_IN_EMPTY; IN_IMAGE]),2;
|miz}));;

let RESPROOF_CLAUSE = Miz3_inline.prove
 (`(!cl. cl IN hyps ==> clause cl)
   ==> !cl. resproof hyps cl ==> clause cl`,
  ("@binding:Logic/resolution.ml:695:4:RESPROOF_CLAUSE:0", {miz|parameter hyps be (form->bool)->bool;
(!cl. cl IN hyps ==> clause cl)
==> (!cl. resproof hyps cl ==> clause cl) [1]
proof
  assume !cl. cl IN hyps ==> clause cl [2];
  !cl2 cl1 ps1 cl2' ps2 i.
      (FINITE cl1 /\ (!p. p IN cl1 ==> literal p)) /\
      (FINITE cl2 /\ (!p. p IN cl2 ==> literal p)) /\
      IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
      ps1 SUBSET cl1 /\
      ps2 SUBSET cl2' /\
      ~(ps1 = {}) /\
      ~(ps2 = {}) /\
      (?i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
      mgu (ps1 UNION {~~ p | p IN ps2}) = i
      ==> (FINITE (IMAGE (formsubst i) (cl1 DIFF ps1)) /\
           FINITE (IMAGE (formsubst i) (cl2' DIFF ps2))) /\
          (!p.
               p IN
               IMAGE (formsubst i) (cl1 DIFF ps1) UNION
               IMAGE (formsubst i) (cl2' DIFF ps2)
               ==> literal p) [3]
  proof
    let cl2 cl1 ps1 cl2' ps2 be form->bool;
    let i be num->term;
    !i'.
    mgu (ps1 UNION {~~ p | p IN ps2}) = i
    ==> Unifies i' (ps1 UNION {~~ p | p IN ps2})
    ==> ~(ps2 = {})
    ==> ~(ps1 = {})
    ==> ps2 SUBSET cl2'
    ==> ps1 SUBSET cl1
    ==> IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2'
    ==> (!p. p IN cl2 ==> literal p)
    ==> FINITE cl2
    ==> (!p. p IN cl1 ==> literal p)
    ==> FINITE cl1
    ==> (FINITE (IMAGE (formsubst i) (cl1 DIFF ps1)) /\
    FINITE (IMAGE (formsubst i) (cl2' DIFF ps2))) /\
    (!p.
       p IN
       IMAGE (formsubst i) (cl1 DIFF ps1) UNION
       IMAGE (formsubst i) (cl2' DIFF ps2)
       ==> literal p) [4]
    proof
      let i' be num->term;
      assume mgu (ps1 UNION {~~ p | p IN ps2}) = i [5];
      assume Unifies i' (ps1 UNION {~~ p | p IN ps2}) [6];
      assume ~(ps2 = {}) [7];
      assume ~(ps1 = {}) [8];
      assume ps2 SUBSET cl2' [9];
      assume ps1 SUBSET cl1 [10];
      assume IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' [11];
      assume !p. p IN cl2 ==> literal p [12];
      assume FINITE cl2 [13];
      assume !p. p IN cl1 ==> literal p [14];
      assume FINITE cl1 [15];
      FINITE (IMAGE (formsubst i) (cl1 DIFF ps1)) /\
      FINITE (IMAGE (formsubst i) (cl2' DIFF ps2)) [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (exec_tactic "let lemma = prove ((parse_term \"s DIFF t SUBSET s\"), (SET_TAC [])) in\nASM_MESON_TAC [clause; FINITE_IMAGE; lemma; FINITE_SUBSET]"),2,15,14,13,12,11,10,9,8,7,6,5;
      !x p.
          ~(x IN ps1) ==> x IN cl1 ==> p = formsubst i x ==> literal p [17]
      proof
        let x p be form;
        assume ~(x IN ps1) [18];
        assume x IN cl1 [19];
        assume p = formsubst i x [20];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FORMSUBST_LITERAL]),2,15,14,13,12,11,10,9,8,7,6,5,20,19,18;
      !x' x p.
          ~(x IN ps2)
          ==> x' IN cl2
          ==> x = formsubst (rename cl2 (FVS cl1)) x'
          ==> p = formsubst i x
          ==> literal p [21]
      proof
        let x' x p be form;
        assume ~(x IN ps2) [22];
        assume x' IN cl2 [23];
        assume x = formsubst (rename cl2 (FVS cl1)) x' [24];
        assume p = formsubst i x [25];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FORMSUBST_LITERAL]),2,15,14,13,12,11,10,9,8,7,6,5,25,24,23,22;
      !p.
          (?x. p = formsubst i x /\ x IN cl1 /\ ~(x IN ps1)) \/
          (?x.
               p = formsubst i x /\
               (?x'.
                    x = formsubst (rename cl2 (FVS cl1)) x' /\
                    x' IN cl2) /\
               ~(x IN ps2))
          ==> literal p [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),2,15,14,13,12,11,10,9,8,7,6,5,17,21;
      !p.
          p IN
          IMAGE (formsubst i) (cl1 DIFF ps1) UNION
          IMAGE (formsubst i)
          (IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 DIFF ps2)
          ==> literal p [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_UNION; IN_DIFF]),2,15,14,13,12,11,10,9,8,7,6,5,26;
      !p.
          p IN
          IMAGE (formsubst i) (cl1 DIFF ps1) UNION
          IMAGE (formsubst i) (cl2' DIFF ps2)
          ==> literal p [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "cl2'"),2,15,14,13,12,11,10,9,8,7,6,5,27;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,15,14,13,12,11,10,9,8,7,6,5,16,28;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,4;
  !cl1 cl2 cl2' ps1 ps2 i.
      (FINITE cl1 /\ (!p. p IN cl1 ==> literal p)) /\
      (FINITE cl2 /\ (!p. p IN cl2 ==> literal p)) /\
      IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
      ps1 SUBSET cl1 /\
      ps2 SUBSET cl2' /\
      ~(ps1 = {}) /\
      ~(ps2 = {}) /\
      (?i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
      mgu (ps1 UNION {~~ p | p IN ps2}) = i
      ==> (FINITE (IMAGE (formsubst i) (cl1 DIFF ps1)) /\
           FINITE (IMAGE (formsubst i) (cl2' DIFF ps2))) /\
          (!p.
               p IN
               IMAGE (formsubst i) (cl1 DIFF ps1) UNION
               IMAGE (formsubst i) (cl2' DIFF ps2)
               ==> literal p) [29]
    by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),2,3;
  !cl1 cl2 cl2' ps1 ps2 i.
      clause cl1 /\
      clause cl2 /\
      IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
      ps1 SUBSET cl1 /\
      ps2 SUBSET cl2' /\
      ~(ps1 = {}) /\
      ~(ps2 = {}) /\
      (?i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
      mgu (ps1 UNION {~~ p | p IN ps2}) = i
      ==> clause
          (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2)) [30]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [clause; IMAGE_UNION; FINITE_UNION]),2,29;
  (!cl. cl IN hyps ==> clause cl) /\
  (!cl1 cl2 cl2' ps1 ps2 i.
       clause cl1 /\
       clause cl2 /\
       IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
       ps1 SUBSET cl1 /\
       ps2 SUBSET cl2' /\
       ~(ps1 = {}) /\
       ~(ps2 = {}) /\
       (?i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
       mgu (ps1 UNION {~~ p | p IN ps2}) = i
       ==> clause
           (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2))) [31]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),2,30;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC resproof_INDUCT),2,31;
|miz}));;

let RESOLUTION_COMPLETE = Miz3_inline.prove
 (`(!cl. cl IN hyps ==> clause cl) /\
   ~(?M:(term->bool)#(num->term list->term)#(num->term list->bool).
        interpretation (language(IMAGE interp hyps)) M /\ ~(Dom M = {}) /\
        M satisfies (IMAGE interp hyps))
   ==> resproof hyps {}`,
  ("@binding:Logic/resolution.ml:706:4:RESOLUTION_COMPLETE:0", {miz|parameter hyps be (form->bool)->bool;
(forall cl. cl IN hyps ==> clause cl) /\
~(exists M.
      (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
      (language (IMAGE interp hyps))
      M /\
      ~(Dom M = {}) /\
      M satisfies IMAGE interp hyps)
==> resproof hyps {}
proof
  assume (forall cl. cl IN hyps ==> clause cl) /\
  ~(exists M.
        (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
        (language (IMAGE interp hyps))
        M /\
        ~(Dom M = {}) /\
        M satisfies IMAGE interp hyps) [hyp];
  forall p. p IN IMAGE interp hyps ==> qfree p [first] by (REWRITE_TAC [IN_IMAGE] THEN ASM_MESON_TAC [QFREE_INTERP]), hyp;
  ~(exists d.
        d psatisfies
        {formsubst v' p | (forall x.
                               v' x IN
                               herbase (functions (IMAGE interp hyps))) /\
                          p IN IMAGE interp hyps})
  ==> resproof hyps {} [second]
  proof
    assume ~(exists d.
          d psatisfies
          {formsubst v' p | (forall x.
                                 v' x IN
                                 herbase (functions (IMAGE interp hyps))) /\
                            p IN IMAGE interp hyps}) [hyp2];
    ~psatisfiable
     {interp cl | cl IN {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}} [first2]
    proof
      now [sufficient6]
        let d be form->bool;
        thus (forall p.
             p IN
             {interp cl | cl IN {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}}
             ==> pholds d p)
        ==> d psatisfies
            {formsubst v' p | (forall x.
                                   v' x IN
                                   herbase (functions (IMAGE interp hyps))) /\
                              p IN IMAGE interp hyps}
        proof
          (forall p cl cl' v.
               (cl' IN hyps /\ cl = IMAGE (formsubst v) cl') /\ p = interp cl
               ==> pholds d (interp (IMAGE (formsubst v) cl')))
          ==> (forall p v p' x.
                   ((forall x. v x IN herbase (functions (IMAGE interp hyps))) /\
                    p' = interp x /\
                    x IN hyps) /\
                   p = formsubst v p'
                   ==> pholds d (formsubst v (interp x))) [sufficient8] by (ASM_SIMP_TAC [PHOLDS_INTERP_IMAGE] THEN MESON_TAC []), hyp;
          (forall p.
               p IN
               {interp cl | cl IN {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}}
               ==> pholds d p)
          ==> (forall p.
                   p IN
                   {formsubst v' p | (forall x.
                                          v' x IN
                                          herbase (functions (IMAGE interp hyps))) /\
                                     p IN IMAGE interp hyps}
                   ==> pholds d p) [sufficient7] by SIMP_TAC
            [IN_ELIM_THM;
            LEFT_IMP_EXISTS_THM;
            LEFT_AND_EXISTS_THM;
            RIGHT_AND_EXISTS_THM;
            IN_IMAGE], hyp, sufficient8;
        qed by REWRITE_TAC [psatisfies], sufficient7;
      end;
      forall v.
          (forall p.
               p IN
               {interp cl | cl IN
                            {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}}
               ==> pholds v p)
          ==> v psatisfies
              {formsubst v' p | (forall x.
                                     v' x IN
                                     herbase (functions (IMAGE interp hyps))) /\
                                p IN IMAGE interp hyps} [sufficient5] by X_GEN_TAC (parse_term "d:form->bool"), hyp, sufficient6;
      (exists v.
           forall p.
               p IN
               {interp cl | cl IN
                            {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}}
               ==> pholds v p)
      ==> (exists d.
               d psatisfies
               {formsubst v' p | (forall x.
                                      v' x IN
                                      herbase (functions (IMAGE interp hyps))) /\
                                 p IN IMAGE interp hyps}) [sufficient4] by MATCH_MP_TAC MONO_EXISTS, sufficient5;
      ~(exists v.
            forall p.
                p IN
                {interp cl | cl IN
                             {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}}
                ==> pholds v p) [sufficient3] by FIRST_X_ASSUM
        (fun th ->
           then_ (MP_TAC th)
             (MATCH_MP_TAC (TAUT (parse_term "(b ==> a) ==> ~a ==> ~b")))), hyp, hyp2, sufficient4;
    qed by REWRITE_TAC [psatisfiable], sufficient3;
    ~psatisfiable
     {interp cl | cl IN {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}}
    ==> resproof hyps {} [second2]
    proof
      forall cl.
          cl IN {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} ==> clause cl [first3] by (SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN ASM_SIMP_TAC [IMAGE_FORMSUBST_CLAUSE]), hyp, hyp2;
      presproof {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} {}
      ==> resproof hyps {} [second3]
      proof
        forall cl0.
            presproof {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} cl0
            ==> (exists cl. resproof hyps cl /\ cl0 instance_of cl) [first4]
        proof
          (forall cl.
               cl IN {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}
               ==> (exists cl'. resproof hyps cl' /\ cl instance_of cl')) /\
          (forall p cl1 cl2.
               (exists cl. resproof hyps cl /\ cl1 instance_of cl) /\
               (exists cl. resproof hyps cl /\ cl2 instance_of cl) /\
               p IN cl1 /\
               ~~ p IN cl2
               ==> (exists cl.
                        resproof hyps cl /\ resolve p cl1 cl2 instance_of cl)) [sufficient10]
          proof
            thus forall cl.
                cl IN {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}
                ==> (exists cl'. resproof hyps cl' /\ cl instance_of cl') by (REWRITE_TAC [IN_IMAGE; instance_of; IN_ELIM_THM] THEN MESON_TAC [resproof_RULES]), hyp, hyp2;
            thus forall p cl1 cl2.
                (exists cl. resproof hyps cl /\ cl1 instance_of cl) /\
                (exists cl. resproof hyps cl /\ cl2 instance_of cl) /\
                p IN cl1 /\
                ~~ p IN cl2
                ==> (exists cl.
                         resproof hyps cl /\ resolve p cl1 cl2 instance_of cl)
            proof
              now [sufficient11]
                let p be form;
                let A' B' be form->bool;
                thus (exists cl. resproof hyps cl /\ A' instance_of cl) /\
                (exists cl. resproof hyps cl /\ B' instance_of cl) /\
                p IN A' /\
                ~~ p IN B'
                ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl)
                proof
                  now [sufficient12]
                    let A be form->bool;
                    assume resproof hyps A [hyp3];
                    assume A' instance_of A [hyp4];
                    thus (exists cl. resproof hyps cl /\ B' instance_of cl) /\
                    p IN A' /\
                    ~~ p IN B'
                    ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl)
                    proof
                      now [sufficient13]
                        let B be form->bool;
                        assume resproof hyps B [hyp5];
                        assume B' instance_of B [hyp6];
                        assume p IN A' [hyp7];
                        assume ~~ p IN B' [hyp8];
                        thus exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl
                        proof
                          (clause A /\
                           clause (IMAGE (formsubst (rename B (FVS A))) B) /\
                           FVS A INTER FVS (IMAGE (formsubst (rename B (FVS A))) B) = {} /\
                           A' instance_of A /\
                           B' instance_of IMAGE (formsubst (rename B (FVS A))) B /\
                           p IN A' /\
                           ~~ p IN B' /\
                           resolve p A' B' = resolve p A' B'
                           ==> (exists A1 B1.
                                    A1 SUBSET A /\
                                    B1 SUBSET IMAGE (formsubst (rename B (FVS A))) B /\
                                    ~(A1 = {}) /\
                                    ~(B1 = {}) /\
                                    (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
                                    (forall j.
                                         ismgu (A1 UNION {~~ l | l IN B1}) j
                                         ==> resolve p A' B' instance_of
                                             IMAGE (formsubst j)
                                             (A DIFF A1 UNION
                                              IMAGE (formsubst (rename B (FVS A))) B DIFF B1))))
                          ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl) [sufficient14]
                          proof
                            set C = IMAGE (formsubst (rename B (FVS A))) B [definition];
                            IMAGE (formsubst (rename B (FVS A))) B = C [fold] by SYM, definition;
                            FINITE (FVS A) /\ clause B [first5] by ASM_MESON_TAC [FVS_CLAUSE_FINITE; RESPROOF_CLAUSE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold;
                            renaming (rename B (FVS A)) /\
                            FVS (IMAGE (formsubst (rename B (FVS A))) B) INTER FVS A = {}
                            ==> (clause A /\
                                 clause C /\
                                 FVS A INTER FVS C = {} /\
                                 A' instance_of A /\
                                 B' instance_of C /\
                                 p IN A' /\
                                 ~~ p IN B' /\
                                 resolve p A' B' = resolve p A' B'
                                 ==> (exists A1 B1.
                                          A1 SUBSET A /\
                                          B1 SUBSET C /\
                                          ~(A1 = {}) /\
                                          ~(B1 = {}) /\
                                          (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
                                          (forall j.
                                               ismgu (A1 UNION {~~ l | l IN B1}) j
                                               ==> resolve p A' B' instance_of
                                                   IMAGE (formsubst j) (A DIFF A1 UNION C DIFF B1))))
                            ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl) [second4]
                            proof
                              now [sufficient17]
                                assume FVS C INTER FVS A = {} [hyp9];
                                thus (exists j.
                                     termsubst j o termsubst (rename B (FVS A)) = I /\
                                     termsubst (rename B (FVS A)) o termsubst j = I)
                                ==> (clause A /\ clause C /\ FVS A INTER FVS C = {} /\ B' instance_of C
                                     ==> (exists A1 B1.
                                              A1 SUBSET A /\
                                              B1 SUBSET C /\
                                              ~(A1 = {}) /\
                                              ~(B1 = {}) /\
                                              (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
                                              (forall j.
                                                   ismgu (A1 UNION {~~ l | l IN B1}) j
                                                   ==> resolve p A' B' instance_of
                                                       IMAGE (formsubst j) (A DIFF A1 UNION C DIFF B1))))
                                ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl)
                                proof
                                  now [sufficient19]
                                    let j be num->term;
                                    assume forall x. termsubst j (termsubst (rename B (FVS A)) x) = x [hyp10];
                                    thus (clause A /\ clause C /\ FVS A INTER FVS C = {} /\ B' instance_of C
                                     ==> (exists A1 B1.
                                              A1 SUBSET A /\
                                              B1 SUBSET C /\
                                              ~(A1 = {}) /\
                                              ~(B1 = {}) /\
                                              (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
                                              (forall j.
                                                   ismgu (A1 UNION {~~ l | l IN B1}) j
                                                   ==> resolve p A' B' instance_of
                                                       IMAGE (formsubst j) (A DIFF A1 UNION C DIFF B1))))
                                    ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl)
                                    proof
                                      clause A /\ clause C /\ FVS A INTER FVS C = {} /\ B' instance_of C [first6]
                                      proof
                                        clause A [branch] by ASM_MESON_TAC [RESPROOF_CLAUSE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10;
                                        clause C [branch2] by ASM_MESON_TAC [IMAGE_FORMSUBST_CLAUSE; RESPROOF_CLAUSE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10;
                                        FVS A INTER FVS C = {} [branch3] by (ONCE_REWRITE_TAC [INTER_COMM] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10;
                                        B' instance_of C [branch4]
                                        proof
                                          now [sufficient22]
                                            let k be num->term;
                                            thus exists i. IMAGE (formsubst k) B = IMAGE (formsubst i) C
                                            proof
                                              exists i.
                                                  IMAGE (formsubst k) B =
                                                  IMAGE (formsubst i o formsubst (rename B (FVS A))) B [sufficient24]
                                              proof
                                                take termsubst k o j;
                                                termsubst k =
                                                termsubst (termsubst k o j) o termsubst (rename B (FVS A)) [first7]
                                                proof
                                                  (forall v.
                                                       termsubst k (V v) =
                                                       (termsubst (termsubst k o j) o termsubst (rename B (FVS A))) (V v)) /\
                                                  (forall s l.
                                                       ALL
                                                       (\x.
                                                            termsubst k x =
                                                            (termsubst (termsubst k o j) o termsubst (rename B (FVS A)))
                                                            x)
                                                       l
                                                       ==> termsubst k (Fn s l) =
                                                           (termsubst (termsubst k o j) o termsubst (rename B (FVS A)))
                                                           (Fn s l)) [sufficient26]
                                                  proof
                                                    thus forall v.
                                                        termsubst k (V v) =
                                                        (termsubst (termsubst k o j) o termsubst (rename B (FVS A))) (V v) by ASM_REWRITE_TAC [termsubst; GSYM TERMSUBST_TERMSUBST; o_THM], hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, fold, hyp9, hyp10;
                                                    thus forall s l.
                                                        ALL
                                                        (\x.
                                                             termsubst k x =
                                                             (termsubst (termsubst k o j) o termsubst (rename B (FVS A))) x)
                                                        l
                                                        ==> termsubst k (Fn s l) =
                                                            (termsubst (termsubst k o j) o termsubst (rename B (FVS A)))
                                                            (Fn s l)
                                                    proof
                                                      forall l.
                                                          ALL
                                                          (\x.
                                                               termsubst k x =
                                                               termsubst (termsubst k o j) (termsubst (rename B (FVS A)) x))
                                                          l
                                                          ==> MAP (termsubst k) l =
                                                              MAP
                                                              (termsubst (termsubst k o j) o termsubst (rename B (FVS A)))
                                                              l [sufficient27]
                                                      proof
                                                        let l be (term)list;
                                                        assume ALL
                                                        (\x.
                                                             termsubst k x =
                                                             termsubst (termsubst k o j) (termsubst (rename B (FVS A)) x))
                                                        l [hyp11];
                                                        ALL
                                                        (\x.
                                                             termsubst k x =
                                                             (termsubst (termsubst k o j) o termsubst (rename B (FVS A))) x)
                                                        l [sufficient28] by ASM_REWRITE_TAC [o_THM], hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, fold, hyp9, hyp10, hyp11;
                                                      qed by MATCH_MP_TAC MAP_EQ, sufficient28;
                                                    qed by SIMP_TAC [termsubst; term_INJ; o_THM; GSYM MAP_o], hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, fold, hyp9, hyp10, sufficient27;
                                                  end;
                                                  forall x.
                                                      termsubst k x =
                                                      (termsubst (termsubst k o j) o termsubst (rename B (FVS A))) x [sufficient25] by MATCH_MP_TAC term_INDUCT, sufficient26;
                                                qed by REWRITE_TAC [FUN_EQ_THM], sufficient25;
                                                termsubst k =
                                                termsubst (termsubst k o j) o termsubst (rename B (FVS A))
                                                ==> IMAGE (formsubst k) B =
                                                    IMAGE (formsubst (termsubst k o j) o formsubst (rename B (FVS A)))
                                                    B [second5]
                                                proof
                                                  (forall p.
                                                       qfree p
                                                       ==> formsubst k p =
                                                           formsubst (termsubst k o j) (formsubst (rename B (FVS A)) p))
                                                  ==> IMAGE (formsubst k) B =
                                                      IMAGE (formsubst (termsubst k o j) o formsubst (rename B (FVS A)))
                                                      B [sufficient29] by (REWRITE_TAC [EXTENSION; IN_IMAGE; o_THM] THEN ASM_MESON_TAC [RESPROOF_CLAUSE; clause; QFREE_LITERAL]), hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, fold, hyp9, hyp10;
                                                qed by REWRITE_TAC [GSYM FORMSUBST_TERMSUBST_LEMMA], sufficient29;
                                              qed by SUBGOAL_THEN
                                                (parse_term
                                                   "termsubst k = termsubst (termsubst k o j) o termsubst (rename B (FVS A))")
                                                MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, fold, hyp9, hyp10, first7, second5;
                                              exists i.
                                                  IMAGE (formsubst k) B =
                                                  IMAGE (formsubst i) (IMAGE (formsubst (rename B (FVS A))) B) [sufficient23] by REWRITE_TAC [GSYM IMAGE_o], sufficient24;
                                            qed by EXPAND_TAC "C", hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, fold, hyp9, hyp10, sufficient23;
                                          end;
                                          (exists i. B' = IMAGE (formsubst i) B)
                                          ==> (exists i. B' = IMAGE (formsubst i) C) [sufficient21] by DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num->term") SUBST1_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, fold, hyp9, hyp10, sufficient22;
                                          B' instance_of B ==> B' instance_of C [sufficient20] by REWRITE_TAC [instance_of], sufficient21;
                                        qed by MATCH_MP_TAC, sufficient20, hyp6;
                                      qed by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, branch, branch2, branch3, branch4;
                                      (exists A1 B1.
                                           A1 SUBSET A /\
                                           B1 SUBSET C /\
                                           ~(A1 = {}) /\
                                           ~(B1 = {}) /\
                                           (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
                                           (forall j.
                                                ismgu (A1 UNION {~~ l | l IN B1}) j
                                                ==> resolve p A' B' instance_of
                                                    IMAGE (formsubst j) (A DIFF A1 UNION C DIFF B1)))
                                      ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl) [second6]
                                      proof
                                        now [sufficient30]
                                          let A1 B1 be form->bool;
                                          thus A1 SUBSET A /\
                                          B1 SUBSET C /\
                                          ~(A1 = {}) /\
                                          ~(B1 = {}) /\
                                          (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
                                          (forall j.
                                               ismgu (A1 UNION {~~ l | l IN B1}) j
                                               ==> resolve p A' B' instance_of
                                                   IMAGE (formsubst j) (A DIFF A1 UNION C DIFF B1))
                                          ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl)
                                          proof
                                            now [sufficient31]
                                              assume A1 SUBSET A [hyp12];
                                              assume B1 SUBSET C [hyp13];
                                              assume ~(A1 = {}) [hyp14];
                                              assume ~(B1 = {}) [hyp15];
                                              assume exists i. Unifies i (A1 UNION {~~ l | l IN B1}) [hyp16];
                                              thus (forall j.
                                                   ismgu (A1 UNION {~~ l | l IN B1}) j
                                                   ==> resolve p A' B' instance_of
                                                       IMAGE (formsubst j) (A DIFF A1 UNION C DIFF B1))
                                              ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl)
                                              proof
                                                ismgu (A1 UNION {~~ l | l IN B1}) (mgu (A1 UNION {~~ l | l IN B1})) [first8]
                                                proof
                                                  FINITE A1 [branch5] by ASM_MESON_TAC [RESPROOF_CLAUSE; clause; FINITE_SUBSET], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, hyp12, hyp13, hyp14, hyp15, hyp16;
                                                  FINITE {~~ l | l IN B1} [branch6]
                                                  proof
                                                    {~~ l | l IN B1} = IMAGE ~~ B1 [first9] by (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, hyp12, hyp13, hyp14, hyp15, hyp16;
                                                    FINITE (IMAGE ~~ B1) [second7] by ASM_MESON_TAC [RESPROOF_CLAUSE; clause; FINITE_SUBSET; FINITE_IMAGE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, hyp12, hyp13, hyp14, hyp15, hyp16;
                                                  qed by SUBGOAL_THEN (parse_term "{~~l | l IN B1} = IMAGE (~~) B1") SUBST1_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, hyp12, hyp13, hyp14, hyp15, hyp16, first9, second7;
                                                  forall p. p IN A1 UNION {~~ l | l IN B1} ==> qfree p [branch7]
                                                  proof
                                                    forall p. p IN A1 \/ (exists l. l IN B1 /\ p = ~~ l) ==> qfree p [sufficient35] by ASM_MESON_TAC
                                                      [RESPROOF_CLAUSE;
                                                      clause;
                                                      QFREE_LITERAL;
                                                      SUBSET;
                                                      IMAGE_FORMSUBST_CLAUSE;
                                                      QFREE_NEGATE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, hyp12, hyp13, hyp14, hyp15, hyp16;
                                                  qed by REWRITE_TAC [IN_UNION; IN_ELIM_THM], sufficient35;
                                                  (FINITE A1 /\ FINITE {~~ l | l IN B1}) /\
                                                  (forall p. p IN A1 UNION {~~ l | l IN B1} ==> qfree p) [sufficient34] by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, hyp12, hyp13, hyp14, hyp15, hyp16, branch5, branch6, branch7;
                                                  FINITE (A1 UNION {~~ l | l IN B1}) /\
                                                  (forall p. p IN A1 UNION {~~ l | l IN B1} ==> qfree p) /\
                                                  (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) [sufficient33] by ASM_REWRITE_TAC [FINITE_UNION], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, hyp12, hyp13, hyp14, hyp15, hyp16, sufficient34;
                                                qed by MATCH_MP_TAC ISMGU_MGU, sufficient33;
                                                resolve p A' B' instance_of
                                                IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                (A DIFF A1 UNION C DIFF B1)
                                                ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl) [second8]
                                                proof
                                                  now [sufficient36]
                                                    assume resolve p A' B' instance_of
                                                    IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                    (A DIFF A1 UNION C DIFF B1) [hyp17];
                                                    thus resproof hyps
                                                    (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                    (A DIFF A1 UNION C DIFF B1)) /\
                                                    resolve p A' B' instance_of
                                                    IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                    (A DIFF A1 UNION C DIFF B1)
                                                    proof
                                                      exists cl2.
                                                          resproof hyps A /\
                                                          resproof hyps cl2 /\
                                                          IMAGE (formsubst (rename cl2 (FVS A))) cl2 = C /\
                                                          A1 SUBSET A /\
                                                          B1 SUBSET C /\
                                                          ~(A1 = {}) /\
                                                          ~(B1 = {}) /\
                                                          (exists i. Unifies i (A1 UNION {~~ p | p IN B1})) /\
                                                          mgu (A1 UNION {~~ p | p IN B1}) = mgu (A1 UNION {~~ l | l IN B1}) [sufficient38]
                                                      proof
                                                        take B;
                                                      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17;
                                                      resproof hyps
                                                      (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                      (A DIFF A1 UNION C DIFF B1)) [sufficient37] by MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL resproof_RULES)), sufficient38;
                                                    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, sufficient37;
                                                  end;
                                                qed by DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (EXISTS_TAC (rand (concl th)))), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, hyp12, hyp13, hyp14, hyp15, hyp16, sufficient36;
                                                (ismgu (A1 UNION {~~ l | l IN B1}) (mgu (A1 UNION {~~ l | l IN B1}))
                                                 ==> resolve p A' B' instance_of
                                                     IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                     (A DIFF A1 UNION C DIFF B1))
                                                ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl) [sufficient32] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, hyp12, hyp13, hyp14, hyp15, hyp16, first8, second8;
                                              qed by DISCH_THEN ((o) MP_TAC (SPEC (parse_term "mgu (A1 UNION {~~ l | l IN B1})"))), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, hyp12, hyp13, hyp14, hyp15, hyp16, sufficient32;
                                            end;
                                          qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, sufficient31;
                                        end;
                                      qed by DISCH_THEN
                                        (X_CHOOSE_THEN (parse_term "A1:form->bool")
                                           (X_CHOOSE_THEN (parse_term "B1:form->bool") MP_TAC)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, sufficient30;
                                    qed by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, hyp10, first6, second6;
                                  end;
                                  (exists j.
                                       (forall x. termsubst j (termsubst (rename B (FVS A)) x) = x) /\
                                       (forall x. termsubst (rename B (FVS A)) (termsubst j x) = x))
                                  ==> (clause A /\ clause C /\ FVS A INTER FVS C = {} /\ B' instance_of C
                                       ==> (exists A1 B1.
                                                A1 SUBSET A /\
                                                B1 SUBSET C /\
                                                ~(A1 = {}) /\
                                                ~(B1 = {}) /\
                                                (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
                                                (forall j.
                                                     ismgu (A1 UNION {~~ l | l IN B1}) j
                                                     ==> resolve p A' B' instance_of
                                                         IMAGE (formsubst j) (A DIFF A1 UNION C DIFF B1))))
                                  ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl) [sufficient18] by DISCH_THEN
                                    (X_CHOOSE_THEN (parse_term "j:num->term") ((o) ASSUME_TAC CONJUNCT1)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, sufficient19;
                                qed by GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
                                  [FUN_EQ_THM; o_THM; I_DEF; BETA_THM], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, hyp9, sufficient18;
                              end;
                              (exists j.
                                   termsubst j o termsubst (rename B (FVS A)) = I /\
                                   termsubst (rename B (FVS A)) o termsubst j = I) /\
                              FVS C INTER FVS A = {}
                              ==> (clause A /\ clause C /\ FVS A INTER FVS C = {} /\ B' instance_of C
                                   ==> (exists A1 B1.
                                            A1 SUBSET A /\
                                            B1 SUBSET C /\
                                            ~(A1 = {}) /\
                                            ~(B1 = {}) /\
                                            (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
                                            (forall j.
                                                 ismgu (A1 UNION {~~ l | l IN B1}) j
                                                 ==> resolve p A' B' instance_of
                                                     IMAGE (formsubst j) (A DIFF A1 UNION C DIFF B1))))
                              ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl) [sufficient16] by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, sufficient17;
                            qed by ASM_REWRITE_TAC [renaming], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, sufficient16;
                            (FINITE (FVS A) /\ clause B
                             ==> renaming (rename B (FVS A)) /\
                                 FVS (IMAGE (formsubst (rename B (FVS A))) B) INTER FVS A = {})
                            ==> (clause A /\
                                 clause C /\
                                 FVS A INTER FVS C = {} /\
                                 A' instance_of A /\
                                 B' instance_of C /\
                                 p IN A' /\
                                 ~~ p IN B' /\
                                 resolve p A' B' = resolve p A' B'
                                 ==> (exists A1 B1.
                                          A1 SUBSET A /\
                                          B1 SUBSET C /\
                                          ~(A1 = {}) /\
                                          ~(B1 = {}) /\
                                          (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
                                          (forall j.
                                               ismgu (A1 UNION {~~ l | l IN B1}) j
                                               ==> resolve p A' B' instance_of
                                                   IMAGE (formsubst j) (A DIFF A1 UNION C DIFF B1))))
                            ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl) [sufficient15] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, first5, second4;
                            (clause A /\
                             clause C /\
                             FVS A INTER FVS C = {} /\
                             A' instance_of A /\
                             B' instance_of C /\
                             p IN A' /\
                             ~~ p IN B' /\
                             resolve p A' B' = resolve p A' B'
                             ==> (exists A1 B1.
                                      A1 SUBSET A /\
                                      B1 SUBSET C /\
                                      ~(A1 = {}) /\
                                      ~(B1 = {}) /\
                                      (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) /\
                                      (forall j.
                                           ismgu (A1 UNION {~~ l | l IN B1}) j
                                           ==> resolve p A' B' instance_of
                                               IMAGE (formsubst j) (A DIFF A1 UNION C DIFF B1))))
                            ==> (exists cl. resproof hyps cl /\ resolve p A' B' instance_of cl) [result] by MP_TAC (SPECL [parse_term "B:form->bool"; parse_term "FVS(A)"] rename), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, fold, sufficient15;
                          qed by SUBS, definition, result;
                        qed by MP_TAC
                          (SPECL
                             [parse_term "A:form->bool";
                             parse_term "IMAGE (formsubst (rename B (FVS A))) B";
                             parse_term "A':form->bool";
                             parse_term "B':form->bool";
                             parse_term "resolve p A' B'";
                             parse_term "p:form"] LIFTING_LEMMA), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient14;
                      end;
                    qed by DISCH_THEN
                      (CONJUNCTS_THEN2
                         (X_CHOOSE_THEN (parse_term "B:form->bool") STRIP_ASSUME_TAC)
                         STRIP_ASSUME_TAC), hyp, hyp2, hyp3, hyp4, sufficient13;
                  end;
                qed by DISCH_THEN
                  (CONJUNCTS_THEN2
                     (X_CHOOSE_THEN (parse_term "A:form->bool") STRIP_ASSUME_TAC) MP_TAC), hyp, hyp2, sufficient12;
              end;
            qed by MAP_EVERY X_GEN_TAC
              [parse_term "p:form";
              parse_term "A':form->bool";
              parse_term "B':form->bool"], hyp, hyp2, sufficient11;
          end;
        qed by MATCH_MP_TAC presproof_INDUCT, sufficient10;
        (forall cl0.
             presproof {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} cl0
             ==> (exists cl. resproof hyps cl /\ cl0 instance_of cl))
        ==> presproof {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} {}
        ==> resproof hyps {} [second9]
        proof
          (exists cl. resproof hyps cl /\ {} instance_of cl) ==> resproof hyps {} [sufficient40] by MESON_TAC [INSTANCE_OF_EMPTY], hyp, hyp2;
          (presproof {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} {}
           ==> (exists cl. resproof hyps cl /\ {} instance_of cl))
          ==> presproof {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} {}
          ==> resproof hyps {} [sufficient39] by MATCH_MP_TAC (TAUT (parse_term "(b ==> c) ==> (a ==> b) ==> (a ==> c)")), sufficient40;
        qed by DISCH_THEN ((o) MP_TAC (SPEC (parse_term "{}:form->bool"))), hyp, hyp2, sufficient39;
      qed by SUBGOAL_THEN
        (parse_term
           "!cl0. presproof {IMAGE (formsubst v) cl | cl,v | cl IN hyps} cl0\n           ==> ?cl. resproof hyps cl /\\ cl0 instance_of cl")
        MP_TAC, hyp, hyp2, first4, second9;
      ((forall cl.
            cl IN {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}
            ==> clause cl)
       ==> presproof {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} {})
      ==> resproof hyps {} [sufficient9] by ANTS_TAC, hyp, hyp2, first3, second3;
    qed by DISCH_THEN
      ((o) MP_TAC
         (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] PRESPROOF_REFUTATION_COMPLETE))), hyp, hyp2, sufficient9;
  qed by SUBGOAL_THEN
    (parse_term
       "~(psatisfiable\n        {interp cl |\n         cl IN {IMAGE(formsubst v) cl | cl,v | cl IN hyps}})")
    MP_TAC, hyp, hyp2, first2, second2;
  ((forall p. p IN IMAGE interp hyps ==> qfree p)
   ==> ~(exists d.
             d psatisfies
             {formsubst v' p | (forall x.
                                    v' x IN
                                    herbase
                                    (functions (IMAGE interp hyps))) /\
                               p IN IMAGE interp hyps}))
  ==> resproof hyps {} [sufficient2] by ANTS_TAC, hyp, first, second;
  ((forall p. p IN IMAGE interp hyps ==> qfree p)
   ==> ((exists M.
             interpretation (language (IMAGE interp hyps)) M /\
             ~(Dom M = ({} :term->bool)) /\
             M satisfies IMAGE interp hyps) <=>
        (exists d.
             d psatisfies
             {formsubst v' p | (forall x.
                                    v' x IN
                                    herbase
                                    (functions (IMAGE interp hyps))) /\
                               p IN IMAGE interp hyps})))
  ==> resproof hyps {} [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC (SPEC (parse_term "IMAGE interp hyps") HERBRAND_THEOREM), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Variant with an explicit "is a resolvent" predicate.                      *)
(* ------------------------------------------------------------------------- *)

let isaresolvent = new_definition
  `isaresolvent cl (cl1,cl2) <=>
        let cl2' = IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 in
        ?ps1 ps2.
            ps1 SUBSET cl1 /\ ps2 SUBSET cl2' /\ ~(ps1 = {}) /\ ~(ps2 = {}) /\
            (?i. Unifies i (ps1 UNION {~~p | p IN ps2})) /\
            let i = mgu (ps1 UNION {~~p | p IN ps2}) in
            cl = IMAGE (formsubst i) ((cl1 DIFF ps1) UNION (cl2' DIFF ps2))`;;

let RESPROOF_RULES = Miz3_inline.prove
 (`!hyps. (!cl. cl IN hyps ==> resproof hyps cl) /\
          (!cl1 cl2 cl.
                resproof hyps cl1 /\ resproof hyps cl2 /\
                isaresolvent cl (cl1,cl2)
                ==> resproof hyps cl)`,
  ("@binding:Logic/resolution.ml:817:4:RESPROOF_RULES:0", {miz|!hyps. ((forall cl. cl IN hyps ==> resproof hyps cl) /\
(forall cl1 cl2 cl.
     resproof hyps cl1 /\
     resproof hyps cl2 /\
     isaresolvent cl (cl1,cl2)
     ==> resproof hyps cl))
proof
  now [sufficient4]
    let i be num->term;
    let ps2 ps1 cl2 cl1 cl be form->bool;
    let hyps be (form->bool)->bool;
    assume resproof hyps cl1 [hyp];
    assume resproof hyps cl2 [hyp2];
    assume ps1 SUBSET cl1 [hyp3];
    assume ps2 SUBSET IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 [hyp4];
    assume ~(ps1 = {}) [hyp5];
    assume ~(ps2 = {}) [hyp6];
    assume Unifies i (ps1 UNION {~~ p | p IN ps2}) [hyp7];
    assume cl =
    IMAGE (formsubst (mgu (ps1 UNION {~~ p | p IN ps2})))
    (cl1 DIFF ps1 UNION
     IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 DIFF ps2) [hyp8];
    thus resproof hyps cl
    proof
      exists cl2'.
          resproof hyps cl1 /\
          resproof hyps cl2' /\
          IMAGE (formsubst (rename cl2' (FVS cl1))) cl2' =
          IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 /\
          ps1 SUBSET cl1 /\
          ps2 SUBSET IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 /\
          ~(ps1 = {}) /\
          ~(ps2 = {}) /\
          (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
          mgu (ps1 UNION {~~ p | p IN ps2}) =
          mgu (ps1 UNION {~~ p | p IN ps2}) [sufficient6]
      proof
        take cl2;
        exists i. Unifies i (ps1 UNION {~~ p | p IN ps2}) [sufficient7] by (EXISTS_TAC `i:num->term` THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient7;
      resproof hyps
      (IMAGE (formsubst (mgu (ps1 UNION {~~ p | p IN ps2})))
      (cl1 DIFF ps1 UNION
       IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 DIFF ps2)) [sufficient5] by MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL resproof_RULES)), sufficient6;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient5;
  end;
  forall hyps cl1 cl2 cl.
      resproof hyps cl1 /\
      resproof hyps cl2 /\
      (exists ps1 ps2.
           ps1 SUBSET cl1 /\
           ps2 SUBSET IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 /\
           ~(ps1 = {}) /\
           ~(ps2 = {}) /\
           (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
           cl =
           IMAGE (formsubst (mgu (ps1 UNION {~~ p | p IN ps2})))
           (cl1 DIFF ps1 UNION
            IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 DIFF ps2))
      ==> resproof hyps cl [sufficient3] by REPEAT STRIP_TAC, sufficient4;
  forall hyps.
      (forall cl. cl IN hyps ==> resproof hyps cl) /\
      (forall cl1 cl2 cl.
           resproof hyps cl1 /\
           resproof hyps cl2 /\
           (exists ps1 ps2.
                ps1 SUBSET cl1 /\
                ps2 SUBSET IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 /\
                ~(ps1 = {}) /\
                ~(ps2 = {}) /\
                (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
                cl =
                IMAGE (formsubst (mgu (ps1 UNION {~~ p | p IN ps2})))
                (cl1 DIFF ps1 UNION
                 IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 DIFF ps2))
           ==> resproof hyps cl) [sufficient2] by REWRITE_TAC [resproof_RULES], sufficient3;
  forall hyps.
      (forall cl. cl IN hyps ==> resproof hyps cl) /\
      (forall cl1 cl2 cl.
           resproof hyps cl1 /\
           resproof hyps cl2 /\
           (let cl2' = IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 in
            exists ps1 ps2.
                ps1 SUBSET cl1 /\
                ps2 SUBSET cl2' /\
                ~(ps1 = {}) /\
                ~(ps2 = {}) /\
                (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
                (let i = mgu (ps1 UNION {~~ p | p IN ps2}) in
                 cl =
                 IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2)))
           ==> resproof hyps cl) [sufficient] by CONV_TAC (TOP_DEPTH_CONV let_CONV), sufficient2;
qed by REWRITE_TAC [isaresolvent], sufficient;
|miz}));;

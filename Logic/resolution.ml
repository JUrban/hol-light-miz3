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
(literal:form->bool)
((Atom:num->(term)list->form) (r:num) (args:(term)list)) /\
(literal:form->bool)
((Not:form->form)
((Atom:num->(term)list->form) (r:num) (args:(term)list))) [1] by MESON_TAC [literal; atom];
|miz}));;

let ATOM = Miz3_inline.prove
 (`atom p <=> ?q l. p = Atom q l`,
  ("@binding:Logic/resolution.ml:26:4:ATOM:0", {miz|parameter p be form;
(atom:form->bool) (p:form) =
(?(q:num) (l:(term)list).
     (p:form) = (Atom:num->(term)list->form) (q:num) (l:(term)list)) [1] by MESON_TAC [atom; form_CASES];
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
  ("@binding:Logic/resolution.ml:66:4:NEGATE_REFL:0", {miz|!(p:form). ~((~~ :form->form) (p:form) = (p:form)) [1] by MESON_TAC [PHOLDS_NEGATE];
|miz}));;

let PHOLDS_ATOM = Miz3_inline.prove
 (`!p d. atom(p) ==> (pholds d p = d(p))`,
  ("@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0", {miz|!(p:form) (d:form->bool).
    (atom:form->bool) (p:form)
    ==> (pholds:(form->bool)->form->bool) (d:form->bool) (p:form) =
        (d:form->bool) (p:form) [1]
proof
  (!(d:form->bool).
       (atom:form->bool) (False:form)
       ==> (pholds:(form->bool)->form->bool) (d:form->bool)
           (False:form) =
           (d:form->bool) (False:form)) /\
  (!(a0:num) (a1:(term)list) (d:form->bool).
       (atom:form->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))
       ==> (pholds:(form->bool)->form->bool) (d:form->bool)
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
           (d:form->bool)
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       (!(d:form->bool).
            (atom:form->bool) (a0:form)
            ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                (a0:form) =
                (d:form->bool) (a0:form)) /\
       (!(d:form->bool).
            (atom:form->bool) (a1:form)
            ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                (a1:form) =
                (d:form->bool) (a1:form))
       ==> (!(d:form->bool).
                (atom:form->bool) ((a0:form) --> (a1:form))
                ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                    ((a0:form) --> (a1:form)) =
                    (d:form->bool) ((a0:form) --> (a1:form)))) /\
  (!(a0:num) (a1:form).
       (!(d:form->bool).
            (atom:form->bool) (a1:form)
            ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                (a1:form) =
                (d:form->bool) (a1:form))
       ==> (!(d:form->bool).
                (atom:form->bool)
                ((!! :num->form->form) (a0:num) (a1:form))
                ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                    ((!! :num->form->form) (a0:num) (a1:form)) =
                    (d:form->bool)
                    ((!! :num->form->form) (a0:num) (a1:form)))) [2]
    by REWRITE_TAC [atom; pholds];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),2;
|miz}));;

let NEGATE_NEGATE = Miz3_inline.prove
 (`!p. literal p ==> (~~(~~p) = p)`,
  ("@binding:Logic/resolution.ml:74:4:NEGATE_NEGATE:0", {miz|!(p:form).
    (literal:form->bool) (p:form)
    ==> (~~ :form->form) ((~~ :form->form) (p:form)) = (p:form) [1]
proof
  !(p:form).
      (atom:form->bool) (p:form)
      ==> (~~ :form->form) ((~~ :form->form) (p:form)) = (p:form) [2]
  proof
    let p be form;
    assume (atom:form->bool) (p:form) [3];
    (~~ :form->form) ((~~ :form->form) (p:form)) = (p:form) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [NEGATE_ATOM; NEGATE_NEG]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  !(q:form) (p:form).
      (p:form) = (Not:form->form) (q:form)
      ==> (atom:form->bool) (q:form)
      ==> (~~ :form->form) ((~~ :form->form) (p:form)) = (p:form) [5]
  proof
    let q p be form;
    assume (p:form) = (Not:form->form) (q:form) [6];
    assume (atom:form->bool) (q:form) [7];
    (~~ :form->form) ((~~ :form->form) ((Not:form->form) (q:form))) =
    (Not:form->form) (q:form) [8]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [NEGATE_ATOM; NEGATE_NEG]),7,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),7,6,8;
  !(p:form).
      (atom:form->bool) (p:form) \/
      (?(q:form).
           (atom:form->bool) (q:form) /\
           (p:form) = (Not:form->form) (q:form))
      ==> (~~ :form->form) ((~~ :form->form) (p:form)) = (p:form) [9]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [literal]),9;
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
  ("@binding:Logic/resolution.ml:116:4:PRESPROOF_MONO:0", {miz|!(hyps1:(form->bool)->bool) (hyps2:(form->bool)->bool) (c:form->bool).
    (presproof:((form->bool)->bool)->(form->bool)->bool)
    (hyps1:(form->bool)->bool)
    (c:form->bool) /\
    (hyps1:(form->bool)->bool) SUBSET (hyps2:(form->bool)->bool)
    ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
        (hyps2:(form->bool)->bool)
        (c:form->bool) [1]
proof
  let hyps1 be (form->bool)->bool;
  (!(cl:form->bool).
       (cl:form->bool) IN (hyps1:(form->bool)->bool)
       ==> (!(hyps2:(form->bool)->bool).
                (hyps1:(form->bool)->bool) SUBSET
                (hyps2:(form->bool)->bool)
                ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                    (hyps2:(form->bool)->bool)
                    (cl:form->bool))) /\
  (!(p:form) (cl1:form->bool) (cl2:form->bool).
       (!(hyps2:(form->bool)->bool).
            (hyps1:(form->bool)->bool) SUBSET
            (hyps2:(form->bool)->bool)
            ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                (hyps2:(form->bool)->bool)
                (cl1:form->bool)) /\
       (!(hyps2:(form->bool)->bool).
            (hyps1:(form->bool)->bool) SUBSET
            (hyps2:(form->bool)->bool)
            ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                (hyps2:(form->bool)->bool)
                (cl2:form->bool)) /\
       (p:form) IN (cl1:form->bool) /\
       (~~ :form->form) (p:form) IN (cl2:form->bool)
       ==> (!(hyps2:(form->bool)->bool).
                (hyps1:(form->bool)->bool) SUBSET
                (hyps2:(form->bool)->bool)
                ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                    (hyps2:(form->bool)->bool)
                    ((resolve:form->(form->bool)->(form->bool)->form->bool)
                     (p:form)
                     (cl1:form->bool)
                    (cl2:form->bool)))) [2]
    by MESON_TAC [presproof_RULES; SUBSET];
  !(c:form->bool).
      (presproof:((form->bool)->bool)->(form->bool)->bool)
      (hyps1:(form->bool)->bool)
      (c:form->bool)
      ==> (!(hyps2:(form->bool)->bool).
               (hyps1:(form->bool)->bool) SUBSET
               (hyps2:(form->bool)->bool)
               ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                   (hyps2:(form->bool)->bool)
                   (c:form->bool)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC presproof_INDUCT),2;
  !(c:form->bool) (hyps2:(form->bool)->bool).
      (presproof:((form->bool)->bool)->(form->bool)->bool)
      (hyps1:(form->bool)->bool)
      (c:form->bool) /\
      (hyps1:(form->bool)->bool) SUBSET (hyps2:(form->bool)->bool)
      ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
          (hyps2:(form->bool)->bool)
          (c:form->bool) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [SWAP_FORALL_THM]),4;
|miz}));;

let PRESPROOF_TRANS = Miz3_inline.prove
 (`!hyps hyps' c.
        (!c'. c' IN hyps' ==> presproof hyps c') /\ presproof hyps' c
        ==> presproof hyps c`,
  ("@binding:Logic/resolution.ml:123:4:PRESPROOF_TRANS:0", {miz|!(hyps:(form->bool)->bool) (hyps':(form->bool)->bool) (c:form->bool).
    (!(c':form->bool).
         (c':form->bool) IN (hyps':(form->bool)->bool)
         ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
             (hyps:(form->bool)->bool)
             (c':form->bool)) /\
    (presproof:((form->bool)->bool)->(form->bool)->bool)
    (hyps':(form->bool)->bool)
    (c:form->bool)
    ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
        (hyps:(form->bool)->bool)
        (c:form->bool) [1]
proof
  !(hyps':(form->bool)->bool) (hyps:(form->bool)->bool) (c:form->bool).
      (!(c':form->bool).
           (c':form->bool) IN (hyps':(form->bool)->bool)
           ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
               (hyps:(form->bool)->bool)
               (c':form->bool)) /\
      (presproof:((form->bool)->bool)->(form->bool)->bool)
      (hyps':(form->bool)->bool)
      (c:form->bool)
      ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
          (hyps:(form->bool)->bool)
          (c:form->bool) [2]
  proof
    let hyps' be (form->bool)->bool;
    (!(cl:form->bool).
     (cl:form->bool) IN (hyps':(form->bool)->bool)
     ==> (!(hyps:(form->bool)->bool).
              (!(c':form->bool).
                   (c':form->bool) IN (hyps':(form->bool)->bool)
                   ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                       (hyps:(form->bool)->bool)
                       (c':form->bool))
              ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                  (hyps:(form->bool)->bool)
                  (cl:form->bool))) /\
    (!(p:form) (cl1:form->bool) (cl2:form->bool).
     (!(hyps:(form->bool)->bool).
          (!(c':form->bool).
               (c':form->bool) IN (hyps':(form->bool)->bool)
               ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                   (hyps:(form->bool)->bool)
                   (c':form->bool))
          ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
              (hyps:(form->bool)->bool)
              (cl1:form->bool)) /\
     (!(hyps:(form->bool)->bool).
          (!(c':form->bool).
               (c':form->bool) IN (hyps':(form->bool)->bool)
               ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                   (hyps:(form->bool)->bool)
                   (c':form->bool))
          ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
              (hyps:(form->bool)->bool)
              (cl2:form->bool)) /\
     (p:form) IN (cl1:form->bool) /\
     (~~ :form->form) (p:form) IN (cl2:form->bool)
     ==> (!(hyps:(form->bool)->bool).
              (!(c':form->bool).
                   (c':form->bool) IN (hyps':(form->bool)->bool)
                   ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                       (hyps:(form->bool)->bool)
                       (c':form->bool))
              ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                  (hyps:(form->bool)->bool)
                  ((resolve:form->(form->bool)->(form->bool)->form->bool)
                   (p:form)
                   (cl1:form->bool)
                  (cl2:form->bool)))) [3] by MESON_TAC [presproof_RULES];
    !(c:form->bool).
        (presproof:((form->bool)->bool)->(form->bool)->bool)
        (hyps':(form->bool)->bool)
        (c:form->bool)
        ==> (!(hyps:(form->bool)->bool).
                 (!(c':form->bool).
                      (c':form->bool) IN (hyps':(form->bool)->bool)
                      ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                          (hyps:(form->bool)->bool)
                          (c':form->bool))
                 ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                     (hyps:(form->bool)->bool)
                     (c:form->bool)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC presproof_INDUCT),3;
    !(c:form->bool) (hyps:(form->bool)->bool).
        (presproof:((form->bool)->bool)->(form->bool)->bool)
        (hyps':(form->bool)->bool)
        (c:form->bool)
        ==> (!(c':form->bool).
                 (c':form->bool) IN (hyps':(form->bool)->bool)
                 ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                     (hyps:(form->bool)->bool)
                     (c':form->bool))
        ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
            (hyps:(form->bool)->bool)
            (c:form->bool) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),4;
    !(hyps:(form->bool)->bool) (c:form->bool).
        (presproof:((form->bool)->bool)->(form->bool)->bool)
        (hyps':(form->bool)->bool)
        (c:form->bool)
        ==> (!(c':form->bool).
                 (c':form->bool) IN (hyps':(form->bool)->bool)
                 ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                     (hyps:(form->bool)->bool)
                     (c':form->bool))
        ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
            (hyps:(form->bool)->bool)
            (c:form->bool) [6]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [IMP_CONJ_ALT]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [SWAP_FORALL_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let IMAGE_CLAUSE = Miz3_inline.prove
 (`{interp cl | cl IN hyps} = IMAGE interp hyps`,
  ("@binding:Logic/resolution.ml:136:4:IMAGE_CLAUSE:0", {miz|parameter hyps be (form->bool)->bool;
{(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                               (hyps:(form->bool)->bool)} =
(IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
(interp:(form->bool)->form)
(hyps:(form->bool)->bool) [1] by REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_IMAGE; CONJ_ACI];
|miz}));;

let PHOLDS_INTERP = Miz3_inline.prove
 (`!cl d. FINITE cl ==> (pholds d (interp cl) <=> ?p. p IN cl /\ pholds d p)`,
  ("@binding:Logic/resolution.ml:140:4:PHOLDS_INTERP:0", {miz|!(cl:form->bool) (d:form->bool).
    (FINITE:(form->bool)->bool) (cl:form->bool)
    ==> (pholds:(form->bool)->form->bool) (d:form->bool)
        ((interp:(form->bool)->form) (cl:form->bool)) =
        (?(p:form).
             (p:form) IN (cl:form->bool) /\
             (pholds:(form->bool)->form->bool) (d:form->bool) (p:form)) [1]
proof
  let cl d be form->bool;
  assume (FINITE:(form->bool)->bool) (cl:form->bool) [2];
  (pholds:(form->bool)->form->bool) (d:form->bool)
  ((ITLIST:(form->form->form)->(form)list->form->form)
   ((||):form->form->form)
   []
  (False:form)) =
  (?(p:form).
       (p:form) IN (set_of_list:(form)list->form->bool) [] /\
       (pholds:(form->bool)->form->bool) (d:form->bool) (p:form)) [3]
    from REWRITE_TAC [ITLIST; PHOLDS; set_of_list; NOT_IN_EMPTY];
  !(h:form) (t:(form)list).
      (pholds:(form->bool)->form->bool) (d:form->bool)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((||):form->form->form)
       (t:(form)list)
      (False:form)) =
      (?(p:form).
           (p:form) IN
           (set_of_list:(form)list->form->bool) (t:(form)list) /\
           (pholds:(form->bool)->form->bool) (d:form->bool) (p:form))
      ==> (pholds:(form->bool)->form->bool) (d:form->bool)
          ((ITLIST:(form->form->form)->(form)list->form->form)
           ((||):form->form->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           (t:(form)list))
          (False:form)) =
          (?(p:form).
               (p:form) IN
               (set_of_list:(form)list->form->bool)
               ((CONS:form->(form)list->(form)list) (h:form)
               (t:(form)list)) /\
               (pholds:(form->bool)->form->bool) (d:form->bool)
               (p:form)) [4]
  proof
    let h be form;
    let t be (form)list;
    assume (pholds:(form->bool)->form->bool) (d:form->bool)
           ((ITLIST:(form->form->form)->(form)list->form->form)
            ((||):form->form->form)
            (t:(form)list)
           (False:form)) =
           (?(p:form).
                (p:form) IN
                (set_of_list:(form)list->form->bool) (t:(form)list) /\
                (pholds:(form->bool)->form->bool) (d:form->bool)
                (p:form)) [5];
    ((pholds:(form->bool)->form->bool) (d:form->bool) (h:form) \/
     (?(p:form).
          (p:form) IN
          (set_of_list:(form)list->form->bool) (t:(form)list) /\
          (pholds:(form->bool)->form->bool) (d:form->bool) (p:form))) =
    (?(p:form).
         ((p:form) = (h:form) \/
          (p:form) IN
          (set_of_list:(form)list->form->bool) (t:(form)list)) /\
         (pholds:(form->bool)->form->bool) (d:form->bool) (p:form)) [6]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),5;
    ((pholds:(form->bool)->form->bool) (d:form->bool) (h:form) \/
     (pholds:(form->bool)->form->bool) (d:form->bool)
     ((ITLIST:(form->form->form)->(form)list->form->form)
      ((||):form->form->form)
      (t:(form)list)
     (False:form))) =
    (?(p:form).
         (p:form) IN
         (h:form) INSERT
         (set_of_list:(form)list->form->bool) (t:(form)list) /\
         (pholds:(form->bool)->form->bool) (d:form->bool) (p:form)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [IN_INSERT]),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ITLIST; PHOLDS; set_of_list; NOT_IN_EMPTY]),5,7;
  !(l:(form)list).
      (pholds:(form->bool)->form->bool) (d:form->bool)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((||):form->form->form)
       (l:(form)list)
      (False:form)) =
      (?(p:form).
           (p:form) IN
           (set_of_list:(form)list->form->bool) (l:(form)list) /\
           (pholds:(form->bool)->form->bool) (d:form->bool) (p:form)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
  (pholds:(form->bool)->form->bool) (d:form->bool)
  ((ITLIST:(form->form->form)->(form)list->form->form)
   ((||):form->form->form)
   ((list_of_set:(form->bool)->(form)list) (cl:form->bool))
  (False:form)) =
  (?(p:form).
       (p:form) IN
       (set_of_list:(form)list->form->bool)
       ((list_of_set:(form->bool)->(form)list) (cl:form->bool)) /\
       (pholds:(form->bool)->form->bool) (d:form->bool) (p:form)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC
  ((parse_term "list_of_set(cl:form->bool)"), (parse_term "l:form list"))),8;
  (pholds:(form->bool)->form->bool) (d:form->bool)
  ((ITLIST:(form->form->form)->(form)list->form->form)
   ((||):form->form->form)
   ((list_of_set:(form->bool)->(form)list) (cl:form->bool))
  (False:form)) =
  (?(p:form).
       (p:form) IN (cl:form->bool) /\
       (pholds:(form->bool)->form->bool) (d:form->bool) (p:form)) [10] by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  (fun th ->
     GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV)
       [GSYM (CONJUNCT1 (MATCH_MP LIST_OF_SET_PROPERTIES th))])),2,9;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [interp]),2,10;
|miz}));;

let HOLDS_INTERP = Miz3_inline.prove
 (`!cl M v. FINITE cl
            ==> (holds M v (interp cl) <=> ?p. p IN cl /\ holds M v p)`,
  ("@binding:Logic/resolution.ml:150:4:HOLDS_INTERP:0", {miz|!(cl:form->bool) (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)) 
    (v:num->?214107).
    (FINITE:(form->bool)->bool) (cl:form->bool)
    ==> (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
        (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
        (v:num->?214107)
        ((interp:(form->bool)->form) (cl:form->bool)) =
        (?(p:form).
             (p:form) IN (cl:form->bool) /\
             (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
             (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
             (v:num->?214107)
             (p:form)) [1]
proof
  let cl be form->bool;
  let M be (?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool);
  let v be num->?214107;
  assume (FINITE:(form->bool)->bool) (cl:form->bool) [2];
  (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
  (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
  (v:num->?214107)
  ((ITLIST:(form->form->form)->(form)list->form->form)
   ((||):form->form->form)
   []
  (False:form)) =
  (?(p:form).
       (p:form) IN (set_of_list:(form)list->form->bool) [] /\
       (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
       (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
       (v:num->?214107)
       (p:form)) [3]
    from REWRITE_TAC [ITLIST; HOLDS; set_of_list; NOT_IN_EMPTY];
  !(h:form) (t:(form)list).
      (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
      (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
      (v:num->?214107)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((||):form->form->form)
       (t:(form)list)
      (False:form)) =
      (?(p:form).
           (p:form) IN
           (set_of_list:(form)list->form->bool) (t:(form)list) /\
           (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
           (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
           (v:num->?214107)
           (p:form))
      ==> (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
          (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
          (v:num->?214107)
          ((ITLIST:(form->form->form)->(form)list->form->form)
           ((||):form->form->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           (t:(form)list))
          (False:form)) =
          (?(p:form).
               (p:form) IN
               (set_of_list:(form)list->form->bool)
               ((CONS:form->(form)list->(form)list) (h:form)
               (t:(form)list)) /\
               (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
               (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
               (v:num->?214107)
               (p:form)) [4]
  proof
    let h be form;
    let t be (form)list;
    assume (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
           (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
           (v:num->?214107)
           ((ITLIST:(form->form->form)->(form)list->form->form)
            ((||):form->form->form)
            (t:(form)list)
           (False:form)) =
           (?(p:form).
                (p:form) IN
                (set_of_list:(form)list->form->bool) (t:(form)list) /\
                (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
                (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
                (v:num->?214107)
                (p:form)) [5];
    ((holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
     (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
     (v:num->?214107)
     (h:form) \/
     (?(p:form).
          (p:form) IN
          (set_of_list:(form)list->form->bool) (t:(form)list) /\
          (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
          (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
          (v:num->?214107)
          (p:form))) =
    (?(p:form).
         ((p:form) = (h:form) \/
          (p:form) IN
          (set_of_list:(form)list->form->bool) (t:(form)list)) /\
         (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
         (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
         (v:num->?214107)
         (p:form)) [6] by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),5;
    ((holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
     (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
     (v:num->?214107)
     (h:form) \/
     (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
     (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
     (v:num->?214107)
     ((ITLIST:(form->form->form)->(form)list->form->form)
      ((||):form->form->form)
      (t:(form)list)
     (False:form))) =
    (?(p:form).
         (p:form) IN
         (h:form) INSERT
         (set_of_list:(form)list->form->bool) (t:(form)list) /\
         (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
         (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
         (v:num->?214107)
         (p:form)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [IN_INSERT]),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ITLIST; HOLDS; set_of_list; NOT_IN_EMPTY]),5,7;
  !(l:(form)list).
      (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
      (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
      (v:num->?214107)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((||):form->form->form)
       (l:(form)list)
      (False:form)) =
      (?(p:form).
           (p:form) IN
           (set_of_list:(form)list->form->bool) (l:(form)list) /\
           (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
           (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
           (v:num->?214107)
           (p:form)) [8] by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
  (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
  (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
  (v:num->?214107)
  ((ITLIST:(form->form->form)->(form)list->form->form)
   ((||):form->form->form)
   ((list_of_set:(form->bool)->(form)list) (cl:form->bool))
  (False:form)) =
  (?(p:form).
       (p:form) IN
       (set_of_list:(form)list->form->bool)
       ((list_of_set:(form->bool)->(form)list) (cl:form->bool)) /\
       (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
       (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
       (v:num->?214107)
       (p:form)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC
  ((parse_term "list_of_set(cl:form->bool)"), (parse_term "l:form list"))),8;
  (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
  (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
  (v:num->?214107)
  ((ITLIST:(form->form->form)->(form)list->form->form)
   ((||):form->form->form)
   ((list_of_set:(form->bool)->(form)list) (cl:form->bool))
  (False:form)) =
  (?(p:form).
       (p:form) IN (cl:form->bool) /\
       (holds:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool)->(num->?214107)->form->bool)
       (M:(?214107->bool)#(num->(?214107)list->?214107)#(num->(?214107)list->bool))
       (v:num->?214107)
       (p:form)) [10] by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  (fun th ->
     GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV)
       [GSYM (CONJUNCT1 (MATCH_MP LIST_OF_SET_PROPERTIES th))])),2,9;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [interp]),2,10;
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
(FINITE:((form->bool)->bool)->bool) (hyps:(form->bool)->bool) /\
(!(cl:form->bool).
     (cl:form->bool) IN (hyps:(form->bool)->bool)
     ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
~(psatisfiable:(form->bool)->bool)
 {(interp:(form->bool)->form) (cl:form->bool) | 
 (cl:form->bool) IN
 (hyps:(form->bool)->bool)}
==> (presproof:((form->bool)->bool)->(form->bool)->bool)
    (hyps:(form->bool)->bool)
    {} [1]
proof
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> (!(hyps:(form->bool)->bool).
                (FINITE:((form->bool)->bool)->bool)
                (hyps:(form->bool)->bool) /\
                (CARD:(form->bool)->num)
                (
                (UNIONS:((form->bool)->bool)->form->bool)
                (hyps:(form->bool)->bool)) =
                (m:num) /\
                (!(cl:form->bool).
                (cl:form->bool) IN (hyps:(form->bool)->bool)
                ==> 
                (clause:(form->bool)->bool) (cl:form->bool)) /\
                ~
                (psatisfiable:(form->bool)->bool)
                (
                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
                (hyps:(form->bool)->bool))
                ==> 
                (presproof:((form->bool)->bool)->(form->bool)->bool)
                (hyps:(form->bool)->bool)
                {}))
      ==> (!(hyps:(form->bool)->bool).
               (FINITE:((form->bool)->bool)->bool)
               (hyps:(form->bool)->bool) /\
               (CARD:(form->bool)->num)
               ((UNIONS:((form->bool)->bool)->form->bool)
               (hyps:(form->bool)->bool)) =
               (n:num) /\
               (!(cl:form->bool).
                (cl:form->bool) IN (hyps:(form->bool)->bool)
                ==> 
                (clause:(form->bool)->bool) (cl:form->bool)) /\
               ~(psatisfiable:(form->bool)->bool)
                (
                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
                (hyps:(form->bool)->bool))
               ==> 
               (presproof:((form->bool)->bool)->(form->bool)->bool)
               (hyps:(form->bool)->bool)
               {}) [2]
  proof
    let n be num;
    (!(m:num).
         (m:num) < (n:num)
         ==> (!(hyps:(form->bool)->bool).
                  (FINITE:((form->bool)->bool)->bool)
                  (hyps:(form->bool)->bool) /\
                  (CARD:(form->bool)->num)
                  (
                  (UNIONS:((form->bool)->bool)->form->bool)
                  (hyps:(form->bool)->bool)) =
                  (m:num) /\
                  (!(cl:form->bool).
                  (cl:form->bool) IN (hyps:(form->bool)->bool)
                  ==> 
                  (clause:(form->bool)->bool) (cl:form->bool)) /\
                  ~
                  (psatisfiable:(form->bool)->bool)
                  (
                  (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                  (hyps:(form->bool)->bool))
                  ==> 
                  (presproof:((form->bool)->bool)->(form->bool)->bool)
                  (hyps:(form->bool)->bool)
                  {}))
    ==> (!(hyps:(form->bool)->bool).
             (FINITE:((form->bool)->bool)->bool)
             (hyps:(form->bool)->bool) /\
             (CARD:(form->bool)->num)
             ((UNIONS:((form->bool)->bool)->form->bool)
             (hyps:(form->bool)->bool)) =
             (n:num) /\
             (!(cl:form->bool).
                  (cl:form->bool) IN (hyps:(form->bool)->bool)
                  ==> 
                  (clause:(form->bool)->bool) (cl:form->bool)) /\
             ~(psatisfiable:(form->bool)->bool)
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (hyps:(form->bool)->bool))
             ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                 (hyps:(form->bool)->bool)
                 {}) [3]
    proof
      assume !(m:num).
                 (m:num) < (n:num)
                 ==> (!(hyps:(form->bool)->bool).
                          (FINITE:((form->bool)->bool)->bool)
                          (hyps:(form->bool)->bool) /\
                          (CARD:(form->bool)->num)
                          ((UNIONS:((form->bool)->bool)->form->bool)
                          (hyps:(form->bool)->bool)) =
                          (m:num) /\
                          (!(cl:form->bool).
                             (cl:form->bool) IN
                             (hyps:(form->bool)->bool)
                             ==> 
                             (clause:(form->bool)->bool)
                             (cl:form->bool)) /\
                          ~(psatisfiable:(form->bool)->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (hyps:(form->bool)->bool))
                          ==> 
                          (presproof:((form->bool)->bool)->(form->bool)->bool)
                          (hyps:(form->bool)->bool)
                          {}) [4];
      !(hyps:(form->bool)->bool).
          (FINITE:((form->bool)->bool)->bool) (hyps:(form->bool)->bool) /\
          (CARD:(form->bool)->num)
          ((UNIONS:((form->bool)->bool)->form->bool)
          (hyps:(form->bool)->bool)) =
          (n:num) /\
          (!(cl:form->bool).
               (cl:form->bool) IN (hyps:(form->bool)->bool)
               ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
          ~(psatisfiable:(form->bool)->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (hyps:(form->bool)->bool))
          ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
              (hyps:(form->bool)->bool)
              {} [5]
      proof
        let hyps be (form->bool)->bool;
        {} IN (hyps:(form->bool)->bool)
        ==> (FINITE:((form->bool)->bool)->bool)
            (hyps:(form->bool)->bool) /\
            (CARD:(form->bool)->num)
            ((UNIONS:((form->bool)->bool)->form->bool)
            (hyps:(form->bool)->bool)) =
            (n:num) /\
            (!(cl:form->bool).
                 (cl:form->bool) IN (hyps:(form->bool)->bool)
                 ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
            ~(psatisfiable:(form->bool)->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (hyps:(form->bool)->bool))
        ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
            (hyps:(form->bool)->bool)
            {} [6]
        proof
          assume {} IN (hyps:(form->bool)->bool) [7];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [presproof_RULES]),4,7;
        ~({} IN (hyps:(form->bool)->bool))
        ==> (FINITE:((form->bool)->bool)->bool)
            (hyps:(form->bool)->bool) /\
            (CARD:(form->bool)->num)
            ((UNIONS:((form->bool)->bool)->form->bool)
            (hyps:(form->bool)->bool)) =
            (n:num) /\
            (!(cl:form->bool).
                 (cl:form->bool) IN (hyps:(form->bool)->bool)
                 ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
            ~(psatisfiable:(form->bool)->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (hyps:(form->bool)->bool))
        ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
            (hyps:(form->bool)->bool)
            {} [8]
        proof
          assume ~({} IN (hyps:(form->bool)->bool)) [9];
          (hyps:(form->bool)->bool) = {}
          ==> (FINITE:((form->bool)->bool)->bool)
              (hyps:(form->bool)->bool) /\
              (CARD:(form->bool)->num)
              ((UNIONS:((form->bool)->bool)->form->bool)
              (hyps:(form->bool)->bool)) =
              (n:num) /\
              (!(cl:form->bool).
                   (cl:form->bool) IN (hyps:(form->bool)->bool)
                   ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
              ~(psatisfiable:(form->bool)->bool)
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (hyps:(form->bool)->bool))
          ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
              (hyps:(form->bool)->bool)
              {} [10]
          proof
            assume (hyps:(form->bool)->bool) = {} [11];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [psatisfiable; IMAGE_CLAUSES; NOT_IN_EMPTY]),4,9,11;
          ~((hyps:(form->bool)->bool) = {})
          ==> (FINITE:((form->bool)->bool)->bool)
              (hyps:(form->bool)->bool) /\
              (CARD:(form->bool)->num)
              ((UNIONS:((form->bool)->bool)->form->bool)
              (hyps:(form->bool)->bool)) =
              (n:num) /\
              (!(cl:form->bool).
                   (cl:form->bool) IN (hyps:(form->bool)->bool)
                   ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
              ~(psatisfiable:(form->bool)->bool)
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (hyps:(form->bool)->bool))
          ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
              (hyps:(form->bool)->bool)
              {} [12]
          proof
            assume ~((hyps:(form->bool)->bool) = {}) [13];
            ~(psatisfiable:(form->bool)->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (hyps:(form->bool)->bool))
            ==> (!(cl:form->bool).
                     (cl:form->bool) IN (hyps:(form->bool)->bool)
                     ==> (clause:(form->bool)->bool) (cl:form->bool))
            ==> (CARD:(form->bool)->num)
                ((UNIONS:((form->bool)->bool)->form->bool)
                (hyps:(form->bool)->bool)) =
                (n:num)
            ==> (FINITE:((form->bool)->bool)->bool)
                (hyps:(form->bool)->bool)
            ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                (hyps:(form->bool)->bool)
                {} [14]
            proof
              assume ~(psatisfiable:(form->bool)->bool)
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (hyps:(form->bool)->bool)) [15];
              assume !(cl:form->bool).
                         (cl:form->bool) IN (hyps:(form->bool)->bool)
                         ==> (clause:(form->bool)->bool)
                             (cl:form->bool) [16];
              assume (CARD:(form->bool)->num)
                     ((UNIONS:((form->bool)->bool)->form->bool)
                     (hyps:(form->bool)->bool)) =
                     (n:num) [17];
              assume (FINITE:((form->bool)->bool)->bool)
                     (hyps:(form->bool)->bool) [18];
              (FINITE:(form->bool)->bool)
              ((UNIONS:((form->bool)->bool)->form->bool)
              (hyps:(form->bool)->bool)) [19]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause; FINITE_UNIONS]),4,9,13,18,17,16,15;
              (FINITE:(form->bool)->bool)
              ((UNIONS:((form->bool)->bool)->form->bool)
              (hyps:(form->bool)->bool))
              ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                  (hyps:(form->bool)->bool)
                  {} [20]
              proof
                assume (FINITE:(form->bool)->bool)
                       ((UNIONS:((form->bool)->bool)->form->bool)
                       (hyps:(form->bool)->bool)) [21];
                (!(p:form).
                     (literal:form->bool) (p:form)
                     ==> (!(t:form->bool).
                              (t:form->bool) IN
                              (hyps:(form->bool)->bool)
                              ==> ~
                              ((p:form) IN (t:form->bool))) \/
                         (!(t:form->bool).
                              (t:form->bool) IN
                              (hyps:(form->bool)->bool)
                              ==> ~
                              ((~~ :form->form) (p:form) IN
                               (t:form->bool))))
                ==> (F:bool) [22]
                proof
                  assume !(p:form).
                             (literal:form->bool) (p:form)
                             ==> (!(t:form->bool).
                                      (t:form->bool) IN
                                      (hyps:(form->bool)->bool)
                                      ==> ~
                                      ((p:form) IN (t:form->bool))) \/
                                 (!(t:form->bool).
                                      (t:form->bool) IN
                                      (hyps:(form->bool)->bool)
                                      ==> ~
                                      ((~~ :form->form) (p:form) IN
                                       (t:form->bool))) [23];
                  !(p:form) (x:form->bool).
                      (p:form) =
                      (interp:(form->bool)->form) (x:form->bool) /\
                      (x:form->bool) IN (hyps:(form->bool)->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (\(p:form).
                               (p:form) IN
                               (UNIONS:((form->bool)->bool)->form->bool)
                               (hyps:(form->bool)->bool))
                          (p:form) [24]
                  proof
                    let p be form;
                    !(cl:form->bool).
                        (p:form) =
                        (interp:(form->bool)->form) (cl:form->bool) /\
                        (cl:form->bool) IN (hyps:(form->bool)->bool)
                        ==> (pholds:(form->bool)->form->bool)
                            (\(p:form).
                                 (p:form) IN
                                 (UNIONS:((form->bool)->bool)->form->bool)
                                 (hyps:(form->bool)->bool))
                            (p:form) [25]
                    proof
                      let cl be form->bool;
                      (cl:form->bool) IN (hyps:(form->bool)->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (\(p:form).
                               (p:form) IN
                               (UNIONS:((form->bool)->bool)->form->bool)
                               (hyps:(form->bool)->bool))
                          ((interp:(form->bool)->form) (cl:form->bool)) [26]
                      proof
                        assume (cl:form->bool) IN
                               (hyps:(form->bool)->bool) [27];
                        (FINITE:(form->bool)->bool) (cl:form->bool) [28]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),4,9,13,18,17,16,15,21,23,27;
                        (FINITE:(form->bool)->bool) (cl:form->bool)
                        ==> (pholds:(form->bool)->form->bool)
                            (\(p:form).
                                 (p:form) IN
                                 (UNIONS:((form->bool)->bool)->form->bool)
                                 (hyps:(form->bool)->bool))
                            ((interp:(form->bool)->form)
                            (cl:form->bool)) [29]
                        proof
                          assume (FINITE:(form->bool)->bool)
                                 (cl:form->bool) [30];
                          ?(p:form). (p:form) IN (cl:form->bool) [31]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [EXTENSION; NOT_IN_EMPTY]),4,9,13,18,17,16,15,21,23,27,30;
                          !(q:form).
                              (q:form) IN (cl:form->bool)
                              ==> (q:form) IN (cl:form->bool) /\
                                  (pholds:(form->bool)->form->bool)
                                  (\(p:form).
                                       (p:form) IN
                                       (UNIONS:((form->bool)->bool)->form->bool)
                                       (hyps:(form->bool)->bool))
                                  (q:form) [32]
                          proof
                            let q be form;
                            (q:form) IN (cl:form->bool)
                            ==> (q:form) IN (cl:form->bool) /\
                                (pholds:(form->bool)->form->bool)
                                (\(p:form).
                                     (p:form) IN
                                     (UNIONS:((form->bool)->bool)->form->bool)
                                     (hyps:(form->bool)->bool))
                                (q:form) [33]
                            proof
                              assume (q:form) IN (cl:form->bool) [34];
                              (literal:form->bool) (q:form) [35]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),4,9,13,18,17,16,15,21,23,27,30,34;
                              (atom:form->bool) (q:form)
                              ==> (q:form) IN (cl:form->bool) /\
                                  (pholds:(form->bool)->form->bool)
                                  (\(p:form).
                                       (p:form) IN
                                       (UNIONS:((form->bool)->bool)->form->bool)
                                       (hyps:(form->bool)->bool))
                                  (q:form) [36]
                              proof
                                assume (atom:form->bool) (q:form) [37];
                                (q:form) IN
                                (UNIONS:((form->bool)->bool)->form->bool)
                                (hyps:(form->bool)->bool) [38]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_UNIONS; NEGATE_ATOM; literal]),4,9,13,18,17,16,15,21,23,27,30,34,37;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),4,9,13,18,17,16,15,21,23,27,30,34,37,38;
                              !(q':form).
                                  (q:form) = (Not:form->form) (q':form)
                                  ==> (atom:form->bool) (q':form)
                                  ==> (q:form) IN (cl:form->bool) /\
                                      (pholds:(form->bool)->form->bool)
                                      (\(p:form).
                                           (p:form) IN
                                           (UNIONS:((form->bool)->bool)->form->bool)
                                           (hyps:(form->bool)->bool))
                                      (q:form) [39]
                              proof
                                let q' be form;
                                assume (q:form) =
                                       (Not:form->form) (q':form) [40];
                                assume (atom:form->bool) (q':form) [41];
                                ~((q':form) IN
                                  (UNIONS:((form->bool)->bool)->form->bool)
                                  (hyps:(form->bool)->bool)) [42]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_UNIONS; NEGATE_ATOM; literal]),4,9,13,18,17,16,15,21,23,27,30,34,41,40;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),4,9,13,18,17,16,15,21,23,27,30,34,41,40,42;
                              (atom:form->bool) (q:form) \/
                              (?(q':form).
                                   (atom:form->bool) (q':form) /\
                                   (q:form) =
                                   (Not:form->form) (q':form))
                              ==> (q:form) IN (cl:form->bool) /\
                                  (pholds:(form->bool)->form->bool)
                                  (\(p:form).
                                       (p:form) IN
                                       (UNIONS:((form->bool)->bool)->form->bool)
                                       (hyps:(form->bool)->bool))
                                  (q:form) [43]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),4,9,13,18,17,16,15,21,23,27,30,34,36,39;
                              (literal:form->bool) (q:form)
                              ==> (q:form) IN (cl:form->bool) /\
                                  (pholds:(form->bool)->form->bool)
                                  (\(p:form).
                                       (p:form) IN
                                       (UNIONS:((form->bool)->bool)->form->bool)
                                       (hyps:(form->bool)->bool))
                                  (q:form) [44]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal]),4,9,13,18,17,16,15,21,23,27,30,34,43;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal q") MP_TAC),4,9,13,18,17,16,15,21,23,27,30,34,35,44;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,9,13,18,17,16,15,21,23,27,30,33;
                          !(p:form).
                              (p:form) IN (cl:form->bool)
                              ==> (p:form) IN (cl:form->bool) /\
                                  (pholds:(form->bool)->form->bool)
                                  (\(p:form).
                                       (p:form) IN
                                       (UNIONS:((form->bool)->bool)->form->bool)
                                       (hyps:(form->bool)->bool))
                                  (p:form) [45]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form")),4,9,13,18,17,16,15,21,23,27,30,32;
                          (?(p:form). (p:form) IN (cl:form->bool))
                          ==> (?(p:form).
                                   (p:form) IN (cl:form->bool) /\
                                   (pholds:(form->bool)->form->bool)
                                   (\(p:form).
                                        (p:form) IN
                                        (UNIONS:((form->bool)->bool)->form->bool)
                                        (hyps:(form->bool)->bool))
                                   (p:form)) [46]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,9,13,18,17,16,15,21,23,27,30,45;
                          ?(p:form).
                              (p:form) IN (cl:form->bool) /\
                              (pholds:(form->bool)->form->bool)
                              (\(p:form).
                                   (p:form) IN
                                   (UNIONS:((form->bool)->bool)->form->bool)
                                   (hyps:(form->bool)->bool))
                              (p:form) [47]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?p:form. p IN cl") MP_TAC),4,9,13,18,17,16,15,21,23,27,30,31,46;
                          (pholds:(form->bool)->form->bool)
                          (\(p:form).
                               (p:form) IN
                               (UNIONS:((form->bool)->bool)->form->bool)
                               (hyps:(form->bool)->bool))
                          ((interp:(form->bool)->form) (cl:form->bool)) [48]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PHOLDS_INTERP]),4,9,13,18,17,16,15,21,23,27,30,47;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,9,13,18,17,16,15,21,23,27,30,48;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(cl:form->bool)") ASSUME_TAC),4,9,13,18,17,16,15,21,23,27,28,29;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)),4,9,13,18,17,16,15,21,23,26;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "cl:form->bool")),4,9,13,18,17,16,15,21,23,25;
                  !(p:form).
                      (p:form) IN
                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                      (hyps:(form->bool)->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (\(p:form).
                               (p:form) IN
                               (UNIONS:((form->bool)->bool)->form->bool)
                               (hyps:(form->bool)->bool))
                          (p:form) [49]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; LEFT_IMP_EXISTS_THM]),4,9,13,18,17,16,15,21,23,24;
                  ?(v:form->bool).
                      !(p:form).
                          (p:form) IN
                          (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                          (hyps:(form->bool)->bool)
                          ==> (pholds:(form->bool)->form->bool)
                              (v:form->bool)
                              (p:form) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\p:form. p IN UNIONS hyps")),4,9,13,18,17,16,15,21,23,49;
                  ~(?(v:form->bool).
                        !(p:form).
                            (p:form) IN
                            (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                            (hyps:(form->bool)->bool)
                            ==> (pholds:(form->bool)->form->bool)
                                (v:form->bool)
                                (p:form))
                  ==> (F:bool) [51]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,9,13,18,17,16,15,21,23,50;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [psatisfiable]))),4,9,13,18,17,16,15,21,23,51;
                ~(!(p:form).
                      (literal:form->bool) (p:form)
                      ==> (!(t:form->bool).
                               (t:form->bool) IN
                               (hyps:(form->bool)->bool)
                               ==> ~
                               ((p:form) IN (t:form->bool))) \/
                          (!(t:form->bool).
                               (t:form->bool) IN
                               (hyps:(form->bool)->bool)
                               ==> ~
                               ((~~ :form->form) (p:form) IN
                                (t:form->bool)))) [52]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,9,13,18,17,16,15,21,22;
                ~(!(p:form).
                      (literal:form->bool) (p:form)
                      ==> (!(t:form->bool).
                               ~((t:form->bool) IN
                                (hyps:(form->bool)->bool) /\
                                (p:form) IN (t:form->bool))) \/
                          (!(t:form->bool).
                               ~((t:form->bool) IN
                                (hyps:(form->bool)->bool) /\
                                (~~ :form->form) (p:form) IN
                                (t:form->bool)))) [53]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ b) <=> a ==> ~b")]),4,9,13,18,17,16,15,21,52;
                ~(!(p:form).
                      (literal:form->bool) (p:form)
                      ==> ~((p:form) IN
                            (UNIONS:((form->bool)->bool)->form->bool)
                            (hyps:(form->bool)->bool)) \/
                          ~((~~ :form->form) (p:form) IN
                            (UNIONS:((form->bool)->bool)->form->bool)
                            (hyps:(form->bool)->bool))) [54]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNIONS; NOT_EXISTS_THM]),4,9,13,18,17,16,15,21,53;
                ~(!(p:form).
                      ~((literal:form->bool) (p:form) /\
                        (p:form) IN
                        (UNIONS:((form->bool)->bool)->form->bool)
                        (hyps:(form->bool)->bool) /\
                        (~~ :form->form) (p:form) IN
                        (UNIONS:((form->bool)->bool)->form->bool)
                        (hyps:(form->bool)->bool))) [55]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ b /\\ c) <=> a ==> ~b \\/ ~c")]),4,9,13,18,17,16,15,21,54;
                ~ ~(?(p:form).
                        (literal:form->bool) (p:form) /\
                        (p:form) IN
                        (UNIONS:((form->bool)->bool)->form->bool)
                        (hyps:(form->bool)->bool) /\
                        (~~ :form->form) (p:form) IN
                        (UNIONS:((form->bool)->bool)->form->bool)
                        (hyps:(form->bool)->bool)) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (PURE_ONCE_REWRITE_TAC [NOT_EXISTS_THM]),4,9,13,18,17,16,15,21,55;
                ?(p:form).
                    (literal:form->bool) (p:form) /\
                    (p:form) IN
                    (UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool) /\
                    (~~ :form->form) (p:form) IN
                    (UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool) [57]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [TAUT (parse_term "p <=> ~ ~ p")]),4,9,13,18,17,16,15,21,56;
                !(p:form).
                    (~~ :form->form) (p:form) IN
                    (UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool)
                    ==> (p:form) IN
                        (UNIONS:((form->bool)->bool)->form->bool)
                        (hyps:(form->bool)->bool)
                    ==> (atom:form->bool) (p:form)
                    ==> (?(p:form).
                             (atom:form->bool) (p:form) /\
                             (p:form) IN
                             (UNIONS:((form->bool)->bool)->form->bool)
                             (hyps:(form->bool)->bool) /\
                             (~~ :form->form) (p:form) IN
                             (UNIONS:((form->bool)->bool)->form->bool)
                             (hyps:(form->bool)->bool)) [58]
                proof
                  let p be form;
                  assume (~~ :form->form) (p:form) IN
                         (UNIONS:((form->bool)->bool)->form->bool)
                         (hyps:(form->bool)->bool) [59];
                  assume (p:form) IN
                         (UNIONS:((form->bool)->bool)->form->bool)
                         (hyps:(form->bool)->bool) [60];
                  assume (atom:form->bool) (p:form) [61];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,9,13,18,17,16,15,21,61,60,59;
                !(p:form) (q:form).
                    (~~ :form->form) (p:form) IN
                    (UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool)
                    ==> (p:form) IN
                        (UNIONS:((form->bool)->bool)->form->bool)
                        (hyps:(form->bool)->bool)
                    ==> (p:form) = (Not:form->form) (q:form)
                    ==> (atom:form->bool) (q:form)
                    ==> (?(p:form).
                             (atom:form->bool) (p:form) /\
                             (p:form) IN
                             (UNIONS:((form->bool)->bool)->form->bool)
                             (hyps:(form->bool)->bool) /\
                             (~~ :form->form) (p:form) IN
                             (UNIONS:((form->bool)->bool)->form->bool)
                             (hyps:(form->bool)->bool)) [62]
                proof
                  let p q be form;
                  assume (~~ :form->form) (p:form) IN
                         (UNIONS:((form->bool)->bool)->form->bool)
                         (hyps:(form->bool)->bool) [63];
                  assume (p:form) IN
                         (UNIONS:((form->bool)->bool)->form->bool)
                         (hyps:(form->bool)->bool) [64];
                  assume (p:form) = (Not:form->form) (q:form) [65];
                  assume (atom:form->bool) (q:form) [66];
                  (~~ :form->form) (q:form) IN
                  (UNIONS:((form->bool)->bool)->form->bool)
                  (hyps:(form->bool)->bool) [67]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_ATOM]),4,9,13,18,17,16,15,21,66,65,64,63;
                  (atom:form->bool) ((~~ :form->form) (p:form)) /\
                  (~~ :form->form) (p:form) IN
                  (UNIONS:((form->bool)->bool)->form->bool)
                  (hyps:(form->bool)->bool) /\
                  (~~ :form->form) ((~~ :form->form) (p:form)) IN
                  (UNIONS:((form->bool)->bool)->form->bool)
                  (hyps:(form->bool)->bool) [68]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NEGATE_NEG]),4,9,13,18,17,16,15,21,66,65,64,63,67;
                  ?(p:form).
                      (atom:form->bool) (p:form) /\
                      (p:form) IN
                      (UNIONS:((form->bool)->bool)->form->bool)
                      (hyps:(form->bool)->bool) /\
                      (~~ :form->form) (p:form) IN
                      (UNIONS:((form->bool)->bool)->form->bool)
                      (hyps:(form->bool)->bool) [69]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "~~p")),4,9,13,18,17,16,15,21,66,65,64,63,68;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,9,13,18,17,16,15,21,66,65,64,63,69;
                (?(p:form).
                     ((atom:form->bool) (p:form) \/
                      (?(q:form).
                           (atom:form->bool) (q:form) /\
                           (p:form) = (Not:form->form) (q:form))) /\
                     (p:form) IN
                     (UNIONS:((form->bool)->bool)->form->bool)
                     (hyps:(form->bool)->bool) /\
                     (~~ :form->form) (p:form) IN
                     (UNIONS:((form->bool)->bool)->form->bool)
                     (hyps:(form->bool)->bool))
                ==> (?(p:form).
                         (atom:form->bool) (p:form) /\
                         (p:form) IN
                         (UNIONS:((form->bool)->bool)->form->bool)
                         (hyps:(form->bool)->bool) /\
                         (~~ :form->form) (p:form) IN
                         (UNIONS:((form->bool)->bool)->form->bool)
                         (hyps:(form->bool)->bool)) [70]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),4,9,13,18,17,16,15,21,58,62;
                (?(p:form).
                     (literal:form->bool) (p:form) /\
                     (p:form) IN
                     (UNIONS:((form->bool)->bool)->form->bool)
                     (hyps:(form->bool)->bool) /\
                     (~~ :form->form) (p:form) IN
                     (UNIONS:((form->bool)->bool)->form->bool)
                     (hyps:(form->bool)->bool))
                ==> (?(p:form).
                         (atom:form->bool) (p:form) /\
                         (p:form) IN
                         (UNIONS:((form->bool)->bool)->form->bool)
                         (hyps:(form->bool)->bool) /\
                         (~~ :form->form) (p:form) IN
                         (UNIONS:((form->bool)->bool)->form->bool)
                         (hyps:(form->bool)->bool)) [71]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal]),4,9,13,18,17,16,15,21,70;
                ?(p:form).
                    (atom:form->bool) (p:form) /\
                    (p:form) IN
                    (UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool) /\
                    (~~ :form->form) (p:form) IN
                    (UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool) [72] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?p. literal p /\\ p IN UNIONS hyps /\\ ~~p IN UNIONS hyps")
  MP_TAC),4,9,13,18,17,16,15,21,57,71;
                !(p:form).
                    (~~ :form->form) (p:form) IN
                    (UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool)
                    ==> (p:form) IN
                        (UNIONS:((form->bool)->bool)->form->bool)
                        (hyps:(form->bool)->bool)
                    ==> (atom:form->bool) (p:form)
                    ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                        (hyps:(form->bool)->bool)
                        {} [73]
                proof
                  let p be form;
                  assume (~~ :form->form) (p:form) IN
                         (UNIONS:((form->bool)->bool)->form->bool)
                         (hyps:(form->bool)->bool) [74];
                  assume (p:form) IN
                         (UNIONS:((form->bool)->bool)->form->bool)
                         (hyps:(form->bool)->bool) [75];
                  assume (atom:form->bool) (p:form) [76];
                  !(hyps':(form->bool)->bool).
                      {(cl:form->bool) | 
                      (cl:form->bool) IN (hyps:(form->bool)->bool) /\
                      ~((p:form) IN (cl:form->bool)) /\
                      ~((~~ :form->form) (p:form) IN (cl:form->bool))} UNION
                      {(cl:form->bool) | 
                      ?(cl1:form->bool) 
                          (cl2:form->bool).
                          (cl1:form->bool) IN (hyps:(form->bool)->bool) /\
                          (cl2:form->bool) IN (hyps:(form->bool)->bool) /\
                          (p:form) IN (cl1:form->bool) /\
                          ~((~~ :form->form) (p:form) IN
                            (cl1:form->bool)) /\
                          (~~ :form->form) (p:form) IN (cl2:form->bool) /\
                          ~((p:form) IN (cl2:form->bool)) /\
                          (cl:form->bool) =
                          (resolve:form->(form->bool)->(form->bool)->form->bool)
                          (p:form)
                          (cl1:form->bool)
                          (cl2:form->bool)} =
                      (hyps':(form->bool)->bool)
                      ==> (!(hyps':(form->bool)->bool).
                               (CARD:(form->bool)->num)
                               ((UNIONS:((form->bool)->bool)->form->bool)
                               (hyps':(form->bool)->bool)) <
                               (CARD:(form->bool)->num)
                               ((UNIONS:((form->bool)->bool)->form->bool)
                               (hyps:(form->bool)->bool)) /\
                               (FINITE:((form->bool)->bool)->bool)
                               (hyps':(form->bool)->bool) /\
                               (!(cl:form->bool).
                                (cl:form->bool) IN
                                (hyps':(form->bool)->bool)
                                ==> 
                                (clause:(form->bool)->bool)
                                (cl:form->bool)) /\
                               ~(psatisfiable:(form->bool)->bool)
                                (
                                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                                (hyps':(form->bool)->bool))
                               ==> 
                               (presproof:((form->bool)->bool)->(form->bool)->bool)
                               (hyps':(form->bool)->bool)
                               {})
                      ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                          (hyps:(form->bool)->bool)
                          {} [77]
                  proof
                    let hyps' be (form->bool)->bool;
                    assume {(cl:form->bool) | 
                           (cl:form->bool) IN (hyps:(form->bool)->bool) /\
                           ~((p:form) IN (cl:form->bool)) /\
                           ~((~~ :form->form) (p:form) IN
                             (cl:form->bool))} UNION
                           {(cl:form->bool) | 
                           ?(cl1:form->bool) 
                               (cl2:form->bool).
                               (cl1:form->bool) IN
                               (hyps:(form->bool)->bool) /\
                               (cl2:form->bool) IN
                               (hyps:(form->bool)->bool) /\
                               (p:form) IN (cl1:form->bool) /\
                               ~((~~ :form->form) (p:form) IN
                                 (cl1:form->bool)) /\
                               (~~ :form->form) (p:form) IN
                               (cl2:form->bool) /\
                               ~((p:form) IN (cl2:form->bool)) /\
                               (cl:form->bool) =
                               (resolve:form->(form->bool)->(form->bool)->form->bool)
                               (p:form)
                               (cl1:form->bool)
                               (cl2:form->bool)} =
                           (hyps':(form->bool)->bool) [78];
                    !(cl:form->bool).
                        (cl:form->bool) IN (hyps':(form->bool)->bool)
                        ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                            (hyps:(form->bool)->bool)
                            (cl:form->bool) [79]
                    proof
                      let cl be form->bool;
                      (cl:form->bool) IN (hyps:(form->bool)->bool) /\
                      ~((p:form) IN (cl:form->bool)) /\
                      ~((~~ :form->form) (p:form) IN (cl:form->bool)) \/
                      (?(cl1:form->bool) 
                           (cl2:form->bool).
                           (cl1:form->bool) IN
                           (hyps:(form->bool)->bool) /\
                           (cl2:form->bool) IN
                           (hyps:(form->bool)->bool) /\
                           (p:form) IN (cl1:form->bool) /\
                           ~((~~ :form->form) (p:form) IN
                             (cl1:form->bool)) /\
                           (~~ :form->form) (p:form) IN
                           (cl2:form->bool) /\
                           ~((p:form) IN (cl2:form->bool)) /\
                           (cl:form->bool) =
                           (resolve:form->(form->bool)->(form->bool)->form->bool)
                           (p:form)
                           (cl1:form->bool)
                           (cl2:form->bool))
                      ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                          (hyps:(form->bool)->bool)
                          (cl:form->bool) [80]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [presproof_RULES]),9,13,18,16,15,21,76,75,74,78;
                      (cl:form->bool) IN
                      {(cl:form->bool) | 
                      (cl:form->bool) IN (hyps:(form->bool)->bool) /\
                      ~((p:form) IN (cl:form->bool)) /\
                      ~((~~ :form->form) (p:form) IN (cl:form->bool))} UNION
                      {(cl:form->bool) | 
                      ?(cl1:form->bool) 
                          (cl2:form->bool).
                          (cl1:form->bool) IN (hyps:(form->bool)->bool) /\
                          (cl2:form->bool) IN (hyps:(form->bool)->bool) /\
                          (p:form) IN (cl1:form->bool) /\
                          ~((~~ :form->form) (p:form) IN
                            (cl1:form->bool)) /\
                          (~~ :form->form) (p:form) IN (cl2:form->bool) /\
                          ~((p:form) IN (cl2:form->bool)) /\
                          (cl:form->bool) =
                          (resolve:form->(form->bool)->(form->bool)->form->bool)
                          (p:form)
                          (cl1:form->bool)
                          (cl2:form->bool)}
                      ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                          (hyps:(form->bool)->bool)
                          (cl:form->bool) [81]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_ELIM_THM]),9,13,18,16,15,21,76,75,74,78,80;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,16,15,21,76,75,74,78,81;
                    !(c':form->bool).
                        (c':form->bool) IN (hyps':(form->bool)->bool)
                        ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                            (hyps:(form->bool)->bool)
                            (c':form->bool) [82]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "cl:form->bool")),9,13,18,16,15,21,76,75,74,78,79;
                    (presproof:((form->bool)->bool)->(form->bool)->bool)
                    (hyps':(form->bool)->bool)
                    {}
                    ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                        (hyps:(form->bool)->bool)
                        {} [83]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [IMP_CONJ] PRESPROOF_TRANS)),9,13,18,16,15,21,76,75,74,78,82;
                    (FINITE:((form->bool)->bool)->bool)
                    (hyps:(form->bool)->bool) /\
                    {(cl:form->bool) | 
                    (cl:form->bool) IN (hyps:(form->bool)->bool) /\
                    ~((p:form) IN (cl:form->bool)) /\
                    ~((~~ :form->form) (p:form) IN (cl:form->bool))} SUBSET
                    (hyps:(form->bool)->bool) [84]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM]),9,13,18,16,15,21,76,75,74,78;
                    ?(t:(form->bool)->bool).
                        (FINITE:((form->bool)->bool)->bool)
                        (t:(form->bool)->bool) /\
                        {(cl:form->bool) | 
                        (cl:form->bool) IN (hyps:(form->bool)->bool) /\
                        ~((p:form) IN (cl:form->bool)) /\
                        ~((~~ :form->form) (p:form) IN (cl:form->bool))} SUBSET
                        (t:(form->bool)->bool) [85]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "hyps:(form->bool)->bool")),9,13,18,16,15,21,76,75,74,78,84;
                    (FINITE:((form->bool)->bool)->bool)
                    {(cl:form->bool) | 
                    (cl:form->bool) IN (hyps:(form->bool)->bool) /\
                    ~((p:form) IN (cl:form->bool)) /\
                    ~((~~ :form->form) (p:form) IN (cl:form->bool))} [86]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),9,13,18,16,15,21,76,75,74,78,85;
                    !(x:form->bool).
                        (?(cl1:form->bool) 
                             (cl2:form->bool).
                             (cl1:form->bool) IN
                             (hyps:(form->bool)->bool) /\
                             (cl2:form->bool) IN
                             (hyps:(form->bool)->bool) /\
                             (p:form) IN (cl1:form->bool) /\
                             ~((~~ :form->form) (p:form) IN
                               (cl1:form->bool)) /\
                             (~~ :form->form) (p:form) IN
                             (cl2:form->bool) /\
                             ~((p:form) IN (cl2:form->bool)) /\
                             (x:form->bool) =
                             (resolve:form->(form->bool)->(form->bool)->form->bool)
                             (p:form)
                             (cl1:form->bool)
                             (cl2:form->bool))
                        ==> (?(p1:form->bool) 
                                 (p2:form->bool).
                                 (x:form->bool) =
                                 (resolve:form->(form->bool)->(form->bool)->form->bool)
                                 (p:form)
                                 (p1:form->bool)
                                 (p2:form->bool) /\
                                 (?(cl1:form->bool) 
                                    (cl2:form->bool).
                                    ((cl1:form->bool) IN
                                    (hyps:(form->bool)->bool) /\
                                    (cl2:form->bool) IN
                                    (hyps:(form->bool)->bool)) /\
                                    (p1:form->bool),(p2:form->bool) =
                                    (cl1:form->bool),(cl2:form->bool))) [87]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [PAIR_EQ]),9,13,18,16,15,21,76,75,74,78;
                    !(x:form->bool).
                        (?(cl1:form->bool) 
                             (cl2:form->bool).
                             (cl1:form->bool) IN
                             (hyps:(form->bool)->bool) /\
                             (cl2:form->bool) IN
                             (hyps:(form->bool)->bool) /\
                             (p:form) IN (cl1:form->bool) /\
                             ~((~~ :form->form) (p:form) IN
                               (cl1:form->bool)) /\
                             (~~ :form->form) (p:form) IN
                             (cl2:form->bool) /\
                             ~((p:form) IN (cl2:form->bool)) /\
                             (x:form->bool) =
                             (resolve:form->(form->bool)->(form->bool)->form->bool)
                             (p:form)
                             (cl1:form->bool)
                             (cl2:form->bool))
                        ==> (?(p1:form->bool) 
                                 (p2:form->bool).
                                 (x:form->bool) =
                                 (\((cl1:form->bool),(cl2:form->bool)).
                                    (resolve:form->(form->bool)->(form->bool)->form->bool)
                                    (p:form)
                                    (cl1:form->bool)
                                    (cl2:form->bool))
                                 ((p1:form->bool),(p2:form->bool)) /\
                                 (?(cl1:form->bool) 
                                    (cl2:form->bool).
                                    ((cl1:form->bool) IN
                                    (hyps:(form->bool)->bool) /\
                                    (cl2:form->bool) IN
                                    (hyps:(form->bool)->bool)) /\
                                    (p1:form->bool),(p2:form->bool) =
                                    (cl1:form->bool),(cl2:form->bool))) [88]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV)),9,13,18,16,15,21,76,75,74,78,87;
                    !(x:form->bool).
                        (?(cl1:form->bool) 
                             (cl2:form->bool).
                             (cl1:form->bool) IN
                             (hyps:(form->bool)->bool) /\
                             (cl2:form->bool) IN
                             (hyps:(form->bool)->bool) /\
                             (p:form) IN (cl1:form->bool) /\
                             ~((~~ :form->form) (p:form) IN
                               (cl1:form->bool)) /\
                             (~~ :form->form) (p:form) IN
                             (cl2:form->bool) /\
                             ~((p:form) IN (cl2:form->bool)) /\
                             (x:form->bool) =
                             (resolve:form->(form->bool)->(form->bool)->form->bool)
                             (p:form)
                             (cl1:form->bool)
                             (cl2:form->bool))
                        ==> (?(x':(form->bool)#(form->bool)).
                                 (x:form->bool) =
                                 (\((cl1:form->bool),(cl2:form->bool)).
                                    (resolve:form->(form->bool)->(form->bool)->form->bool)
                                    (p:form)
                                    (cl1:form->bool)
                                    (cl2:form->bool))
                                 (x':(form->bool)#(form->bool)) /\
                                 (?(cl1:form->bool) 
                                    (cl2:form->bool).
                                    ((cl1:form->bool) IN
                                    (hyps:(form->bool)->bool) /\
                                    (cl2:form->bool) IN
                                    (hyps:(form->bool)->bool)) /\
                                    (x':(form->bool)#(form->bool)) =
                                    (cl1:form->bool),(cl2:form->bool))) [89]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [EXISTS_PAIR_THM]),9,13,18,16,15,21,76,75,74,78,88;
                    {(cl:form->bool) | 
                    ?(cl1:form->bool) 
                        (cl2:form->bool).
                        (cl1:form->bool) IN (hyps:(form->bool)->bool) /\
                        (cl2:form->bool) IN (hyps:(form->bool)->bool) /\
                        (p:form) IN (cl1:form->bool) /\
                        ~((~~ :form->form) (p:form) IN
                          (cl1:form->bool)) /\
                        (~~ :form->form) (p:form) IN (cl2:form->bool) /\
                        ~((p:form) IN (cl2:form->bool)) /\
                        (cl:form->bool) =
                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                        (p:form)
                        (cl1:form->bool)
                        (cl2:form->bool)} SUBSET
                    (IMAGE:((form->bool)#(form->bool)->form->bool)->((form->bool)#(form->bool)->bool)->(form->bool)->bool)
                    (\((cl1:form->bool),(cl2:form->bool)).
                         (resolve:form->(form->bool)->(form->bool)->form->bool)
                         (p:form)
                         (cl1:form->bool)
                         (cl2:form->bool))
                    {(cl1:form->bool),(cl2:form->bool) | 
                    (cl1:form->bool) IN (hyps:(form->bool)->bool) /\
                    (cl2:form->bool) IN (hyps:(form->bool)->bool)} [90]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_THM]),9,13,18,16,15,21,76,75,74,78,89;
                    ((((/\) :bool->bool->bool)
                      ((FINITE :((form->bool)->bool)->bool)
                       (((IMAGE :((form->bool)#(form->bool)->form->bool)->((form->bool)#(form->bool)->bool)->(form->bool)->bool)
                         ((GABS :(((form->bool)#(form->bool)->form->bool)->bool)->(form->bool)#(form->bool)->form->bool)
                          (\(f :(form->bool)#(form->bool)->form->bool).
                           (((!) :((form->bool)->bool)->bool)
                            (\(cl1 :form->bool).
                             (((!) :((form->bool)->bool)->bool)
                              (\(cl2 :form->bool).
                               (((GEQ :(form->bool)->(form->bool)->bool)
                                 ((f :(form->bool)#(form->bool)->form->bool)
                                  ((((,) :(form->bool)->(form->bool)->(form->bool)#(form->bool))
                                    (cl1 :form->bool))
                                   (cl2 :form->bool))))
                                ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                   (p :form)) (cl1 :form->bool))
                                 (cl2 :form->bool))))))))))
                        ((GSPEC :((form->bool)#(form->bool)->bool)->(form->bool)#(form->bool)->bool)
                         (\(v :(form->bool)#(form->bool)).
                          (((?) :((form->bool)->bool)->bool)
                           (\(cl1 :form->bool).
                            (((?) :((form->bool)->bool)->bool)
                             (\(cl2 :form->bool).
                              ((((SETSPEC :(form->bool)#(form->bool)->bool->(form->bool)#(form->bool)->bool)
                                 (v :(form->bool)#(form->bool)))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                                    (cl1 :form->bool))
                                   (hyps :(form->bool)->bool)))
                                 ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                                   (cl2 :form->bool))
                                  (hyps :(form->bool)->bool))))
                               ((((,) :(form->bool)->(form->bool)->(form->bool)#(form->bool))
                                 (cl1 :form->bool)) (cl2 :form->bool))))))))))))
                     ((((SUBSET) :((form->bool)->bool)->((form->bool)->bool)->bool)
                       ((GSPEC :((form->bool)->bool)->(form->bool)->bool)
                        (\(v :form->bool).
                         (((?) :((form->bool)->bool)->bool)
                          (\(cl :form->bool).
                           ((((SETSPEC :(form->bool)->bool->(form->bool)->bool)
                              (v :form->bool))
                             (((?) :((form->bool)->bool)->bool)
                              (\(cl1 :form->bool).
                               (((?) :((form->bool)->bool)->bool)
                                (\(cl2 :form->bool).
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                                     (cl1 :form->bool))
                                    (hyps :(form->bool)->bool)))
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                                      (cl2 :form->bool))
                                     (hyps :(form->bool)->bool)))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :form->(form->bool)->bool)
                                       (p :form)) (cl1 :form->bool)))
                                    ((((/\) :bool->bool->bool)
                                      (((~) :bool->bool)
                                       ((((IN) :form->(form->bool)->bool)
                                         ((~~ :form->form) (p :form)))
                                        (cl1 :form->bool))))
                                     ((((/\) :bool->bool->bool)
                                       ((((IN) :form->(form->bool)->bool)
                                         ((~~ :form->form) (p :form)))
                                        (cl2 :form->bool)))
                                      ((((/\) :bool->bool->bool)
                                        (((~) :bool->bool)
                                         ((((IN) :form->(form->bool)->bool)
                                           (p :form))
                                          (cl2 :form->bool))))
                                       ((((=) :(form->bool)->(form->bool)->bool)
                                         (cl :form->bool))
                                        ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                           (p :form))
                                          (cl1 :form->bool))
                                         (cl2 :form->bool))))))))))))))
                            (cl :form->bool)))))))
                      (((IMAGE :((form->bool)#(form->bool)->form->bool)->((form->bool)#(form->bool)->bool)->(form->bool)->bool)
                        ((GABS :(((form->bool)#(form->bool)->form->bool)->bool)->(form->bool)#(form->bool)->form->bool)
                         (\(f :(form->bool)#(form->bool)->form->bool).
                          (((!) :((form->bool)->bool)->bool)
                           (\(cl1 :form->bool).
                            (((!) :((form->bool)->bool)->bool)
                             (\(cl2 :form->bool).
                              (((GEQ :(form->bool)->(form->bool)->bool)
                                ((f :(form->bool)#(form->bool)->form->bool)
                                 ((((,) :(form->bool)->(form->bool)->(form->bool)#(form->bool))
                                   (cl1 :form->bool))
                                  (cl2 :form->bool))))
                               ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                  (p :form)) (cl1 :form->bool))
                                (cl2 :form->bool))))))))))
                       ((GSPEC :((form->bool)#(form->bool)->bool)->(form->bool)#(form->bool)->bool)
                        (\(v :(form->bool)#(form->bool)).
                         (((?) :((form->bool)->bool)->bool)
                          (\(cl1 :form->bool).
                           (((?) :((form->bool)->bool)->bool)
                            (\(cl2 :form->bool).
                             ((((SETSPEC :(form->bool)#(form->bool)->bool->(form->bool)#(form->bool)->bool)
                                (v :(form->bool)#(form->bool)))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                                   (cl1 :form->bool))
                                  (hyps :(form->bool)->bool)))
                                ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                                  (cl2 :form->bool))
                                 (hyps :(form->bool)->bool))))
                              ((((,) :(form->bool)->(form->bool)->(form->bool)#(form->bool))
                                (cl1 :form->bool)) (cl2 :form->bool)))))))))))) [91]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMAGE; FINITE_PRODUCT]),9,13,18,16,15,21,76,75,74,78,90;
                    ?(t:(form->bool)->bool).
                        (FINITE:((form->bool)->bool)->bool)
                        (t:(form->bool)->bool) /\
                        {(cl:form->bool) | 
                        ?(cl1:form->bool) 
                            (cl2:form->bool).
                            (cl1:form->bool) IN
                            (hyps:(form->bool)->bool) /\
                            (cl2:form->bool) IN
                            (hyps:(form->bool)->bool) /\
                            (p:form) IN (cl1:form->bool) /\
                            ~((~~ :form->form) (p:form) IN
                              (cl1:form->bool)) /\
                            (~~ :form->form) (p:form) IN
                            (cl2:form->bool) /\
                            ~((p:form) IN (cl2:form->bool)) /\
                            (cl:form->bool) =
                            (resolve:form->(form->bool)->(form->bool)->form->bool)
                            (p:form)
                            (cl1:form->bool)
                            (cl2:form->bool)} SUBSET
                        (t:(form->bool)->bool) [92]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "IMAGE (\\(cl1,cl2). resolve p cl1 cl2)\n                      {(cl1,cl2) | cl1 IN hyps /\\ cl2 IN hyps}")),9,13,18,16,15,21,76,75,74,78,91;
                    (FINITE:((form->bool)->bool)->bool)
                    {(cl:form->bool) | 
                    ?(cl1:form->bool) 
                        (cl2:form->bool).
                        (cl1:form->bool) IN (hyps:(form->bool)->bool) /\
                        (cl2:form->bool) IN (hyps:(form->bool)->bool) /\
                        (p:form) IN (cl1:form->bool) /\
                        ~((~~ :form->form) (p:form) IN
                          (cl1:form->bool)) /\
                        (~~ :form->form) (p:form) IN (cl2:form->bool) /\
                        ~((p:form) IN (cl2:form->bool)) /\
                        (cl:form->bool) =
                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                        (p:form)
                        (cl1:form->bool)
                        (cl2:form->bool)} [93]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),9,13,18,16,15,21,76,75,74,78,92;
                    (FINITE:((form->bool)->bool)->bool)
                    {(cl:form->bool) | 
                    (cl:form->bool) IN (hyps:(form->bool)->bool) /\
                    ~((p:form) IN (cl:form->bool)) /\
                    ~((~~ :form->form) (p:form) IN (cl:form->bool))} /\
                    (FINITE:((form->bool)->bool)->bool)
                    {(cl:form->bool) | 
                    ?(cl1:form->bool) 
                        (cl2:form->bool).
                        (cl1:form->bool) IN (hyps:(form->bool)->bool) /\
                        (cl2:form->bool) IN (hyps:(form->bool)->bool) /\
                        (p:form) IN (cl1:form->bool) /\
                        ~((~~ :form->form) (p:form) IN
                          (cl1:form->bool)) /\
                        (~~ :form->form) (p:form) IN (cl2:form->bool) /\
                        ~((p:form) IN (cl2:form->bool)) /\
                        (cl:form->bool) =
                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                        (p:form)
                        (cl1:form->bool)
                        (cl2:form->bool)} [94]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,76,75,74,78,86,93;
                    (FINITE:((form->bool)->bool)->bool)
                    ({(cl:form->bool) | 
                     (cl:form->bool) IN (hyps:(form->bool)->bool) /\
                     ~((p:form) IN (cl:form->bool)) /\
                     ~((~~ :form->form) (p:form) IN (cl:form->bool))} UNION
                     {(cl:form->bool) | 
                     ?(cl1:form->bool) 
                         (cl2:form->bool).
                         (cl1:form->bool) IN (hyps:(form->bool)->bool) /\
                         (cl2:form->bool) IN (hyps:(form->bool)->bool) /\
                         (p:form) IN (cl1:form->bool) /\
                         ~((~~ :form->form) (p:form) IN
                           (cl1:form->bool)) /\
                         (~~ :form->form) (p:form) IN (cl2:form->bool) /\
                         ~((p:form) IN (cl2:form->bool)) /\
                         (cl:form->bool) =
                         (resolve:form->(form->bool)->(form->bool)->form->bool)
                         (p:form)
                         (cl1:form->bool)
                         (cl2:form->bool)}) [95]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_UNION]),9,13,18,16,15,21,76,75,74,78,94;
                    (FINITE:((form->bool)->bool)->bool)
                    (hyps':(form->bool)->bool) [96]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,16,15,21,76,75,74,78,95;
                    !(cl:form->bool).
                        (cl:form->bool) IN (hyps':(form->bool)->bool)
                        ==> (clause:(form->bool)->bool) (cl:form->bool) [97]
                    proof
                      let cl be form->bool;
                      ~((~~ :form->form) (p:form) IN (cl:form->bool))
                      ==> ~((p:form) IN (cl:form->bool))
                      ==> (cl:form->bool) IN (hyps:(form->bool)->bool)
                      ==> (clause:(form->bool)->bool) (cl:form->bool) [98]
                      proof
                        assume ~((~~ :form->form) (p:form) IN
                                 (cl:form->bool)) [99];
                        assume ~((p:form) IN (cl:form->bool)) [100];
                        assume (cl:form->bool) IN
                               (hyps:(form->bool)->bool) [101];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),9,13,18,16,15,21,76,75,74,78,101,100,99;
                      !(cl2:form->bool) 
                          (cl1:form->bool).
                          (cl:form->bool) =
                          (resolve:form->(form->bool)->(form->bool)->form->bool)
                          (p:form)
                          (cl1:form->bool)
                          (cl2:form->bool)
                          ==> ~((p:form) IN (cl2:form->bool))
                          ==> (~~ :form->form) (p:form) IN
                              (cl2:form->bool)
                          ==> ~((~~ :form->form) (p:form) IN
                                (cl1:form->bool))
                          ==> (p:form) IN (cl1:form->bool)
                          ==> (cl2:form->bool) IN
                              (hyps:(form->bool)->bool)
                          ==> (cl1:form->bool) IN
                              (hyps:(form->bool)->bool)
                          ==> (clause:(form->bool)->bool)
                              (cl:form->bool) [102]
                      proof
                        let cl2 cl1 be form->bool;
                        assume (cl:form->bool) =
                               (resolve:form->(form->bool)->(form->bool)->form->bool)
                               (p:form)
                               (cl1:form->bool)
                               (cl2:form->bool) [103];
                        assume ~((p:form) IN (cl2:form->bool)) [104];
                        assume (~~ :form->form) (p:form) IN
                               (cl2:form->bool) [105];
                        assume ~((~~ :form->form) (p:form) IN
                                 (cl1:form->bool)) [106];
                        assume (p:form) IN (cl1:form->bool) [107];
                        assume (cl2:form->bool) IN
                               (hyps:(form->bool)->bool) [108];
                        assume (cl1:form->bool) IN
                               (hyps:(form->bool)->bool) [109];
                        ((FINITE:(form->bool)->bool) (cl1:form->bool) /\
                         (FINITE:(form->bool)->bool) (cl2:form->bool)) /\
                        (!(p':form).
                             (p':form) IN (cl1:form->bool) /\
                             ~((p':form) = (p:form)) \/
                             (p':form) IN (cl2:form->bool) /\
                             ~((p':form) = (~~ :form->form) (p:form))
                             ==> (literal:form->bool) (p':form)) [110]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),9,13,18,16,15,21,76,75,74,78,109,108,107,106,105,104,103;
                        (FINITE:(form->bool)->bool)
                        ((cl1:form->bool) DELETE (p:form) UNION
                         (cl2:form->bool) DELETE
                         (~~ :form->form) (p:form)) /\
                        (!(p':form).
                             (p':form) IN
                             (cl1:form->bool) DELETE (p:form) UNION
                             (cl2:form->bool) DELETE
                             (~~ :form->form) (p:form)
                             ==> (literal:form->bool) (p':form)) [111]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_UNION; FINITE_DELETE; IN_UNION; IN_DELETE]),9,13,18,16,15,21,76,75,74,78,109,108,107,106,105,104,103,110;
                        (clause:(form->bool)->bool)
                        ((resolve:form->(form->bool)->(form->bool)->form->bool)
                         (p:form)
                         (cl1:form->bool)
                        (cl2:form->bool)) [112]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [clause; resolve]),9,13,18,16,15,21,76,75,74,78,109,108,107,106,105,104,103,111;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),9,13,18,16,15,21,76,75,74,78,109,108,107,106,105,104,103,112;
                      (cl:form->bool) IN (hyps:(form->bool)->bool) /\
                      ~((p:form) IN (cl:form->bool)) /\
                      ~((~~ :form->form) (p:form) IN (cl:form->bool)) \/
                      (?(cl1:form->bool) 
                           (cl2:form->bool).
                           (cl1:form->bool) IN
                           (hyps:(form->bool)->bool) /\
                           (cl2:form->bool) IN
                           (hyps:(form->bool)->bool) /\
                           (p:form) IN (cl1:form->bool) /\
                           ~((~~ :form->form) (p:form) IN
                             (cl1:form->bool)) /\
                           (~~ :form->form) (p:form) IN
                           (cl2:form->bool) /\
                           ~((p:form) IN (cl2:form->bool)) /\
                           (cl:form->bool) =
                           (resolve:form->(form->bool)->(form->bool)->form->bool)
                           (p:form)
                           (cl1:form->bool)
                           (cl2:form->bool))
                      ==> (clause:(form->bool)->bool) (cl:form->bool) [113]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),9,13,18,16,15,21,76,75,74,78,98,102;
                      (cl:form->bool) IN
                      {(cl:form->bool) | 
                      (cl:form->bool) IN (hyps:(form->bool)->bool) /\
                      ~((p:form) IN (cl:form->bool)) /\
                      ~((~~ :form->form) (p:form) IN (cl:form->bool))} UNION
                      {(cl:form->bool) | 
                      ?(cl1:form->bool) 
                          (cl2:form->bool).
                          (cl1:form->bool) IN (hyps:(form->bool)->bool) /\
                          (cl2:form->bool) IN (hyps:(form->bool)->bool) /\
                          (p:form) IN (cl1:form->bool) /\
                          ~((~~ :form->form) (p:form) IN
                            (cl1:form->bool)) /\
                          (~~ :form->form) (p:form) IN (cl2:form->bool) /\
                          ~((p:form) IN (cl2:form->bool)) /\
                          (cl:form->bool) =
                          (resolve:form->(form->bool)->(form->bool)->form->bool)
                          (p:form)
                          (cl1:form->bool)
                          (cl2:form->bool)}
                      ==> (clause:(form->bool)->bool) (cl:form->bool) [114]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_ELIM_THM]),9,13,18,16,15,21,76,75,74,78,113;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,16,15,21,76,75,74,78,114;
                    !(x:form).
                        (?(t:form->bool).
                             ((t:form->bool) IN
                              (hyps:(form->bool)->bool) /\
                              ~((p:form) IN (t:form->bool)) /\
                              ~((~~ :form->form) (p:form) IN
                                (t:form->bool)) \/
                              (?(cl1:form->bool) 
                                   (cl2:form->bool).
                                   (cl1:form->bool) IN
                                   (hyps:(form->bool)->bool) /\
                                   (cl2:form->bool) IN
                                   (hyps:(form->bool)->bool) /\
                                   (p:form) IN (cl1:form->bool) /\
                                   ~((~~ :form->form) (p:form) IN
                                    (cl1:form->bool)) /\
                                   (~~ :form->form) (p:form) IN
                                   (cl2:form->bool) /\
                                   ~((p:form) IN (cl2:form->bool)) /\
                                   (!(x:form).
                                    ((x:form) IN (t:form->bool)) =
                                    ((x:form) IN (cl1:form->bool) /\
                                    ~((x:form) = (p:form)) \/
                                    (x:form) IN (cl2:form->bool) /\
                                    ~
                                    ((x:form) =
                                    (~~ :form->form) (p:form)))))) /\
                             (x:form) IN (t:form->bool))
                        ==> ((?(t:form->bool).
                                  (t:form->bool) IN
                                  (hyps:(form->bool)->bool) /\
                                  (x:form) IN (t:form->bool)) /\
                             ~((x:form) = (p:form))) /\
                            ~((x:form) = (~~ :form->form) (p:form)) [115]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),9,13,18,16,15,21,76,75,74,78;
                    !(x:form).
                        (?(t:form->bool).
                             ((t:form->bool) IN
                              (hyps:(form->bool)->bool) /\
                              ~((p:form) IN (t:form->bool)) /\
                              ~((~~ :form->form) (p:form) IN
                                (t:form->bool)) \/
                              (?(cl1:form->bool) 
                                   (cl2:form->bool).
                                   (cl1:form->bool) IN
                                   (hyps:(form->bool)->bool) /\
                                   (cl2:form->bool) IN
                                   (hyps:(form->bool)->bool) /\
                                   (p:form) IN (cl1:form->bool) /\
                                   ~((~~ :form->form) (p:form) IN
                                    (cl1:form->bool)) /\
                                   (~~ :form->form) (p:form) IN
                                   (cl2:form->bool) /\
                                   ~((p:form) IN (cl2:form->bool)) /\
                                   (t:form->bool) =
                                   (resolve:form->(form->bool)->(form->bool)->form->bool)
                                   (p:form)
                                   (cl1:form->bool)
                                   (cl2:form->bool))) /\
                             (x:form) IN (t:form->bool))
                        ==> ((?(t:form->bool).
                                  (t:form->bool) IN
                                  (hyps:(form->bool)->bool) /\
                                  (x:form) IN (t:form->bool)) /\
                             ~((x:form) = (p:form))) /\
                            ~((x:form) = (~~ :form->form) (p:form)) [116]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; resolve; IN_UNION; IN_DELETE]),9,13,18,16,15,21,76,75,74,78,115;
                    (UNIONS:((form->bool)->bool)->form->bool)
                    ({(cl:form->bool) | 
                     (cl:form->bool) IN (hyps:(form->bool)->bool) /\
                     ~((p:form) IN (cl:form->bool)) /\
                     ~((~~ :form->form) (p:form) IN (cl:form->bool))} UNION
                     {(cl:form->bool) | 
                     ?(cl1:form->bool) 
                         (cl2:form->bool).
                         (cl1:form->bool) IN (hyps:(form->bool)->bool) /\
                         (cl2:form->bool) IN (hyps:(form->bool)->bool) /\
                         (p:form) IN (cl1:form->bool) /\
                         ~((~~ :form->form) (p:form) IN
                           (cl1:form->bool)) /\
                         (~~ :form->form) (p:form) IN (cl2:form->bool) /\
                         ~((p:form) IN (cl2:form->bool)) /\
                         (cl:form->bool) =
                         (resolve:form->(form->bool)->(form->bool)->form->bool)
                         (p:form)
                         (cl1:form->bool)
                         (cl2:form->bool)}) SUBSET
                    (UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool) DELETE
                    (p:form) DELETE
                    (~~ :form->form) (p:form) [117]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNIONS; IN_UNION; IN_DELETE; IN_ELIM_THM]),9,13,18,16,15,21,76,75,74,78,116;
                    (UNIONS:((form->bool)->bool)->form->bool)
                    (hyps':(form->bool)->bool) SUBSET
                    (UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool) DELETE
                    (p:form) DELETE
                    (~~ :form->form) (p:form) [118]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,16,15,21,76,75,74,78,117;
                    (FINITE:(form->bool)->bool)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                     (hyps:(form->bool)->bool) DELETE
                     (p:form) DELETE
                     (~~ :form->form) (p:form)) [119]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FINITE_UNIONS; FINITE_DELETE]),9,13,18,16,15,21,76,75,74,78;
                    (UNIONS:((form->bool)->bool)->form->bool)
                    (hyps':(form->bool)->bool) SUBSET
                    (UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool) DELETE
                    (p:form) DELETE
                    (~~ :form->form) (p:form) /\
                    (FINITE:(form->bool)->bool)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                     (hyps:(form->bool)->bool) DELETE
                     (p:form) DELETE
                     (~~ :form->form) (p:form)) [120]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,76,75,74,78,118,119;
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps':(form->bool)->bool)) <=
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                     (hyps:(form->bool)->bool) DELETE
                     (p:form) DELETE
                     (~~ :form->form) (p:form)) [121]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),9,13,18,16,15,21,76,75,74,78,120;
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool)) -
                    1 -
                    1 <
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool)) [122]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [HAS_SIZE;
  HAS_SIZE_0;
  MEMBER_NOT_EMPTY;
  ARITH_RULE (parse_term "~(n = 0) ==> n - 1 - 1 < n")]),9,13,18,16,15,21,76,75,74,78;
                    (if (~~ :form->form) (p:form) IN
                        (UNIONS:((form->bool)->bool)->form->bool)
                        (hyps:(form->bool)->bool) DELETE
                        (p:form)
                     then (CARD:(form->bool)->num)
                          ((UNIONS:((form->bool)->bool)->form->bool)
                          (hyps:(form->bool)->bool)) -
                          1 -
                          1
                     else (CARD:(form->bool)->num)
                          ((UNIONS:((form->bool)->bool)->form->bool)
                          (hyps:(form->bool)->bool)) -
                          1) <
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool)) [123]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_DELETE; NEGATE_REFL]),9,13,18,16,15,21,76,75,74,78,122;
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                     (hyps:(form->bool)->bool) DELETE
                     (p:form) DELETE
                     (~~ :form->form) (p:form)) <
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool)) [124]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_DELETE; FINITE_DELETE]),9,13,18,16,15,21,76,75,74,78,123;
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps':(form->bool)->bool)) <=
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                     (hyps:(form->bool)->bool) DELETE
                     (p:form) DELETE
                     (~~ :form->form) (p:form)) /\
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                     (hyps:(form->bool)->bool) DELETE
                     (p:form) DELETE
                     (~~ :form->form) (p:form)) <
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool)) [125]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,76,75,74,78,121,124;
                    ?(n:num).
                        (CARD:(form->bool)->num)
                        ((UNIONS:((form->bool)->bool)->form->bool)
                        (hyps':(form->bool)->bool)) <=
                        (n:num) /\
                        (n:num) <
                        (CARD:(form->bool)->num)
                        ((UNIONS:((form->bool)->bool)->form->bool)
                        (hyps:(form->bool)->bool)) [126]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CARD(((UNIONS hyps) DELETE p) DELETE ~~p)")),9,13,18,16,15,21,76,75,74,78,125;
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps':(form->bool)->bool)) <
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool)) [127]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LET_TRANS),9,13,18,16,15,21,76,75,74,78,126;
                    (!(cl:form->bool).
                         (cl:form->bool) IN (hyps':(form->bool)->bool)
                         ==> (clause:(form->bool)->bool)
                             (cl:form->bool))
                    ==> ~(psatisfiable:(form->bool)->bool)
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (hyps':(form->bool)->bool)) [128]
                    proof
                      assume !(cl:form->bool).
                                 (cl:form->bool) IN
                                 (hyps':(form->bool)->bool)
                                 ==> (clause:(form->bool)->bool)
                                     (cl:form->bool) [129];
                      !(d:form->bool).
                          (!(p:form) 
                               (x:form->bool).
                               (p:form) =
                               (interp:(form->bool)->form)
                               (x:form->bool) /\
                               (x:form->bool) IN
                               (hyps':(form->bool)->bool)
                               ==> (pholds:(form->bool)->form->bool)
                                   (d:form->bool)
                                   ((interp:(form->bool)->form)
                                   (x:form->bool)))
                          ==> (?(v:form->bool).
                                   !(p:form) 
                                    (x:form->bool).
                                    (p:form) =
                                    (interp:(form->bool)->form)
                                    (x:form->bool) /\
                                    (x:form->bool) IN
                                    (hyps:(form->bool)->bool)
                                    ==> 
                                    (pholds:(form->bool)->form->bool)
                                    (v:form->bool)
                                    (
                                    (interp:(form->bool)->form)
                                    (x:form->bool))) [130]
                      proof
                        let d be form->bool;
                        (!(cl:form->bool).
                             (cl:form->bool) IN
                             (hyps':(form->bool)->bool)
                             ==> (FINITE:(form->bool)->bool)
                                 (cl:form->bool) /\
                                 (!(p:form).
                                      (p:form) IN (cl:form->bool)
                                      ==> 
                                      (literal:form->bool) (p:form)))
                        ==> {(cl:form->bool) | 
                            (cl:form->bool) IN
                            (hyps:(form->bool)->bool) /\
                            ~((p:form) IN (cl:form->bool)) /\
                            ~((~~ :form->form) (p:form) IN
                              (cl:form->bool))} UNION
                            {(cl:form->bool) | 
                            ?(cl1:form->bool) 
                                (cl2:form->bool).
                                (cl1:form->bool) IN
                                (hyps:(form->bool)->bool) /\
                                (cl2:form->bool) IN
                                (hyps:(form->bool)->bool) /\
                                (p:form) IN (cl1:form->bool) /\
                                ~((~~ :form->form) (p:form) IN
                                  (cl1:form->bool)) /\
                                (~~ :form->form) (p:form) IN
                                (cl2:form->bool) /\
                                ~((p:form) IN (cl2:form->bool)) /\
                                (cl:form->bool) =
                                (resolve:form->(form->bool)->(form->bool)->form->bool)
                                (p:form)
                                (cl1:form->bool)
                                (cl2:form->bool)} =
                            (hyps':(form->bool)->bool)
                        ==> (~~ :form->form) (p:form) IN
                            (UNIONS:((form->bool)->bool)->form->bool)
                            (hyps:(form->bool)->bool)
                        ==> (p:form) IN
                            (UNIONS:((form->bool)->bool)->form->bool)
                            (hyps:(form->bool)->bool)
                        ==> (atom:form->bool) (p:form)
                        ==> (FINITE:(form->bool)->bool)
                            ((UNIONS:((form->bool)->bool)->form->bool)
                            (hyps:(form->bool)->bool))
                        ==> (!(cl:form->bool).
                                 (cl:form->bool) IN
                                 (hyps:(form->bool)->bool)
                                 ==> (FINITE:(form->bool)->bool)
                                     (cl:form->bool) /\
                                     (!(p:form).
                                      (p:form) IN (cl:form->bool)
                                      ==> 
                                      (literal:form->bool) (p:form)))
                        ==> (!(x:form->bool).
                                 (x:form->bool) IN
                                 (hyps':(form->bool)->bool)
                                 ==> (pholds:(form->bool)->form->bool)
                                     (d:form->bool)
                                     ((interp:(form->bool)->form)
                                     (x:form->bool)))
                        ==> (?(v:form->bool).
                                 !(x:form->bool).
                                     (x:form->bool) IN
                                     (hyps:(form->bool)->bool)
                                     ==> 
                                     (pholds:(form->bool)->form->bool)
                                     (v:form->bool)
                                     ((interp:(form->bool)->form)
                                     (x:form->bool))) [131]
                        proof
                          assume !(cl:form->bool).
                                     (cl:form->bool) IN
                                     (hyps':(form->bool)->bool)
                                     ==> (FINITE:(form->bool)->bool)
                                         (cl:form->bool) /\
                                         (!(p:form).
                                              (p:form) IN
                                              (cl:form->bool)
                                              ==> 
                                              (literal:form->bool)
                                              (p:form)) [132];
                          assume {(cl:form->bool) | 
                                 (cl:form->bool) IN
                                 (hyps:(form->bool)->bool) /\
                                 ~((p:form) IN (cl:form->bool)) /\
                                 ~((~~ :form->form) (p:form) IN
                                   (cl:form->bool))} UNION
                                 {(cl:form->bool) | 
                                 ?(cl1:form->bool) 
                                     (cl2:form->bool).
                                     (cl1:form->bool) IN
                                     (hyps:(form->bool)->bool) /\
                                     (cl2:form->bool) IN
                                     (hyps:(form->bool)->bool) /\
                                     (p:form) IN (cl1:form->bool) /\
                                     ~((~~ :form->form) (p:form) IN
                                       (cl1:form->bool)) /\
                                     (~~ :form->form) (p:form) IN
                                     (cl2:form->bool) /\
                                     ~((p:form) IN (cl2:form->bool)) /\
                                     (cl:form->bool) =
                                     (resolve:form->(form->bool)->(form->bool)->form->bool)
                                     (p:form)
                                     (cl1:form->bool)
                                     (cl2:form->bool)} =
                                 (hyps':(form->bool)->bool) [133];
                          assume (~~ :form->form) (p:form) IN
                                 (UNIONS:((form->bool)->bool)->form->bool)
                                 (hyps:(form->bool)->bool) [134];
                          assume (p:form) IN
                                 (UNIONS:((form->bool)->bool)->form->bool)
                                 (hyps:(form->bool)->bool) [135];
                          assume (atom:form->bool) (p:form) [136];
                          assume (FINITE:(form->bool)->bool)
                                 ((UNIONS:((form->bool)->bool)->form->bool)
                                 (hyps:(form->bool)->bool)) [137];
                          assume !(cl:form->bool).
                                     (cl:form->bool) IN
                                     (hyps:(form->bool)->bool)
                                     ==> (FINITE:(form->bool)->bool)
                                         (cl:form->bool) /\
                                         (!(p:form).
                                              (p:form) IN
                                              (cl:form->bool)
                                              ==> 
                                              (literal:form->bool)
                                              (p:form)) [138];
                          (!(x:form->bool).
                               (x:form->bool) IN
                               (hyps':(form->bool)->bool)
                               ==> (?(p:form).
                                        (p:form) IN (x:form->bool) /\
                                        (pholds:(form->bool)->form->bool)
                                        (d:form->bool)
                                        (p:form)))
                          ==> (?(v:form->bool).
                                   !(x:form->bool).
                                       (x:form->bool) IN
                                       (hyps:(form->bool)->bool)
                                       ==> 
                                       (?(p:form).
                                        (p:form) IN (x:form->bool) /\
                                        (pholds:(form->bool)->form->bool)
                                        (v:form->bool)
                                        (p:form))) [139]
                          proof
                            assume !(x:form->bool).
                                       (x:form->bool) IN
                                       (hyps':(form->bool)->bool)
                                       ==> (?(p:form).
                                                (p:form) IN
                                                (x:form->bool) /\
                                                (pholds:(form->bool)->form->bool)
                                                (d:form->bool)
                                                (p:form)) [140];
                            (!(cl:form->bool).
                                 (cl:form->bool) IN
                                 (hyps:(form->bool)->bool) /\
                                 (p:form) IN (cl:form->bool) /\
                                 ~((~~ :form->form) (p:form) IN
                                   (cl:form->bool))
                                 ==> (?(q:form).
                                          (q:form) IN
                                          (cl:form->bool) DELETE
                                          (p:form) /\
                                          (pholds:(form->bool)->form->bool)
                                          (d:form->bool)
                                          (q:form)))
                            ==> (?(v:form->bool).
                                     !(x:form->bool).
                                         (x:form->bool) IN
                                         (hyps:(form->bool)->bool)
                                         ==> 
                                         (?(p:form).
                                          (p:form) IN (x:form->bool) /\
                                          (pholds:(form->bool)->form->bool)
                                          (v:form->bool)
                                          (p:form))) [141]
                            proof
                              assume !(cl:form->bool).
                                         (cl:form->bool) IN
                                         (hyps:(form->bool)->bool) /\
                                         (p:form) IN (cl:form->bool) /\
                                         ~((~~ :form->form) (p:form) IN
                                           (cl:form->bool))
                                         ==> (?(q:form).
                                                  (q:form) IN
                                                  (cl:form->bool) DELETE
                                                  (p:form) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (d:form->bool)
                                                  (q:form)) [142];
                              !(cl:form->bool).
                                  (cl:form->bool) IN
                                  (hyps:(form->bool)->bool)
                                  ==> (?(p':form).
                                           (p':form) IN (cl:form->bool) /\
                                           (pholds:(form->bool)->form->bool)
                                           (\(x:form).
                                              if 
                                             (x:form) = (p:form)
                                              then 
                                             (F:bool)
                                              else 
                                             (d:form->bool)
                                             (x:form))
                                           (p':form)) [143]
                              proof
                                let cl be form->bool;
                                (cl:form->bool) IN
                                (hyps:(form->bool)->bool)
                                ==> (?(p':form).
                                         (p':form) IN (cl:form->bool) /\
                                         (pholds:(form->bool)->form->bool)
                                         (\(x:form).
                                              if 
                                             (x:form) = (p:form)
                                              then 
                                             (F:bool)
                                              else 
                                             (d:form->bool)
                                             (x:form))
                                         (p':form)) [144]
                                proof
                                  assume (cl:form->bool) IN
                                         (hyps:(form->bool)->bool) [145];
                                  (~~ :form->form) (p:form) IN
                                  (cl:form->bool)
                                  ==> (?(p':form).
                                           (p':form) IN (cl:form->bool) /\
                                           (pholds:(form->bool)->form->bool)
                                           (\(x:form).
                                                if 
                                               (x:form) = (p:form)
                                                then 
                                               (F:bool)
                                                else 
                                               (d:form->bool)
                                               (x:form))
                                           (p':form)) [146]
                                  proof
                                    assume (~~ :form->form) (p:form) IN
                                           (cl:form->bool) [147];
                                    (~~ :form->form) (p:form) IN
                                    (cl:form->bool) /\
                                    (pholds:(form->bool)->form->bool)
                                    (\(x:form).
                                         if (x:form) = (p:form)
                                         then (F:bool)
                                         else (d:form->bool) (x:form))
                                    ((~~ :form->form) (p:form)) [148]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [PHOLDS_NEGATE;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,140,142,145,147;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "~~p")),9,13,18,138,137,136,135,134,133,132,140,142,145,147,148;
                                  ~((~~ :form->form) (p:form) IN
                                    (cl:form->bool))
                                  ==> (?(p':form).
                                           (p':form) IN (cl:form->bool) /\
                                           (pholds:(form->bool)->form->bool)
                                           (\(x:form).
                                                if 
                                               (x:form) = (p:form)
                                                then 
                                               (F:bool)
                                                else 
                                               (d:form->bool)
                                               (x:form))
                                           (p':form)) [149]
                                  proof
                                    assume ~((~~ :form->form) (p:form) IN
                                             (cl:form->bool)) [150];
                                    (p:form) IN (cl:form->bool)
                                    ==> (?(p':form).
                                             (p':form) IN
                                             (cl:form->bool) /\
                                             (pholds:(form->bool)->form->bool)
                                             (\(x:form).
                                                  if 
                                                 (x:form) =
                                                 (p:form)
                                                  then 
                                                 (F:bool)
                                                  else 
                                                 (d:form->bool)
                                                 (x:form))
                                             (p':form)) [151]
                                    proof
                                      assume (p:form) IN
                                             (cl:form->bool) [152];
                                      !(q:form).
                                          (q:form) IN
                                          (cl:form->bool) DELETE
                                          (p:form) /\
                                          (pholds:(form->bool)->form->bool)
                                          (d:form->bool)
                                          (q:form)
                                          ==> (q:form) IN
                                              (cl:form->bool) /\
                                              (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then 
                                                  (F:bool)
                                                   else 
                                                  (d:form->bool)
                                                  (x:form))
                                              (q:form) [153]
                                      proof
                                        let q be form;
                                        (pholds:(form->bool)->form->bool)
                                        (d:form->bool)
                                        (q:form)
                                        ==> ~((q:form) = (p:form))
                                        ==> (q:form) IN (cl:form->bool)
                                        ==> (q:form) IN (cl:form->bool) /\
                                            (pholds:(form->bool)->form->bool)
                                            (\(x:form).
                                                 if (x:form) = (p:form)
                                                 then (F:bool)
                                                 else (d:form->bool)
                                                      (x:form))
                                            (q:form) [154]
                                        proof
                                          assume (pholds:(form->bool)->form->bool)
                                                 (d:form->bool)
                                                 (q:form) [155];
                                          assume ~((q:form) = (p:form)) [156];
                                          assume (q:form) IN
                                                 (cl:form->bool) [157];
                                          (literal:form->bool) (q:form) [158]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,13,18,138,137,136,135,134,133,132,140,145,150,152,157,156,155;
                                          (atom:form->bool) (q:form)
                                          ==> (d:form->bool) (q:form) [159]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,140,145,150,152,157,156,155;
                                          (atom:form->bool) (q:form)
                                          ==> (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then (F:bool)
                                                   else (d:form->bool)
                                                        (x:form))
                                              (q:form) [160]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,140,145,150,152,157,156,155,159;
                                          !(r:form).
                                              (atom:form->bool)
                                              (r:form)
                                              ==> (pholds:(form->bool)->form->bool)
                                                  (d:form->bool)
                                                  ((Not:form->form)
                                                  (r:form))
                                              ==> ~((Not:form->form)
                                                    (r:form) =
                                                    (p:form))
                                              ==> (Not:form->form)
                                                  (r:form) IN
                                                  (cl:form->bool)
                                              ==> (pholds:(form->bool)->form->bool)
                                                  (\(x:form).
                                                       if (x:form) =
                                                          (p:form)
                                                       then 
                                                      (F:bool)
                                                       else 
                                                      (d:form->bool)
                                                      (x:form))
                                                  ((Not:form->form)
                                                  (r:form)) [161]
                                          proof
                                            let r be form;
                                            assume (atom:form->bool)
                                                   (r:form) [162];
                                            assume (pholds:(form->bool)->form->bool)
                                                   (d:form->bool)
                                                   ((Not:form->form)
                                                   (r:form)) [163];
                                            assume ~((Not:form->form)
                                                     (r:form) =
                                                     (p:form)) [164];
                                            assume (Not:form->form)
                                                   (r:form) IN
                                                   (cl:form->bool) [165];
                                            (r:form) = (p:form)
                                            ==> ~(F:bool) [166]
                                            proof
                                              assume (r:form) =
                                                     (p:form) [167];
                                            qed
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,140,145,150,152,165,164,163,162,167;
                                            ~((r:form) = (p:form))
                                            ==> ~(d:form->bool)
                                                 (r:form) [168]
                                            proof
                                              assume ~((r:form) =
                                                       (p:form)) [169];
                                              ~(d:form->bool) (r:form) [170]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,140,145,150,152,165,164,163,162,169;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,140,145,150,152,165,164,163,162,169,170;
                                            ~(if (r:form) = (p:form)
                                              then (F:bool)
                                              else (d:form->bool)
                                                   (r:form)) [171]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,138,137,136,135,134,133,132,140,145,150,152,165,164,163,162,166,168;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,140,145,150,152,165,164,163,162,171;
                                          (?(q':form).
                                               (atom:form->bool)
                                               (q':form) /\
                                               (q:form) =
                                               (Not:form->form)
                                               (q':form))
                                          ==> (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then (F:bool)
                                                   else (d:form->bool)
                                                        (x:form))
                                              (q:form) [172]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:form")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))),9,13,18,138,137,136,135,134,133,132,140,145,150,152,157,156,155,161;
                                          (atom:form->bool) (q:form) \/
                                          (?(q':form).
                                               (atom:form->bool)
                                               (q':form) /\
                                               (q:form) =
                                               (Not:form->form)
                                               (q':form))
                                          ==> (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then (F:bool)
                                                   else (d:form->bool)
                                                        (x:form))
                                              (q:form) [173]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),9,13,18,138,137,136,135,134,133,132,140,145,150,152,157,156,155,160,172;
                                          (literal:form->bool) (q:form)
                                          ==> (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then (F:bool)
                                                   else (d:form->bool)
                                                        (x:form))
                                              (q:form) [174]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal]),9,13,18,138,137,136,135,134,133,132,140,145,150,152,157,156,155,173;
                                          (pholds:(form->bool)->form->bool)
                                          (\(x:form).
                                               if (x:form) = (p:form)
                                               then (F:bool)
                                               else (d:form->bool)
                                                    (x:form))
                                          (q:form) [175]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal q") MP_TAC),9,13,18,138,137,136,135,134,133,132,140,145,150,152,157,156,155,158,174;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,140,145,150,152,157,156,155,175;
                                        ((q:form) IN (cl:form->bool) /\
                                         ~((q:form) = (p:form))) /\
                                        (pholds:(form->bool)->form->bool)
                                        (d:form->bool)
                                        (q:form)
                                        ==> (q:form) IN (cl:form->bool) /\
                                            (pholds:(form->bool)->form->bool)
                                            (\(x:form).
                                                 if (x:form) = (p:form)
                                                 then (F:bool)
                                                 else (d:form->bool)
                                                      (x:form))
                                            (q:form) [176]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,13,18,138,137,136,135,134,133,132,140,145,150,152,154;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE]),9,13,18,138,137,136,135,134,133,132,140,145,150,152,176;
                                      (?(q:form).
                                           (q:form) IN
                                           (cl:form->bool) DELETE
                                           (p:form) /\
                                           (pholds:(form->bool)->form->bool)
                                           (d:form->bool)
                                           (q:form))
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (cl:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (\(x:form).
                                                    if 
                                                   (x:form) =
                                                   (p:form)
                                                    then 
                                                   (F:bool)
                                                    else 
                                                   (d:form->bool)
                                                   (x:form))
                                               (p':form)) [177]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),9,13,18,138,137,136,135,134,133,132,140,145,150,152,153;
                                      ((cl:form->bool) IN
                                       (hyps:(form->bool)->bool) /\
                                       (p:form) IN (cl:form->bool) /\
                                       ~((~~ :form->form) (p:form) IN
                                         (cl:form->bool))
                                       ==> (?(q:form).
                                                (q:form) IN
                                                (cl:form->bool) DELETE
                                                (p:form) /\
                                                (pholds:(form->bool)->form->bool)
                                                (d:form->bool)
                                                (q:form)))
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (cl:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (\(x:form).
                                                    if 
                                                   (x:form) =
                                                   (p:form)
                                                    then 
                                                   (F:bool)
                                                    else 
                                                   (d:form->bool)
                                                   (x:form))
                                               (p':form)) [178]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,140,145,150,152,177;
                                      (!(cl:form->bool).
                                           (cl:form->bool) IN
                                           (hyps:(form->bool)->bool) /\
                                           (p:form) IN (cl:form->bool) /\
                                           ~((~~ :form->form) (p:form) IN
                                             (cl:form->bool))
                                           ==> (?(q:form).
                                                    (q:form) IN
                                                    (cl:form->bool) DELETE
                                                    (p:form) /\
                                                    (pholds:(form->bool)->form->bool)
                                                    (d:form->bool)
                                                    (q:form)))
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (cl:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (\(x:form).
                                                    if 
                                                   (x:form) =
                                                   (p:form)
                                                    then 
                                                   (F:bool)
                                                    else 
                                                   (d:form->bool)
                                                   (x:form))
                                               (p':form)) [179]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "cl:form->bool")))),9,13,18,138,137,136,135,134,133,132,140,145,150,152,178;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!cl. cl IN hyps /\\ p IN cl /\\ ~(~~p IN cl)\n             ==> (?q. q IN cl DELETE p /\\ pholds d q)")),9,13,18,138,137,136,135,134,133,132,140,142,145,150,152,179;
                                    ~((p:form) IN (cl:form->bool))
                                    ==> (?(p':form).
                                             (p':form) IN
                                             (cl:form->bool) /\
                                             (pholds:(form->bool)->form->bool)
                                             (\(x:form).
                                                  if 
                                                 (x:form) =
                                                 (p:form)
                                                  then 
                                                 (F:bool)
                                                  else 
                                                 (d:form->bool)
                                                 (x:form))
                                             (p':form)) [180]
                                    proof
                                      assume ~((p:form) IN
                                               (cl:form->bool)) [181];
                                      !(q:form).
                                          (q:form) IN (cl:form->bool) /\
                                          (pholds:(form->bool)->form->bool)
                                          (d:form->bool)
                                          (q:form)
                                          ==> (q:form) IN
                                              (cl:form->bool) /\
                                              (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then 
                                                  (F:bool)
                                                   else 
                                                  (d:form->bool)
                                                  (x:form))
                                              (q:form) [182]
                                      proof
                                        let q be form;
                                        (pholds:(form->bool)->form->bool)
                                        (d:form->bool)
                                        (q:form)
                                        ==> (q:form) IN (cl:form->bool)
                                        ==> (q:form) IN (cl:form->bool) /\
                                            (pholds:(form->bool)->form->bool)
                                            (\(x:form).
                                                 if (x:form) = (p:form)
                                                 then (F:bool)
                                                 else (d:form->bool)
                                                      (x:form))
                                            (q:form) [183]
                                        proof
                                          assume (pholds:(form->bool)->form->bool)
                                                 (d:form->bool)
                                                 (q:form) [184];
                                          assume (q:form) IN
                                                 (cl:form->bool) [185];
                                          (literal:form->bool) (q:form) [186]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,13,18,138,137,136,135,134,133,132,142,145,150,181,185,184;
                                          (q:form) = (p:form)
                                          ==> (atom:form->bool)
                                              (q:form)
                                          ==> (F:bool) [187]
                                          proof
                                            assume (q:form) = (p:form) [188];
                                          qed
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,142,145,150,181,185,184,188;
                                          ~((q:form) = (p:form))
                                          ==> (atom:form->bool)
                                              (q:form)
                                          ==> (d:form->bool) (q:form) [189]
                                          proof
                                            assume ~((q:form) =
                                                     (p:form)) [190];
                                          qed
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,142,145,150,181,185,184,190;
                                          (atom:form->bool) (q:form)
                                          ==> (if (q:form) = (p:form)
                                               then (F:bool)
                                               else (d:form->bool)
                                                    (q:form)) [191]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,138,137,136,135,134,133,132,142,145,150,181,185,184,187,189;
                                          (atom:form->bool) (q:form)
                                          ==> (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then (F:bool)
                                                   else (d:form->bool)
                                                        (x:form))
                                              (q:form) [192]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,142,145,150,181,185,184,191;
                                          !(r:form).
                                              (atom:form->bool)
                                              (r:form)
                                              ==> (pholds:(form->bool)->form->bool)
                                                  (d:form->bool)
                                                  ((Not:form->form)
                                                  (r:form))
                                              ==> (Not:form->form)
                                                  (r:form) IN
                                                  (cl:form->bool)
                                              ==> (pholds:(form->bool)->form->bool)
                                                  (\(x:form).
                                                       if (x:form) =
                                                          (p:form)
                                                       then 
                                                      (F:bool)
                                                       else 
                                                      (d:form->bool)
                                                      (x:form))
                                                  ((Not:form->form)
                                                  (r:form)) [193]
                                          proof
                                            let r be form;
                                            assume (atom:form->bool)
                                                   (r:form) [194];
                                            assume (pholds:(form->bool)->form->bool)
                                                   (d:form->bool)
                                                   ((Not:form->form)
                                                   (r:form)) [195];
                                            assume (Not:form->form)
                                                   (r:form) IN
                                                   (cl:form->bool) [196];
                                            (r:form) = (p:form)
                                            ==> ~(F:bool) [197]
                                            proof
                                              assume (r:form) =
                                                     (p:form) [198];
                                            qed
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,142,145,150,181,196,195,194,198;
                                            ~((r:form) = (p:form))
                                            ==> ~(d:form->bool)
                                                 (r:form) [199]
                                            proof
                                              assume ~((r:form) =
                                                       (p:form)) [200];
                                              ~(d:form->bool) (r:form) [201]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,142,145,150,181,196,195,194,200;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,142,145,150,181,196,195,194,200,201;
                                            ~(if (r:form) = (p:form)
                                              then (F:bool)
                                              else (d:form->bool)
                                                   (r:form)) [202]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,138,137,136,135,134,133,132,142,145,150,181,196,195,194,197,199;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,142,145,150,181,196,195,194,202;
                                          (?(q':form).
                                               (atom:form->bool)
                                               (q':form) /\
                                               (q:form) =
                                               (Not:form->form)
                                               (q':form))
                                          ==> (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then (F:bool)
                                                   else (d:form->bool)
                                                        (x:form))
                                              (q:form) [203]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:form")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))),9,13,18,138,137,136,135,134,133,132,142,145,150,181,185,184,193;
                                          (atom:form->bool) (q:form) \/
                                          (?(q':form).
                                               (atom:form->bool)
                                               (q':form) /\
                                               (q:form) =
                                               (Not:form->form)
                                               (q':form))
                                          ==> (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then (F:bool)
                                                   else (d:form->bool)
                                                        (x:form))
                                              (q:form) [204]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),9,13,18,138,137,136,135,134,133,132,142,145,150,181,185,184,192,203;
                                          (literal:form->bool) (q:form)
                                          ==> (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then (F:bool)
                                                   else (d:form->bool)
                                                        (x:form))
                                              (q:form) [205]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal]),9,13,18,138,137,136,135,134,133,132,142,145,150,181,185,184,204;
                                          (pholds:(form->bool)->form->bool)
                                          (\(x:form).
                                               if (x:form) = (p:form)
                                               then (F:bool)
                                               else (d:form->bool)
                                                    (x:form))
                                          (q:form) [206]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal q") MP_TAC),9,13,18,138,137,136,135,134,133,132,142,145,150,181,185,184,186,205;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,142,145,150,181,185,184,206;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,13,18,138,137,136,135,134,133,132,142,145,150,181,183;
                                      !(p':form).
                                          (p':form) IN (cl:form->bool) /\
                                          (pholds:(form->bool)->form->bool)
                                          (d:form->bool)
                                          (p':form)
                                          ==> (p':form) IN
                                              (cl:form->bool) /\
                                              (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then 
                                                  (F:bool)
                                                   else 
                                                  (d:form->bool)
                                                  (x:form))
                                              (p':form) [207]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form")),9,13,18,138,137,136,135,134,133,132,142,145,150,181,182;
                                      (?(p:form).
                                           (p:form) IN (cl:form->bool) /\
                                           (pholds:(form->bool)->form->bool)
                                           (d:form->bool)
                                           (p:form))
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (cl:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (\(x:form).
                                                    if 
                                                   (x:form) =
                                                   (p:form)
                                                    then 
                                                   (F:bool)
                                                    else 
                                                   (d:form->bool)
                                                   (x:form))
                                               (p':form)) [208]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),9,13,18,138,137,136,135,134,133,132,142,145,150,181,207;
                                      ((cl:form->bool) IN
                                       {(cl:form->bool) | 
                                       (cl:form->bool) IN
                                       (hyps:(form->bool)->bool) /\
                                       ~((p:form) IN (cl:form->bool)) /\
                                       ~((~~ :form->form) (p:form) IN
                                         (cl:form->bool))}
                                       ==> (?(p:form).
                                                (p:form) IN
                                                (cl:form->bool) /\
                                                (pholds:(form->bool)->form->bool)
                                                (d:form->bool)
                                                (p:form)))
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (cl:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (\(x:form).
                                                    if 
                                                   (x:form) =
                                                   (p:form)
                                                    then 
                                                   (F:bool)
                                                    else 
                                                   (d:form->bool)
                                                   (x:form))
                                               (p':form)) [209]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),9,13,18,138,137,136,135,134,133,132,142,145,150,181,208;
                                      ((cl:form->bool) IN
                                       {(cl:form->bool) | 
                                       (cl:form->bool) IN
                                       (hyps:(form->bool)->bool) /\
                                       ~((p:form) IN (cl:form->bool)) /\
                                       ~((~~ :form->form) (p:form) IN
                                         (cl:form->bool))} \/
                                       (cl:form->bool) IN
                                       {(cl:form->bool) | 
                                       ?(cl1:form->bool) 
                                           (cl2:form->bool).
                                           (cl1:form->bool) IN
                                           (hyps:(form->bool)->bool) /\
                                           (cl2:form->bool) IN
                                           (hyps:(form->bool)->bool) /\
                                           (p:form) IN (cl1:form->bool) /\
                                           ~((~~ :form->form) (p:form) IN
                                             (cl1:form->bool)) /\
                                           (~~ :form->form) (p:form) IN
                                           (cl2:form->bool) /\
                                           ~((p:form) IN
                                             (cl2:form->bool)) /\
                                           (cl:form->bool) =
                                           (resolve:form->(form->bool)->(form->bool)->form->bool)
                                           (p:form)
                                           (cl1:form->bool)
                                           (cl2:form->bool)}
                                       ==> (?(p:form).
                                                (p:form) IN
                                                (cl:form->bool) /\
                                                (pholds:(form->bool)->form->bool)
                                                (d:form->bool)
                                                (p:form)))
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (cl:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (\(x:form).
                                                    if 
                                                   (x:form) =
                                                   (p:form)
                                                    then 
                                                   (F:bool)
                                                    else 
                                                   (d:form->bool)
                                                   (x:form))
                                               (p':form)) [210]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "((a ==> c) ==> d) ==> (a \\/ b ==> c) ==> d"))),9,13,18,138,137,136,135,134,133,132,142,145,150,181,209;
                                      ((cl:form->bool) IN
                                       {(cl:form->bool) | 
                                       (cl:form->bool) IN
                                       (hyps:(form->bool)->bool) /\
                                       ~((p:form) IN (cl:form->bool)) /\
                                       ~((~~ :form->form) (p:form) IN
                                         (cl:form->bool))} UNION
                                       {(cl:form->bool) | 
                                       ?(cl1:form->bool) 
                                           (cl2:form->bool).
                                           (cl1:form->bool) IN
                                           (hyps:(form->bool)->bool) /\
                                           (cl2:form->bool) IN
                                           (hyps:(form->bool)->bool) /\
                                           (p:form) IN (cl1:form->bool) /\
                                           ~((~~ :form->form) (p:form) IN
                                             (cl1:form->bool)) /\
                                           (~~ :form->form) (p:form) IN
                                           (cl2:form->bool) /\
                                           ~((p:form) IN
                                             (cl2:form->bool)) /\
                                           (cl:form->bool) =
                                           (resolve:form->(form->bool)->(form->bool)->form->bool)
                                           (p:form)
                                           (cl1:form->bool)
                                           (cl2:form->bool)}
                                       ==> (?(p:form).
                                                (p:form) IN
                                                (cl:form->bool) /\
                                                (pholds:(form->bool)->form->bool)
                                                (d:form->bool)
                                                (p:form)))
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (cl:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (\(x:form).
                                                    if 
                                                   (x:form) =
                                                   (p:form)
                                                    then 
                                                   (F:bool)
                                                    else 
                                                   (d:form->bool)
                                                   (x:form))
                                               (p':form)) [211]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION]),9,13,18,138,137,136,135,134,133,132,142,145,150,181,210;
                                      ((cl:form->bool) IN
                                       (hyps':(form->bool)->bool)
                                       ==> (?(p:form).
                                                (p:form) IN
                                                (cl:form->bool) /\
                                                (pholds:(form->bool)->form->bool)
                                                (d:form->bool)
                                                (p:form)))
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (cl:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (\(x:form).
                                                    if 
                                                   (x:form) =
                                                   (p:form)
                                                    then 
                                                   (F:bool)
                                                    else 
                                                   (d:form->bool)
                                                   (x:form))
                                               (p':form)) [212]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,138,137,136,135,134,133,132,142,145,150,181,211;
                                      (!(x:form->bool).
                                           (x:form->bool) IN
                                           (hyps':(form->bool)->bool)
                                           ==> (?(p:form).
                                                    (p:form) IN
                                                    (x:form->bool) /\
                                                    (pholds:(form->bool)->form->bool)
                                                    (d:form->bool)
                                                    (p:form)))
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (cl:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (\(x:form).
                                                    if 
                                                   (x:form) =
                                                   (p:form)
                                                    then 
                                                   (F:bool)
                                                    else 
                                                   (d:form->bool)
                                                   (x:form))
                                               (p':form)) [213]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "cl:form->bool")))),9,13,18,138,137,136,135,134,133,132,142,145,150,181,212;
                                      ?(p':form).
                                          (p':form) IN (cl:form->bool) /\
                                          (pholds:(form->bool)->form->bool)
                                          (\(x:form).
                                               if (x:form) = (p:form)
                                               then (F:bool)
                                               else (d:form->bool)
                                                    (x:form))
                                          (p':form) [214]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!x. x IN hyps' ==> (?p. p IN x /\\ pholds d p)")),9,13,18,138,137,136,135,134,133,132,140,142,145,150,181,213;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),9,13,18,138,137,136,135,134,133,132,140,142,145,150,181,214;
                                    ?(p':form).
                                        (p':form) IN (cl:form->bool) /\
                                        (pholds:(form->bool)->form->bool)
                                        (\(x:form).
                                             if (x:form) = (p:form)
                                             then (F:bool)
                                             else (d:form->bool)
                                                  (x:form))
                                        (p':form) [215]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p:form IN cl")),9,13,18,138,137,136,135,134,133,132,140,142,145,150,151,180;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),9,13,18,138,137,136,135,134,133,132,140,142,145,150,215;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "~~p IN cl")),9,13,18,138,137,136,135,134,133,132,140,142,145,146,149;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),9,13,18,138,137,136,135,134,133,132,140,142,144;
                              !(x:form->bool).
                                  (x:form->bool) IN
                                  (hyps:(form->bool)->bool)
                                  ==> (?(p':form).
                                           (p':form) IN (x:form->bool) /\
                                           (pholds:(form->bool)->form->bool)
                                           (\(x:form).
                                              if 
                                             (x:form) = (p:form)
                                              then 
                                             (F:bool)
                                              else 
                                             (d:form->bool)
                                             (x:form))
                                           (p':form)) [216]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "cl:form->bool")),9,13,18,138,137,136,135,134,133,132,140,142,143;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x:form. if x = p then F else d(x)")),9,13,18,138,137,136,135,134,133,132,140,142,216;
                            ~(!(cl:form->bool).
                                  (cl:form->bool) IN
                                  (hyps:(form->bool)->bool) /\
                                  (p:form) IN (cl:form->bool) /\
                                  ~((~~ :form->form) (p:form) IN
                                    (cl:form->bool))
                                  ==> (?(q:form).
                                          (q:form) IN
                                          (cl:form->bool) DELETE
                                          (p:form) /\
                                          (pholds:(form->bool)->form->bool)
                                          (d:form->bool)
                                          (q:form)))
                            ==> (?(v:form->bool).
                                     !(x:form->bool).
                                         (x:form->bool) IN
                                         (hyps:(form->bool)->bool)
                                         ==> 
                                         (?(p:form).
                                          (p:form) IN (x:form->bool) /\
                                          (pholds:(form->bool)->form->bool)
                                          (v:form->bool)
                                          (p:form))) [217]
                            proof
                              assume ~(!(cl:form->bool).
                                           (cl:form->bool) IN
                                           (hyps:(form->bool)->bool) /\
                                           (p:form) IN (cl:form->bool) /\
                                           ~((~~ :form->form) (p:form) IN
                                             (cl:form->bool))
                                           ==> (?(q:form).
                                                    (q:form) IN
                                                    (cl:form->bool) DELETE
                                                    (p:form) /\
                                                    (pholds:(form->bool)->form->bool)
                                                    (d:form->bool)
                                                    (q:form))) [218];
                              !(cl1:form->bool).
                                  (!(q:form).
                                       ~((q:form) IN
                                         (cl1:form->bool) DELETE
                                         (p:form) /\
                                         (pholds:(form->bool)->form->bool)
                                         (d:form->bool)
                                         (q:form)))
                                  ==> ~((~~ :form->form) (p:form) IN
                                        (cl1:form->bool))
                                  ==> (p:form) IN (cl1:form->bool)
                                  ==> (cl1:form->bool) IN
                                      (hyps:(form->bool)->bool)
                                  ==> (?(v:form->bool).
                                           !(x:form->bool).
                                            (x:form->bool) IN
                                            (hyps:(form->bool)->bool)
                                            ==> 
                                            (?(p:form).
                                            (p:form) IN (x:form->bool) /\
                                            (pholds:(form->bool)->form->bool)
                                            (v:form->bool)
                                            (p:form))) [219]
                              proof
                                let cl1 be form->bool;
                                assume !(q:form).
                                           ~((q:form) IN
                                             (cl1:form->bool) DELETE
                                             (p:form) /\
                                             (pholds:(form->bool)->form->bool)
                                             (d:form->bool)
                                             (q:form)) [220];
                                assume ~((~~ :form->form) (p:form) IN
                                         (cl1:form->bool)) [221];
                                assume (p:form) IN (cl1:form->bool) [222];
                                assume (cl1:form->bool) IN
                                       (hyps:(form->bool)->bool) [223];
                                (!(cl:form->bool).
                                     (cl:form->bool) IN
                                     (hyps:(form->bool)->bool) /\
                                     (~~ :form->form) (p:form) IN
                                     (cl:form->bool) /\
                                     ~((p:form) IN (cl:form->bool))
                                     ==> (?(q:form).
                                              (q:form) IN
                                              (cl:form->bool) DELETE
                                              (~~ :form->form) (p:form) /\
                                              (pholds:(form->bool)->form->bool)
                                              (d:form->bool)
                                              (q:form)))
                                ==> (?(v:form->bool).
                                         !(x:form->bool).
                                             (x:form->bool) IN
                                             (hyps:(form->bool)->bool)
                                             ==> 
                                             (?(p:form).
                                              (p:form) IN
                                              (x:form->bool) /\
                                              (pholds:(form->bool)->form->bool)
                                              (v:form->bool)
                                              (p:form))) [224]
                                proof
                                  assume !(cl:form->bool).
                                             (cl:form->bool) IN
                                             (hyps:(form->bool)->bool) /\
                                             (~~ :form->form) (p:form) IN
                                             (cl:form->bool) /\
                                             ~((p:form) IN
                                               (cl:form->bool))
                                             ==> (?(q:form).
                                                      (q:form) IN
                                                      (cl:form->bool) DELETE
                                                      (~~ :form->form)
                                                      (p:form) /\
                                                      (pholds:(form->bool)->form->bool)
                                                      (d:form->bool)
                                                      (q:form)) [225];
                                  !(cl:form->bool).
                                      (cl:form->bool) IN
                                      (hyps:(form->bool)->bool)
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (cl:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (\(x:form).
                                                if 
                                               (x:form) = (p:form)
                                                then 
                                               (T:bool)
                                                else 
                                               (d:form->bool)
                                               (x:form))
                                               (p':form)) [226]
                                  proof
                                    let cl be form->bool;
                                    (cl:form->bool) IN
                                    (hyps:(form->bool)->bool)
                                    ==> (?(p':form).
                                             (p':form) IN
                                             (cl:form->bool) /\
                                             (pholds:(form->bool)->form->bool)
                                             (\(x:form).
                                                  if 
                                                 (x:form) =
                                                 (p:form)
                                                  then 
                                                 (T:bool)
                                                  else 
                                                 (d:form->bool)
                                                 (x:form))
                                             (p':form)) [227]
                                    proof
                                      assume (cl:form->bool) IN
                                             (hyps:(form->bool)->bool) [228];
                                      (p:form) IN (cl:form->bool)
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (cl:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (\(x:form).
                                                    if 
                                                   (x:form) =
                                                   (p:form)
                                                    then 
                                                   (T:bool)
                                                    else 
                                                   (d:form->bool)
                                                   (x:form))
                                               (p':form)) [229]
                                      proof
                                        assume (p:form) IN
                                               (cl:form->bool) [230];
                                        (p:form) IN (cl:form->bool) /\
                                        (pholds:(form->bool)->form->bool)
                                        (\(x:form).
                                             if (x:form) = (p:form)
                                             then (T:bool)
                                             else (d:form->bool)
                                                  (x:form))
                                        (p:form) [231]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [PHOLDS_NEGATE;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,225,228,230;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:form")),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,225,228,230,231;
                                      ~((p:form) IN (cl:form->bool))
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (cl:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (\(x:form).
                                                    if 
                                                   (x:form) =
                                                   (p:form)
                                                    then 
                                                   (T:bool)
                                                    else 
                                                   (d:form->bool)
                                                   (x:form))
                                               (p':form)) [232]
                                      proof
                                        assume ~((p:form) IN
                                                 (cl:form->bool)) [233];
                                        (~~ :form->form) (p:form) IN
                                        (cl:form->bool)
                                        ==> (?(p':form).
                                                 (p':form) IN
                                                 (cl:form->bool) /\
                                                 (pholds:(form->bool)->form->bool)
                                                 (\(x:form).
                                                      if 
                                                     (x:form) =
                                                     (p:form)
                                                      then 
                                                     (T:bool)
                                                      else 
                                                     (d:form->bool)
                                                     (x:form))
                                                 (p':form)) [234]
                                        proof
                                          assume (~~ :form->form)
                                                 (p:form) IN
                                                 (cl:form->bool) [235];
                                          !(q:form).
                                              (q:form) IN
                                              (cl:form->bool) DELETE
                                              (~~ :form->form) (p:form) /\
                                              (pholds:(form->bool)->form->bool)
                                              (d:form->bool)
                                              (q:form)
                                              ==> (q:form) IN
                                                  (cl:form->bool) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (\(x:form).
                                                       if 
                                                      (x:form) =
                                                      (p:form)
                                                       then 
                                                      (T:bool)
                                                       else 
                                                      (d:form->bool)
                                                      (x:form))
                                                  (q:form) [236]
                                          proof
                                            let q be form;
                                            (pholds:(form->bool)->form->bool)
                                            (d:form->bool)
                                            (q:form)
                                            ==> ~((q:form) =
                                                  (~~ :form->form)
                                                  (p:form))
                                            ==> (q:form) IN
                                                (cl:form->bool)
                                            ==> (q:form) IN
                                                (cl:form->bool) /\
                                                (pholds:(form->bool)->form->bool)
                                                (\(x:form).
                                                     if (x:form) =
                                                        (p:form)
                                                     then (T:bool)
                                                     else (d:form->bool)
                                                          (x:form))
                                                (q:form) [237]
                                            proof
                                              assume (pholds:(form->bool)->form->bool)
                                                     (d:form->bool)
                                                     (q:form) [238];
                                              assume ~((q:form) =
                                                       (~~ :form->form)
                                                       (p:form)) [239];
                                              assume (q:form) IN
                                                     (cl:form->bool) [240];
                                              (literal:form->bool)
                                              (q:form) [241]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,240,239,238;
                                              (q:form) = (p:form)
                                              ==> (atom:form->bool)
                                                  (q:form)
                                              ==> (T:bool) [242]
                                              proof
                                                assume (q:form) =
                                                       (p:form) [243];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,240,239,238,243;
                                              ~((q:form) = (p:form))
                                              ==> (atom:form->bool)
                                                  (q:form)
                                              ==> (d:form->bool)
                                                  (q:form) [244]
                                              proof
                                                assume ~((q:form) =
                                                         (p:form)) [245];
                                                (atom:form->bool)
                                                (q:form)
                                                ==> (d:form->bool)
                                                    (q:form) [246]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,240,239,238,245;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,240,239,238,245,246;
                                              (atom:form->bool)
                                              (q:form)
                                              ==> (if (q:form) =
                                                      (p:form)
                                                   then (T:bool)
                                                   else (d:form->bool)
                                                        (q:form)) [247]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,240,239,238,242,244;
                                              (atom:form->bool)
                                              (q:form)
                                              ==> (pholds:(form->bool)->form->bool)
                                                  (\(x:form).
                                                       if (x:form) =
                                                          (p:form)
                                                       then (T:bool)
                                                       else (d:form->bool)
                                                            (x:form))
                                                  (q:form) [248]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,240,239,238,247;
                                              !(r:form).
                                                  (atom:form->bool)
                                                  (r:form)
                                                  ==> (pholds:(form->bool)->form->bool)
                                                      (d:form->bool)
                                                      ((Not:form->form)
                                                      (r:form))
                                                  ==> ~((Not:form->form)
                                                        (r:form) =
                                                        (~~ :form->form)
                                                        (p:form))
                                                  ==> (Not:form->form)
                                                      (r:form) IN
                                                      (cl:form->bool)
                                                  ==> (pholds:(form->bool)->form->bool)
                                                      (\(x:form).
                                                           if 
                                                          (x:form) =
                                                          (p:form)
                                                           then 
                                                          (T:bool)
                                                           else 
                                                          (d:form->bool)
                                                          (x:form))
                                                      ((Not:form->form)
                                                      (r:form)) [249]
                                              proof
                                                let r be form;
                                                assume (atom:form->bool)
                                                       (r:form) [250];
                                                assume (pholds:(form->bool)->form->bool)
                                                       (d:form->bool)
                                                       ((Not:form->form)
                                                       (r:form)) [251];
                                                assume ~((Not:form->form)
                                                         (r:form) =
                                                         (~~ :form->form)
                                                         (p:form)) [252];
                                                assume (Not:form->form)
                                                       (r:form) IN
                                                       (cl:form->bool) [253];
                                                (r:form) = (p:form)
                                                ==> ~(T:bool) [254]
                                                proof
                                                  assume (r:form) =
                                                         (p:form) [255];
                                                  (F:bool) [256]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0";
  NEGATE_ATOM]),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,253,252,251,250,255;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,253,252,251,250,255,256;
                                                ~((r:form) = (p:form))
                                                ==> ~(d:form->bool)
                                                     (r:form) [257]
                                                proof
                                                  assume ~((r:form) =
                                                           (p:form)) [258];
                                                  ~(d:form->bool)
                                                   (r:form) [259]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0";
  NEGATE_ATOM]),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,253,252,251,250,258;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,253,252,251,250,258,259;
                                                ~(if (r:form) =
                                                     (p:form)
                                                  then (T:bool)
                                                  else (d:form->bool)
                                                       (r:form)) [260]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,253,252,251,250,254,257;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,253,252,251,250,260;
                                              (?(q':form).
                                                   (atom:form->bool)
                                                   (q':form) /\
                                                   (q:form) =
                                                   (Not:form->form)
                                                   (q':form))
                                              ==> (pholds:(form->bool)->form->bool)
                                                  (\(x:form).
                                                       if (x:form) =
                                                          (p:form)
                                                       then (T:bool)
                                                       else (d:form->bool)
                                                            (x:form))
                                                  (q:form) [261]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:form")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,240,239,238,249;
                                              (atom:form->bool)
                                              (q:form) \/
                                              (?(q':form).
                                                   (atom:form->bool)
                                                   (q':form) /\
                                                   (q:form) =
                                                   (Not:form->form)
                                                   (q':form))
                                              ==> (pholds:(form->bool)->form->bool)
                                                  (\(x:form).
                                                       if (x:form) =
                                                          (p:form)
                                                       then (T:bool)
                                                       else (d:form->bool)
                                                            (x:form))
                                                  (q:form) [262]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,240,239,238,248,261;
                                              (literal:form->bool)
                                              (q:form)
                                              ==> (pholds:(form->bool)->form->bool)
                                                  (\(x:form).
                                                       if (x:form) =
                                                          (p:form)
                                                       then (T:bool)
                                                       else (d:form->bool)
                                                            (x:form))
                                                  (q:form) [263]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal]),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,240,239,238,262;
                                              (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then (T:bool)
                                                   else (d:form->bool)
                                                        (x:form))
                                              (q:form) [264]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal q") MP_TAC),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,240,239,238,241,263;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,240,239,238,264;
                                            ((q:form) IN
                                             (cl:form->bool) /\
                                             ~((q:form) =
                                               (~~ :form->form)
                                               (p:form))) /\
                                            (pholds:(form->bool)->form->bool)
                                            (d:form->bool)
                                            (q:form)
                                            ==> (q:form) IN
                                                (cl:form->bool) /\
                                                (pholds:(form->bool)->form->bool)
                                                (\(x:form).
                                                     if (x:form) =
                                                        (p:form)
                                                     then (T:bool)
                                                     else (d:form->bool)
                                                          (x:form))
                                                (q:form) [265]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,237;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE]),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,265;
                                          (?(q:form).
                                               (q:form) IN
                                               (cl:form->bool) DELETE
                                               (~~ :form->form)
                                               (p:form) /\
                                               (pholds:(form->bool)->form->bool)
                                               (d:form->bool)
                                               (q:form))
                                          ==> (?(p':form).
                                                   (p':form) IN
                                                   (cl:form->bool) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (\(x:form).
                                                        if 
                                                       (x:form) =
                                                       (p:form)
                                                        then 
                                                       (T:bool)
                                                        else 
                                                       (d:form->bool)
                                                       (x:form))
                                                   (p':form)) [266]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,236;
                                          ((cl:form->bool) IN
                                           (hyps:(form->bool)->bool) /\
                                           (~~ :form->form) (p:form) IN
                                           (cl:form->bool) /\
                                           ~((p:form) IN
                                             (cl:form->bool))
                                           ==> (?(q:form).
                                                    (q:form) IN
                                                    (cl:form->bool) DELETE
                                                    (~~ :form->form)
                                                    (p:form) /\
                                                    (pholds:(form->bool)->form->bool)
                                                    (d:form->bool)
                                                    (q:form)))
                                          ==> (?(p':form).
                                                   (p':form) IN
                                                   (cl:form->bool) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (\(x:form).
                                                        if 
                                                       (x:form) =
                                                       (p:form)
                                                        then 
                                                       (T:bool)
                                                        else 
                                                       (d:form->bool)
                                                       (x:form))
                                                   (p':form)) [267]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,266;
                                          (!(cl:form->bool).
                                               (cl:form->bool) IN
                                               (hyps:(form->bool)->bool) /\
                                               (~~ :form->form)
                                               (p:form) IN
                                               (cl:form->bool) /\
                                               ~((p:form) IN
                                                 (cl:form->bool))
                                               ==> (?(q:form).
                                                        (q:form) IN
                                                        (cl:form->bool) DELETE
                                                        (~~ :form->form)
                                                        (p:form) /\
                                                        (pholds:(form->bool)->form->bool)
                                                        (d:form->bool)
                                                        (q:form)))
                                          ==> (?(p':form).
                                                   (p':form) IN
                                                   (cl:form->bool) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (\(x:form).
                                                        if 
                                                       (x:form) =
                                                       (p:form)
                                                        then 
                                                       (T:bool)
                                                        else 
                                                       (d:form->bool)
                                                       (x:form))
                                                   (p':form)) [268]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "cl:form->bool")))),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,228,233,235,267;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!cl. cl IN hyps /\\ ~~p IN cl /\\ ~(p IN cl)\n             ==> (?q. q IN cl DELETE ~~p /\\ pholds d q)")),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,225,228,233,235,268;
                                        ~((~~ :form->form) (p:form) IN
                                          (cl:form->bool))
                                        ==> (?(p':form).
                                                 (p':form) IN
                                                 (cl:form->bool) /\
                                                 (pholds:(form->bool)->form->bool)
                                                 (\(x:form).
                                                      if 
                                                     (x:form) =
                                                     (p:form)
                                                      then 
                                                     (T:bool)
                                                      else 
                                                     (d:form->bool)
                                                     (x:form))
                                                 (p':form)) [269]
                                        proof
                                          assume ~((~~ :form->form)
                                                   (p:form) IN
                                                   (cl:form->bool)) [270];
                                          !(q:form).
                                              (q:form) IN
                                              (cl:form->bool) /\
                                              (pholds:(form->bool)->form->bool)
                                              (d:form->bool)
                                              (q:form)
                                              ==> (q:form) IN
                                                  (cl:form->bool) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (\(x:form).
                                                       if 
                                                      (x:form) =
                                                      (p:form)
                                                       then 
                                                      (T:bool)
                                                       else 
                                                      (d:form->bool)
                                                      (x:form))
                                                  (q:form) [271]
                                          proof
                                            let q be form;
                                            (pholds:(form->bool)->form->bool)
                                            (d:form->bool)
                                            (q:form)
                                            ==> (q:form) IN
                                                (cl:form->bool)
                                            ==> (q:form) IN
                                                (cl:form->bool) /\
                                                (pholds:(form->bool)->form->bool)
                                                (\(x:form).
                                                     if (x:form) =
                                                        (p:form)
                                                     then (T:bool)
                                                     else (d:form->bool)
                                                          (x:form))
                                                (q:form) [272]
                                            proof
                                              assume (pholds:(form->bool)->form->bool)
                                                     (d:form->bool)
                                                     (q:form) [273];
                                              assume (q:form) IN
                                                     (cl:form->bool) [274];
                                              (literal:form->bool)
                                              (q:form) [275]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,274,273;
                                              (q:form) = (p:form)
                                              ==> (atom:form->bool)
                                                  (q:form)
                                              ==> (T:bool) [276]
                                              proof
                                                assume (q:form) =
                                                       (p:form) [277];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,274,273,277;
                                              ~((q:form) = (p:form))
                                              ==> (atom:form->bool)
                                                  (q:form)
                                              ==> (d:form->bool)
                                                  (q:form) [278]
                                              proof
                                                assume ~((q:form) =
                                                         (p:form)) [279];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,274,273,279;
                                              (atom:form->bool)
                                              (q:form)
                                              ==> (if (q:form) =
                                                      (p:form)
                                                   then (T:bool)
                                                   else (d:form->bool)
                                                        (q:form)) [280]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,274,273,276,278;
                                              (atom:form->bool)
                                              (q:form)
                                              ==> (pholds:(form->bool)->form->bool)
                                                  (\(x:form).
                                                       if (x:form) =
                                                          (p:form)
                                                       then (T:bool)
                                                       else (d:form->bool)
                                                            (x:form))
                                                  (q:form) [281]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,274,273,280;
                                              !(r:form).
                                                  (atom:form->bool)
                                                  (r:form)
                                                  ==> (pholds:(form->bool)->form->bool)
                                                      (d:form->bool)
                                                      ((Not:form->form)
                                                      (r:form))
                                                  ==> (Not:form->form)
                                                      (r:form) IN
                                                      (cl:form->bool)
                                                  ==> (pholds:(form->bool)->form->bool)
                                                      (\(x:form).
                                                           if 
                                                          (x:form) =
                                                          (p:form)
                                                           then 
                                                          (T:bool)
                                                           else 
                                                          (d:form->bool)
                                                          (x:form))
                                                      ((Not:form->form)
                                                      (r:form)) [282]
                                              proof
                                                let r be form;
                                                assume (atom:form->bool)
                                                       (r:form) [283];
                                                assume (pholds:(form->bool)->form->bool)
                                                       (d:form->bool)
                                                       ((Not:form->form)
                                                       (r:form)) [284];
                                                assume (Not:form->form)
                                                       (r:form) IN
                                                       (cl:form->bool) [285];
                                                (r:form) = (p:form)
                                                ==> ~(T:bool) [286]
                                                proof
                                                  assume (r:form) =
                                                         (p:form) [287];
                                                  (F:bool) [288]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_ATOM]),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,285,284,283,287;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,285,284,283,287,288;
                                                ~((r:form) = (p:form))
                                                ==> ~(d:form->bool)
                                                     (r:form) [289]
                                                proof
                                                  assume ~((r:form) =
                                                           (p:form)) [290];
                                                  ~(d:form->bool)
                                                   (r:form) [291]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,285,284,283,290;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,285,284,283,290,291;
                                                ~(if (r:form) =
                                                     (p:form)
                                                  then (T:bool)
                                                  else (d:form->bool)
                                                       (r:form)) [292]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,285,284,283,286,289;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PHOLDS;
  Miz3_import_facts.get "@binding:Logic/resolution.ml:70:4:PHOLDS_ATOM:0"]),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,285,284,283,292;
                                              (?(q':form).
                                                   (atom:form->bool)
                                                   (q':form) /\
                                                   (q:form) =
                                                   (Not:form->form)
                                                   (q':form))
                                              ==> (pholds:(form->bool)->form->bool)
                                                  (\(x:form).
                                                       if (x:form) =
                                                          (p:form)
                                                       then (T:bool)
                                                       else (d:form->bool)
                                                            (x:form))
                                                  (q:form) [293]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:form")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,274,273,282;
                                              (atom:form->bool)
                                              (q:form) \/
                                              (?(q':form).
                                                   (atom:form->bool)
                                                   (q':form) /\
                                                   (q:form) =
                                                   (Not:form->form)
                                                   (q':form))
                                              ==> (pholds:(form->bool)->form->bool)
                                                  (\(x:form).
                                                       if (x:form) =
                                                          (p:form)
                                                       then (T:bool)
                                                       else (d:form->bool)
                                                            (x:form))
                                                  (q:form) [294]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,274,273,281,293;
                                              (literal:form->bool)
                                              (q:form)
                                              ==> (pholds:(form->bool)->form->bool)
                                                  (\(x:form).
                                                       if (x:form) =
                                                          (p:form)
                                                       then (T:bool)
                                                       else (d:form->bool)
                                                            (x:form))
                                                  (q:form) [295]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal]),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,274,273,294;
                                              (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then (T:bool)
                                                   else (d:form->bool)
                                                        (x:form))
                                              (q:form) [296]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal q") MP_TAC),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,274,273,275,295;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,274,273,296;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,272;
                                          !(p':form).
                                              (p':form) IN
                                              (cl:form->bool) /\
                                              (pholds:(form->bool)->form->bool)
                                              (d:form->bool)
                                              (p':form)
                                              ==> (p':form) IN
                                                  (cl:form->bool) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (\(x:form).
                                                       if 
                                                      (x:form) =
                                                      (p:form)
                                                       then 
                                                      (T:bool)
                                                       else 
                                                      (d:form->bool)
                                                      (x:form))
                                                  (p':form) [297]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form")),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,271;
                                          (?(p:form).
                                               (p:form) IN
                                               (cl:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (d:form->bool)
                                               (p:form))
                                          ==> (?(p':form).
                                                   (p':form) IN
                                                   (cl:form->bool) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (\(x:form).
                                                        if 
                                                       (x:form) =
                                                       (p:form)
                                                        then 
                                                       (T:bool)
                                                        else 
                                                       (d:form->bool)
                                                       (x:form))
                                                   (p':form)) [298]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,297;
                                          ((cl:form->bool) IN
                                           {(cl:form->bool) | 
                                           (cl:form->bool) IN
                                           (hyps:(form->bool)->bool) /\
                                           ~((p:form) IN
                                             (cl:form->bool)) /\
                                           ~((~~ :form->form) (p:form) IN
                                             (cl:form->bool))}
                                           ==> (?(p:form).
                                                    (p:form) IN
                                                    (cl:form->bool) /\
                                                    (pholds:(form->bool)->form->bool)
                                                    (d:form->bool)
                                                    (p:form)))
                                          ==> (?(p':form).
                                                   (p':form) IN
                                                   (cl:form->bool) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (\(x:form).
                                                        if 
                                                       (x:form) =
                                                       (p:form)
                                                        then 
                                                       (T:bool)
                                                        else 
                                                       (d:form->bool)
                                                       (x:form))
                                                   (p':form)) [299]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,298;
                                          ((cl:form->bool) IN
                                           {(cl:form->bool) | 
                                           (cl:form->bool) IN
                                           (hyps:(form->bool)->bool) /\
                                           ~((p:form) IN
                                             (cl:form->bool)) /\
                                           ~((~~ :form->form) (p:form) IN
                                             (cl:form->bool))} \/
                                           (cl:form->bool) IN
                                           {(cl:form->bool) | 
                                           ?(cl1:form->bool) 
                                               (cl2:form->bool).
                                               (cl1:form->bool) IN
                                               (hyps:(form->bool)->bool) /\
                                               (cl2:form->bool) IN
                                               (hyps:(form->bool)->bool) /\
                                               (p:form) IN
                                               (cl1:form->bool) /\
                                               ~((~~ :form->form)
                                                 (p:form) IN
                                                 (cl1:form->bool)) /\
                                               (~~ :form->form)
                                               (p:form) IN
                                               (cl2:form->bool) /\
                                               ~((p:form) IN
                                                 (cl2:form->bool)) /\
                                               (cl:form->bool) =
                                               (resolve:form->(form->bool)->(form->bool)->form->bool)
                                               (p:form)
                                               (cl1:form->bool)
                                               (cl2:form->bool)}
                                           ==> (?(p:form).
                                                    (p:form) IN
                                                    (cl:form->bool) /\
                                                    (pholds:(form->bool)->form->bool)
                                                    (d:form->bool)
                                                    (p:form)))
                                          ==> (?(p':form).
                                                   (p':form) IN
                                                   (cl:form->bool) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (\(x:form).
                                                        if 
                                                       (x:form) =
                                                       (p:form)
                                                        then 
                                                       (T:bool)
                                                        else 
                                                       (d:form->bool)
                                                       (x:form))
                                                   (p':form)) [300]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "((a ==> c) ==> d) ==> (a \\/ b ==> c) ==> d"))),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,299;
                                          ((cl:form->bool) IN
                                           {(cl:form->bool) | 
                                           (cl:form->bool) IN
                                           (hyps:(form->bool)->bool) /\
                                           ~((p:form) IN
                                             (cl:form->bool)) /\
                                           ~((~~ :form->form) (p:form) IN
                                             (cl:form->bool))} UNION
                                           {(cl:form->bool) | 
                                           ?(cl1:form->bool) 
                                               (cl2:form->bool).
                                               (cl1:form->bool) IN
                                               (hyps:(form->bool)->bool) /\
                                               (cl2:form->bool) IN
                                               (hyps:(form->bool)->bool) /\
                                               (p:form) IN
                                               (cl1:form->bool) /\
                                               ~((~~ :form->form)
                                                 (p:form) IN
                                                 (cl1:form->bool)) /\
                                               (~~ :form->form)
                                               (p:form) IN
                                               (cl2:form->bool) /\
                                               ~((p:form) IN
                                                 (cl2:form->bool)) /\
                                               (cl:form->bool) =
                                               (resolve:form->(form->bool)->(form->bool)->form->bool)
                                               (p:form)
                                               (cl1:form->bool)
                                               (cl2:form->bool)}
                                           ==> (?(p:form).
                                                    (p:form) IN
                                                    (cl:form->bool) /\
                                                    (pholds:(form->bool)->form->bool)
                                                    (d:form->bool)
                                                    (p:form)))
                                          ==> (?(p':form).
                                                   (p':form) IN
                                                   (cl:form->bool) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (\(x:form).
                                                        if 
                                                       (x:form) =
                                                       (p:form)
                                                        then 
                                                       (T:bool)
                                                        else 
                                                       (d:form->bool)
                                                       (x:form))
                                                   (p':form)) [301]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION]),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,300;
                                          ((cl:form->bool) IN
                                           (hyps':(form->bool)->bool)
                                           ==> (?(p:form).
                                                    (p:form) IN
                                                    (cl:form->bool) /\
                                                    (pholds:(form->bool)->form->bool)
                                                    (d:form->bool)
                                                    (p:form)))
                                          ==> (?(p':form).
                                                   (p':form) IN
                                                   (cl:form->bool) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (\(x:form).
                                                        if 
                                                       (x:form) =
                                                       (p:form)
                                                        then 
                                                       (T:bool)
                                                        else 
                                                       (d:form->bool)
                                                       (x:form))
                                                   (p':form)) [302]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,301;
                                          (!(x:form->bool).
                                               (x:form->bool) IN
                                               (hyps':(form->bool)->bool)
                                               ==> (?(p:form).
                                                        (p:form) IN
                                                        (x:form->bool) /\
                                                        (pholds:(form->bool)->form->bool)
                                                        (d:form->bool)
                                                        (p:form)))
                                          ==> (?(p':form).
                                                   (p':form) IN
                                                   (cl:form->bool) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (\(x:form).
                                                        if 
                                                       (x:form) =
                                                       (p:form)
                                                        then 
                                                       (T:bool)
                                                        else 
                                                       (d:form->bool)
                                                       (x:form))
                                                   (p':form)) [303]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "cl:form->bool")))),9,13,18,138,137,136,135,134,133,132,223,222,221,220,225,228,233,270,302;
                                          ?(p':form).
                                              (p':form) IN
                                              (cl:form->bool) /\
                                              (pholds:(form->bool)->form->bool)
                                              (\(x:form).
                                                   if (x:form) =
                                                      (p:form)
                                                   then (T:bool)
                                                   else (d:form->bool)
                                                        (x:form))
                                              (p':form) [304]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!x. x IN hyps' ==> (?p. p IN x /\\ pholds d p)")),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,225,228,233,270,303;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,225,228,233,270,304;
                                        ?(p':form).
                                            (p':form) IN
                                            (cl:form->bool) /\
                                            (pholds:(form->bool)->form->bool)
                                            (\(x:form).
                                                 if (x:form) = (p:form)
                                                 then (T:bool)
                                                 else (d:form->bool)
                                                      (x:form))
                                            (p':form) [305]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "~~p IN cl")),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,225,228,233,234,269;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,225,228,233,305;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p:form IN cl")),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,225,228,229,232;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,225,227;
                                  !(x:form->bool).
                                      (x:form->bool) IN
                                      (hyps:(form->bool)->bool)
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (x:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (\(x:form).
                                                if 
                                               (x:form) = (p:form)
                                                then 
                                               (T:bool)
                                                else 
                                               (d:form->bool)
                                               (x:form))
                                               (p':form)) [306]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "cl:form->bool")),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,225,226;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x:form. if x = p then T else d(x)")),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,225,306;
                                ~(!(cl:form->bool).
                                      (cl:form->bool) IN
                                      (hyps:(form->bool)->bool) /\
                                      (~~ :form->form) (p:form) IN
                                      (cl:form->bool) /\
                                      ~((p:form) IN (cl:form->bool))
                                      ==> (?(q:form).
                                              (q:form) IN
                                              (cl:form->bool) DELETE
                                              (~~ :form->form) (p:form) /\
                                              (pholds:(form->bool)->form->bool)
                                              (d:form->bool)
                                              (q:form)))
                                ==> (?(v:form->bool).
                                         !(x:form->bool).
                                             (x:form->bool) IN
                                             (hyps:(form->bool)->bool)
                                             ==> 
                                             (?(p:form).
                                              (p:form) IN
                                              (x:form->bool) /\
                                              (pholds:(form->bool)->form->bool)
                                              (v:form->bool)
                                              (p:form))) [307]
                                proof
                                  assume ~(!(cl:form->bool).
                                               (cl:form->bool) IN
                                               (hyps:(form->bool)->bool) /\
                                               (~~ :form->form)
                                               (p:form) IN
                                               (cl:form->bool) /\
                                               ~((p:form) IN
                                                 (cl:form->bool))
                                               ==> (?(q:form).
                                                       (q:form) IN
                                                       (cl:form->bool) DELETE
                                                       (~~ :form->form)
                                                       (p:form) /\
                                                       (pholds:(form->bool)->form->bool)
                                                       (d:form->bool)
                                                       (q:form))) [308];
                                  !(cl2:form->bool).
                                      (!(q:form).
                                           ~((q:form) IN
                                             (cl2:form->bool) DELETE
                                             (~~ :form->form) (p:form) /\
                                             (pholds:(form->bool)->form->bool)
                                             (d:form->bool)
                                             (q:form)))
                                      ==> ~((p:form) IN
                                            (cl2:form->bool))
                                      ==> (~~ :form->form) (p:form) IN
                                          (cl2:form->bool)
                                      ==> (cl2:form->bool) IN
                                          (hyps:(form->bool)->bool)
                                      ==> (?(v:form->bool).
                                               !(x:form->bool).
                                                (x:form->bool) IN
                                                (hyps:(form->bool)->bool)
                                                ==> 
                                                (?(p:form).
                                                (p:form) IN
                                                (x:form->bool) /\
                                                (pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                (p:form))) [309]
                                  proof
                                    let cl2 be form->bool;
                                    assume !(q:form).
                                               ~((q:form) IN
                                                 (cl2:form->bool) DELETE
                                                 (~~ :form->form)
                                                 (p:form) /\
                                                 (pholds:(form->bool)->form->bool)
                                                 (d:form->bool)
                                                 (q:form)) [310];
                                    assume ~((p:form) IN
                                             (cl2:form->bool)) [311];
                                    assume (~~ :form->form) (p:form) IN
                                           (cl2:form->bool) [312];
                                    assume (cl2:form->bool) IN
                                           (hyps:(form->bool)->bool) [313];
                                    ?(cl1':form->bool) 
                                        (cl2':form->bool).
                                        (cl1':form->bool) IN
                                        (hyps:(form->bool)->bool) /\
                                        (cl2':form->bool) IN
                                        (hyps:(form->bool)->bool) /\
                                        (p:form) IN (cl1':form->bool) /\
                                        ~((~~ :form->form) (p:form) IN
                                          (cl1':form->bool)) /\
                                        (~~ :form->form) (p:form) IN
                                        (cl2':form->bool) /\
                                        ~((p:form) IN
                                          (cl2':form->bool)) /\
                                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (p:form)
                                        (cl1:form->bool)
                                        (cl2:form->bool) =
                                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (p:form)
                                        (cl1':form->bool)
                                        (cl2':form->bool) [314]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,13,18,138,137,136,135,134,133,132,223,222,221,220,313,312,311,310;
                                    (resolve:form->(form->bool)->(form->bool)->form->bool)
                                    (p:form)
                                    (cl1:form->bool)
                                    (cl2:form->bool) IN
                                    {(cl:form->bool) | 
                                    ?(cl1:form->bool) 
                                        (cl2:form->bool).
                                        (cl1:form->bool) IN
                                        (hyps:(form->bool)->bool) /\
                                        (cl2:form->bool) IN
                                        (hyps:(form->bool)->bool) /\
                                        (p:form) IN (cl1:form->bool) /\
                                        ~((~~ :form->form) (p:form) IN
                                          (cl1:form->bool)) /\
                                        (~~ :form->form) (p:form) IN
                                        (cl2:form->bool) /\
                                        ~((p:form) IN (cl2:form->bool)) /\
                                        (cl:form->bool) =
                                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (p:form)
                                        (cl1:form->bool)
                                        (cl2:form->bool)} [315]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),9,13,18,138,137,136,135,134,133,132,223,222,221,220,313,312,311,310,314;
                                    ~(?(p':form).
                                          ((p':form) IN
                                           (cl1:form->bool) DELETE
                                           (p:form) \/
                                           (p':form) IN
                                           (cl2:form->bool) DELETE
                                           (~~ :form->form) (p:form)) /\
                                          (pholds:(form->bool)->form->bool)
                                          (d:form->bool)
                                          (p':form)) [316]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,13,18,138,137,136,135,134,133,132,223,222,221,220,313,312,311,310;
                                    ~(?(p':form).
                                          (p':form) IN
                                          (resolve:form->(form->bool)->(form->bool)->form->bool)
                                          (p:form)
                                          (cl1:form->bool)
                                          (cl2:form->bool) /\
                                          (pholds:(form->bool)->form->bool)
                                          (d:form->bool)
                                          (p':form)) [317]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; IN_UNION]),9,13,18,138,137,136,135,134,133,132,223,222,221,220,313,312,311,310,316;
                                    (resolve:form->(form->bool)->(form->bool)->form->bool)
                                    (p:form)
                                    (cl1:form->bool)
                                    (cl2:form->bool) IN
                                    {(cl:form->bool) | 
                                    ?(cl1:form->bool) 
                                        (cl2:form->bool).
                                        (cl1:form->bool) IN
                                        (hyps:(form->bool)->bool) /\
                                        (cl2:form->bool) IN
                                        (hyps:(form->bool)->bool) /\
                                        (p:form) IN (cl1:form->bool) /\
                                        ~((~~ :form->form) (p:form) IN
                                          (cl1:form->bool)) /\
                                        (~~ :form->form) (p:form) IN
                                        (cl2:form->bool) /\
                                        ~((p:form) IN (cl2:form->bool)) /\
                                        (cl:form->bool) =
                                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (p:form)
                                        (cl1:form->bool)
                                        (cl2:form->bool)} /\
                                    ~(?(p':form).
                                          (p':form) IN
                                          (resolve:form->(form->bool)->(form->bool)->form->bool)
                                          (p:form)
                                          (cl1:form->bool)
                                          (cl2:form->bool) /\
                                          (pholds:(form->bool)->form->bool)
                                          (d:form->bool)
                                          (p':form)) [318]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,138,137,136,135,134,133,132,223,222,221,220,313,312,311,310,315,317;
                                    ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (p:form)
                                      (cl1:form->bool)
                                      (cl2:form->bool) IN
                                      {(cl:form->bool) | 
                                      (cl:form->bool) IN
                                      (hyps:(form->bool)->bool) /\
                                      ~((p:form) IN (cl:form->bool)) /\
                                      ~((~~ :form->form) (p:form) IN
                                        (cl:form->bool))} \/
                                      (resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (p:form)
                                      (cl1:form->bool)
                                      (cl2:form->bool) IN
                                      {(cl:form->bool) | 
                                      ?(cl1:form->bool) 
                                          (cl2:form->bool).
                                          (cl1:form->bool) IN
                                          (hyps:(form->bool)->bool) /\
                                          (cl2:form->bool) IN
                                          (hyps:(form->bool)->bool) /\
                                          (p:form) IN (cl1:form->bool) /\
                                          ~((~~ :form->form) (p:form) IN
                                            (cl1:form->bool)) /\
                                          (~~ :form->form) (p:form) IN
                                          (cl2:form->bool) /\
                                          ~((p:form) IN
                                            (cl2:form->bool)) /\
                                          (cl:form->bool) =
                                          (resolve:form->(form->bool)->(form->bool)->form->bool)
                                          (p:form)
                                          (cl1:form->bool)
                                          (cl2:form->bool)}
                                      ==> (?(p':form).
                                               (p':form) IN
                                               (resolve:form->(form->bool)->(form->bool)->form->bool)
                                               (p:form)
                                               (cl1:form->bool)
                                               (cl2:form->bool) /\
                                               (pholds:(form->bool)->form->bool)
                                               (d:form->bool)
                                               (p':form))) [319]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "b /\\ ~c ==> ~(a \\/ b ==> c)"))),9,13,18,138,137,136,135,134,133,132,223,222,221,220,313,312,311,310,318;
                                    ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                     (p:form)
                                     (cl1:form->bool)
                                     (cl2:form->bool) IN
                                     {(cl:form->bool) | 
                                     (cl:form->bool) IN
                                     (hyps:(form->bool)->bool) /\
                                     ~((p:form) IN (cl:form->bool)) /\
                                     ~((~~ :form->form) (p:form) IN
                                       (cl:form->bool))} UNION
                                     {(cl:form->bool) | 
                                     ?(cl1:form->bool) 
                                         (cl2:form->bool).
                                         (cl1:form->bool) IN
                                         (hyps:(form->bool)->bool) /\
                                         (cl2:form->bool) IN
                                         (hyps:(form->bool)->bool) /\
                                         (p:form) IN (cl1:form->bool) /\
                                         ~((~~ :form->form) (p:form) IN
                                           (cl1:form->bool)) /\
                                         (~~ :form->form) (p:form) IN
                                         (cl2:form->bool) /\
                                         ~((p:form) IN
                                           (cl2:form->bool)) /\
                                         (cl:form->bool) =
                                         (resolve:form->(form->bool)->(form->bool)->form->bool)
                                         (p:form)
                                         (cl1:form->bool)
                                         (cl2:form->bool)}
                                     ==> (?(p':form).
                                              (p':form) IN
                                              (resolve:form->(form->bool)->(form->bool)->form->bool)
                                              (p:form)
                                              (cl1:form->bool)
                                              (cl2:form->bool) /\
                                              (pholds:(form->bool)->form->bool)
                                              (d:form->bool)
                                              (p':form)))
                                    ==> (F:bool) [320]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION]),9,13,18,138,137,136,135,134,133,132,223,222,221,220,313,312,311,310,319;
                                    ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                     (p:form)
                                     (cl1:form->bool)
                                     (cl2:form->bool) IN
                                     (hyps':(form->bool)->bool)
                                     ==> (?(p':form).
                                              (p':form) IN
                                              (resolve:form->(form->bool)->(form->bool)->form->bool)
                                              (p:form)
                                              (cl1:form->bool)
                                              (cl2:form->bool) /\
                                              (pholds:(form->bool)->form->bool)
                                              (d:form->bool)
                                              (p':form)))
                                    ==> (F:bool) [321]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hyps'"),9,13,18,138,137,136,135,134,133,132,223,222,221,220,313,312,311,310,320;
                                    ~(!(x:form->bool).
                                          (x:form->bool) IN
                                          (hyps':(form->bool)->bool)
                                          ==> (?(p:form).
                                                  (p:form) IN
                                                  (x:form->bool) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (d:form->bool)
                                                  (p:form))) [322]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "resolve p cl1 cl2")))),9,13,18,138,137,136,135,134,133,132,223,222,221,220,313,312,311,310,321;
                                    (!(x:form->bool).
                                         (x:form->bool) IN
                                         (hyps':(form->bool)->bool)
                                         ==> (?(p:form).
                                                  (p:form) IN
                                                  (x:form->bool) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (d:form->bool)
                                                  (p:form)))
                                    ==> (?(v:form->bool).
                                             !(x:form->bool).
                                                 (x:form->bool) IN
                                                 (hyps:(form->bool)->bool)
                                                 ==> 
                                                 (?(p:form).
                                                  (p:form) IN
                                                  (x:form->bool) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  (p:form))) [323]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~a ==> a ==> b"))),9,13,18,138,137,136,135,134,133,132,223,222,221,220,313,312,311,310,322;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!x. x IN hyps' ==> (?p. p IN x /\\ pholds d p)")),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,313,312,311,310,323;
                                  (?(cl:form->bool).
                                       ((cl:form->bool) IN
                                        (hyps:(form->bool)->bool) /\
                                        (~~ :form->form) (p:form) IN
                                        (cl:form->bool) /\
                                        ~((p:form) IN (cl:form->bool))) /\
                                       (!(q:form).
                                            ~((q:form) IN
                                              (cl:form->bool) DELETE
                                              (~~ :form->form) (p:form) /\
                                              (pholds:(form->bool)->form->bool)
                                              (d:form->bool)
                                              (q:form))))
                                  ==> (?(v:form->bool).
                                           !(x:form->bool).
                                               (x:form->bool) IN
                                               (hyps:(form->bool)->bool)
                                               ==> 
                                               (?(p:form).
                                                (p:form) IN
                                                (x:form->bool) /\
                                                (pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                (p:form))) [324]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "cl2:form->bool") STRIP_ASSUME_TAC)),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,309;
                                  (?(cl:form->bool).
                                       ~((cl:form->bool) IN
                                         (hyps:(form->bool)->bool) /\
                                         (~~ :form->form) (p:form) IN
                                         (cl:form->bool) /\
                                         ~((p:form) IN (cl:form->bool))
                                         ==> (?(q:form).
                                                (q:form) IN
                                                (cl:form->bool) DELETE
                                                (~~ :form->form)
                                                (p:form) /\
                                                (pholds:(form->bool)->form->bool)
                                                (d:form->bool)
                                                (q:form))))
                                  ==> (?(v:form->bool).
                                           !(x:form->bool).
                                               (x:form->bool) IN
                                               (hyps:(form->bool)->bool)
                                               ==> 
                                               (?(p:form).
                                                (p:form) IN
                                                (x:form->bool) /\
                                                (pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                (p:form))) [325]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP; NOT_EXISTS_THM]),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,324;
                                  ?(v:form->bool).
                                      !(x:form->bool).
                                          (x:form->bool) IN
                                          (hyps:(form->bool)->bool)
                                          ==> (?(p:form).
                                                (p:form) IN
                                                (x:form->bool) /\
                                                (pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                (p:form)) [326]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_FORALL_THM]))),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,308,325;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,308,326;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term
     "!cl. cl IN hyps /\\ ~~p IN cl /\\ ~(p IN cl)\n         ==> ?q. q IN (cl DELETE ~~p) /\\ pholds d q")),9,13,18,138,137,136,135,134,133,132,140,223,222,221,220,224,307;
                              (?(cl:form->bool).
                                   ((cl:form->bool) IN
                                    (hyps:(form->bool)->bool) /\
                                    (p:form) IN (cl:form->bool) /\
                                    ~((~~ :form->form) (p:form) IN
                                      (cl:form->bool))) /\
                                   (!(q:form).
                                        ~((q:form) IN
                                          (cl:form->bool) DELETE
                                          (p:form) /\
                                          (pholds:(form->bool)->form->bool)
                                          (d:form->bool)
                                          (q:form))))
                              ==> (?(v:form->bool).
                                       !(x:form->bool).
                                           (x:form->bool) IN
                                           (hyps:(form->bool)->bool)
                                           ==> 
                                           (?(p:form).
                                            (p:form) IN (x:form->bool) /\
                                            (pholds:(form->bool)->form->bool)
                                            (v:form->bool)
                                            (p:form))) [327]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "cl1:form->bool") STRIP_ASSUME_TAC)),9,13,18,138,137,136,135,134,133,132,140,219;
                              (?(cl:form->bool).
                                   ~((cl:form->bool) IN
                                     (hyps:(form->bool)->bool) /\
                                     (p:form) IN (cl:form->bool) /\
                                     ~((~~ :form->form) (p:form) IN
                                       (cl:form->bool))
                                     ==> (?(q:form).
                                            (q:form) IN
                                            (cl:form->bool) DELETE
                                            (p:form) /\
                                            (pholds:(form->bool)->form->bool)
                                            (d:form->bool)
                                            (q:form))))
                              ==> (?(v:form->bool).
                                       !(x:form->bool).
                                           (x:form->bool) IN
                                           (hyps:(form->bool)->bool)
                                           ==> 
                                           (?(p:form).
                                            (p:form) IN (x:form->bool) /\
                                            (pholds:(form->bool)->form->bool)
                                            (v:form->bool)
                                            (p:form))) [328]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP; NOT_EXISTS_THM]),9,13,18,138,137,136,135,134,133,132,140,327;
                              ?(v:form->bool).
                                  !(x:form->bool).
                                      (x:form->bool) IN
                                      (hyps:(form->bool)->bool)
                                      ==> (?(p:form).
                                            (p:form) IN (x:form->bool) /\
                                            (pholds:(form->bool)->form->bool)
                                            (v:form->bool)
                                            (p:form)) [329]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_FORALL_THM]))),9,13,18,138,137,136,135,134,133,132,140,218,328;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),9,13,18,138,137,136,135,134,133,132,140,218,329;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term
     "!cl. cl IN hyps /\\ p IN cl /\\ ~(~~p IN cl)\n         ==> ?q. q IN (cl DELETE p) /\\ pholds d q")),9,13,18,138,137,136,135,134,133,132,140,141,217;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PHOLDS_INTERP]),9,13,18,138,137,136,135,134,133,132,139;
                        (!(x:form->bool).
                             (x:form->bool) IN
                             (hyps':(form->bool)->bool)
                             ==> (pholds:(form->bool)->form->bool)
                                 (d:form->bool)
                                 ((interp:(form->bool)->form)
                                 (x:form->bool)))
                        ==> (?(v:form->bool).
                                 !(x:form->bool).
                                     (x:form->bool) IN
                                     (hyps:(form->bool)->bool)
                                     ==> 
                                     (pholds:(form->bool)->form->bool)
                                     (v:form->bool)
                                     ((interp:(form->bool)->form)
                                     (x:form->bool))) [330]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [clause])),9,13,18,16,21,76,75,74,78,129,131;
                        (!(x:form->bool) 
                             (p:form).
                             (p:form) =
                             (interp:(form->bool)->form) (x:form->bool)
                             ==> (x:form->bool) IN
                                 (hyps':(form->bool)->bool)
                             ==> (pholds:(form->bool)->form->bool)
                                 (d:form->bool)
                                 ((interp:(form->bool)->form)
                                 (x:form->bool)))
                        ==> (?(v:form->bool).
                                 !(x:form->bool) 
                                     (p:form).
                                     (p:form) =
                                     (interp:(form->bool)->form)
                                     (x:form->bool)
                                     ==> 
                                     (x:form->bool) IN
                                     (hyps:(form->bool)->bool)
                                     ==> 
                                     (pholds:(form->bool)->form->bool)
                                     (v:form->bool)
                                     ((interp:(form->bool)->form)
                                     (x:form->bool))) [331]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL]),9,13,18,16,21,76,75,74,78,129,330;
                        (!(x:form->bool) 
                             (p:form).
                             (p:form) =
                             (interp:(form->bool)->form) (x:form->bool) /\
                             (x:form->bool) IN
                             (hyps':(form->bool)->bool)
                             ==> (pholds:(form->bool)->form->bool)
                                 (d:form->bool)
                                 ((interp:(form->bool)->form)
                                 (x:form->bool)))
                        ==> (?(v:form->bool).
                                 !(x:form->bool) 
                                     (p:form).
                                     (p:form) =
                                     (interp:(form->bool)->form)
                                     (x:form->bool) /\
                                     (x:form->bool) IN
                                     (hyps:(form->bool)->bool)
                                     ==> 
                                     (pholds:(form->bool)->form->bool)
                                     (v:form->bool)
                                     ((interp:(form->bool)->form)
                                     (x:form->bool))) [332]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [IMP_CONJ]),9,13,18,16,21,76,75,74,78,129,331;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),9,13,18,16,21,76,75,74,78,129,332;
                      !(v:form->bool).
                          (!(p:form) 
                               (x:form->bool).
                               (p:form) =
                               (interp:(form->bool)->form)
                               (x:form->bool) /\
                               (x:form->bool) IN
                               (hyps':(form->bool)->bool)
                               ==> (pholds:(form->bool)->form->bool)
                                   (v:form->bool)
                                   ((interp:(form->bool)->form)
                                   (x:form->bool)))
                          ==> (?(v:form->bool).
                                   !(p:form) 
                                    (x:form->bool).
                                    (p:form) =
                                    (interp:(form->bool)->form)
                                    (x:form->bool) /\
                                    (x:form->bool) IN
                                    (hyps:(form->bool)->bool)
                                    ==> 
                                    (pholds:(form->bool)->form->bool)
                                    (v:form->bool)
                                    (
                                    (interp:(form->bool)->form)
                                    (x:form->bool))) [333]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "d:form->bool")),9,13,18,16,21,76,75,74,78,129,130;
                      (psatisfiable:(form->bool)->bool)
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (hyps':(form->bool)->bool))
                      ==> (psatisfiable:(form->bool)->bool)
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (hyps:(form->bool)->bool)) [334]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [psatisfiable; IN_IMAGE; LEFT_IMP_EXISTS_THM]),9,13,18,16,21,76,75,74,78,129,333;
                      ~(psatisfiable:(form->bool)->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (hyps:(form->bool)->bool))
                      ==> ~(psatisfiable:(form->bool)->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (hyps':(form->bool)->bool)) [335]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~a ==> ~b <=> b ==> a")]),9,13,18,16,21,76,75,74,78,129,334;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~psatisfiable (IMAGE interp hyps)")),9,13,18,16,15,21,76,75,74,78,129,335;
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps':(form->bool)->bool)) <
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool)) /\
                    ((!(cl:form->bool).
                          (cl:form->bool) IN (hyps':(form->bool)->bool)
                          ==> (clause:(form->bool)->bool)
                              (cl:form->bool))
                     ==> ~(psatisfiable:(form->bool)->bool)
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (hyps':(form->bool)->bool))) [336]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,76,75,74,78,127,128;
                    (!(cl:form->bool).
                         (cl:form->bool) IN (hyps':(form->bool)->bool)
                         ==> (clause:(form->bool)->bool)
                             (cl:form->bool)) /\
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps':(form->bool)->bool)) <
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool)) /\
                    ((!(cl:form->bool).
                          (cl:form->bool) IN (hyps':(form->bool)->bool)
                          ==> (clause:(form->bool)->bool)
                              (cl:form->bool))
                     ==> ~(psatisfiable:(form->bool)->bool)
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (hyps':(form->bool)->bool))) [337]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,76,75,74,78,97,336;
                    (FINITE:((form->bool)->bool)->bool)
                    (hyps':(form->bool)->bool) /\
                    (!(cl:form->bool).
                         (cl:form->bool) IN (hyps':(form->bool)->bool)
                         ==> (clause:(form->bool)->bool)
                             (cl:form->bool)) /\
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps':(form->bool)->bool)) <
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool)) /\
                    ((!(cl:form->bool).
                          (cl:form->bool) IN (hyps':(form->bool)->bool)
                          ==> (clause:(form->bool)->bool)
                              (cl:form->bool))
                     ==> ~(psatisfiable:(form->bool)->bool)
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (hyps':(form->bool)->bool))) [338]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,76,75,74,78,96,337;
                    ((presproof:((form->bool)->bool)->(form->bool)->bool)
                     (hyps':(form->bool)->bool)
                     {}
                     ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                         (hyps:(form->bool)->bool)
                         {}) /\
                    (FINITE:((form->bool)->bool)->bool)
                    (hyps':(form->bool)->bool) /\
                    (!(cl:form->bool).
                         (cl:form->bool) IN (hyps':(form->bool)->bool)
                         ==> (clause:(form->bool)->bool)
                             (cl:form->bool)) /\
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps':(form->bool)->bool)) <
                    (CARD:(form->bool)->num)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (hyps:(form->bool)->bool)) /\
                    ((!(cl:form->bool).
                          (cl:form->bool) IN (hyps':(form->bool)->bool)
                          ==> (clause:(form->bool)->bool)
                              (cl:form->bool))
                     ==> ~(psatisfiable:(form->bool)->bool)
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (hyps':(form->bool)->bool))) [339]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,13,18,16,15,21,76,75,74,78,83,338;
                    ((CARD:(form->bool)->num)
                     ((UNIONS:((form->bool)->bool)->form->bool)
                     (hyps':(form->bool)->bool)) <
                     (CARD:(form->bool)->num)
                     ((UNIONS:((form->bool)->bool)->form->bool)
                     (hyps:(form->bool)->bool)) /\
                     (FINITE:((form->bool)->bool)->bool)
                     (hyps':(form->bool)->bool) /\
                     (!(cl:form->bool).
                          (cl:form->bool) IN (hyps':(form->bool)->bool)
                          ==> (clause:(form->bool)->bool)
                              (cl:form->bool)) /\
                     ~(psatisfiable:(form->bool)->bool)
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (hyps':(form->bool)->bool))
                     ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                         (hyps':(form->bool)->bool)
                         {})
                    ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                        (hyps:(form->bool)->bool)
                        {} [340]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(e ==> f) /\\ b /\\ c /\\ a /\\ (c ==> d)\n    ==> (a /\\ b /\\ c /\\ d ==> e) ==> f"))),9,13,18,16,15,21,76,75,74,78,339;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "hyps':(form->bool)->bool")))),9,13,18,16,15,21,76,75,74,78,340;
                  (!(hyps':(form->bool)->bool).
                       (CARD:(form->bool)->num)
                       ((UNIONS:((form->bool)->bool)->form->bool)
                       (hyps':(form->bool)->bool)) <
                       (CARD:(form->bool)->num)
                       ((UNIONS:((form->bool)->bool)->form->bool)
                       (hyps:(form->bool)->bool)) /\
                       (FINITE:((form->bool)->bool)->bool)
                       (hyps':(form->bool)->bool) /\
                       (!(cl:form->bool).
                            (cl:form->bool) IN
                            (hyps':(form->bool)->bool)
                            ==> (clause:(form->bool)->bool)
                                (cl:form->bool)) /\
                       ~(psatisfiable:(form->bool)->bool)
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (hyps':(form->bool)->bool))
                       ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                           (hyps':(form->bool)->bool)
                           {})
                  ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                      (hyps:(form->bool)->bool)
                      {} [341]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "hyps' = {cl | cl IN hyps /\\ ~(p IN cl) /\\ ~(~~p IN cl)} UNION\n                      {cl | ?cl1 cl2. cl1 IN hyps /\\ cl2 IN hyps /\\\n                                      p IN cl1 /\\ ~(~~p IN cl1) /\\\n                                      ~~p IN cl2 /\\ ~(p IN cl2) /\\\n                                      (cl = resolve p cl1 cl2)}")),9,13,18,16,15,21,76,75,74,77;
                  (!(hyps:(form->bool)->bool).
                       (CARD:(form->bool)->num)
                       ((UNIONS:((form->bool)->bool)->form->bool)
                       (hyps:(form->bool)->bool)) <
                       (n:num) /\
                       (FINITE:((form->bool)->bool)->bool)
                       (hyps:(form->bool)->bool) /\
                       (!(cl:form->bool).
                            (cl:form->bool) IN
                            (hyps:(form->bool)->bool)
                            ==> (clause:(form->bool)->bool)
                                (cl:form->bool)) /\
                       ~(psatisfiable:(form->bool)->bool)
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (hyps:(form->bool)->bool))
                       ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                           (hyps:(form->bool)->bool)
                           {})
                  ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                      (hyps:(form->bool)->bool)
                      {} [342] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "CARD (UNIONS hyps :form->bool) = n")
  ((o) SUBST1_TAC SYM)),9,13,18,17,16,15,21,76,75,74,341;
                  (!(hyps:(form->bool)->bool) 
                       (m:num).
                       (m:num) =
                       (CARD:(form->bool)->num)
                       ((UNIONS:((form->bool)->bool)->form->bool)
                       (hyps:(form->bool)->bool))
                       ==> (CARD:(form->bool)->num)
                           ((UNIONS:((form->bool)->bool)->form->bool)
                           (hyps:(form->bool)->bool)) <
                           (n:num) /\
                           (FINITE:((form->bool)->bool)->bool)
                           (hyps:(form->bool)->bool) /\
                           (!(cl:form->bool).
                                (cl:form->bool) IN
                                (hyps:(form->bool)->bool)
                                ==> 
                                (clause:(form->bool)->bool)
                                (cl:form->bool)) /\
                           ~(psatisfiable:(form->bool)->bool)
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (hyps:(form->bool)->bool))
                       ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                           (hyps:(form->bool)->bool)
                           {})
                  ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                      (hyps:(form->bool)->bool)
                      {} [343]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL]),9,13,18,17,16,15,21,76,75,74,342;
                  (!(m:num) (hyps:(form->bool)->bool).
                       (m:num) =
                       (CARD:(form->bool)->num)
                       ((UNIONS:((form->bool)->bool)->form->bool)
                       (hyps:(form->bool)->bool))
                       ==> (CARD:(form->bool)->num)
                           ((UNIONS:((form->bool)->bool)->form->bool)
                           (hyps:(form->bool)->bool)) <
                           (n:num) /\
                           (FINITE:((form->bool)->bool)->bool)
                           (hyps:(form->bool)->bool) /\
                           (!(cl:form->bool).
                                (cl:form->bool) IN
                                (hyps:(form->bool)->bool)
                                ==> 
                                (clause:(form->bool)->bool)
                                (cl:form->bool)) /\
                           ~(psatisfiable:(form->bool)->bool)
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (hyps:(form->bool)->bool))
                       ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                           (hyps:(form->bool)->bool)
                           {})
                  ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                      (hyps:(form->bool)->bool)
                      {} [344]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),9,13,18,17,16,15,21,76,75,74,343;
                  (!(m:num) (hyps:(form->bool)->bool).
                       (m:num) =
                       (CARD:(form->bool)->num)
                       ((UNIONS:((form->bool)->bool)->form->bool)
                       (hyps:(form->bool)->bool))
                       ==> (m:num) < (n:num) /\
                           (FINITE:((form->bool)->bool)->bool)
                           (hyps:(form->bool)->bool) /\
                           (!(cl:form->bool).
                                (cl:form->bool) IN
                                (hyps:(form->bool)->bool)
                                ==> 
                                (clause:(form->bool)->bool)
                                (cl:form->bool)) /\
                           ~(psatisfiable:(form->bool)->bool)
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (hyps:(form->bool)->bool))
                       ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                           (hyps:(form->bool)->bool)
                           {})
                  ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                      (hyps:(form->bool)->bool)
                      {} [345]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),9,13,18,17,16,15,21,76,75,74,344;
                  (!(m:num) (hyps:(form->bool)->bool).
                       (CARD:(form->bool)->num)
                       ((UNIONS:((form->bool)->bool)->form->bool)
                       (hyps:(form->bool)->bool)) =
                       (m:num)
                       ==> (m:num) < (n:num) /\
                           (FINITE:((form->bool)->bool)->bool)
                           (hyps:(form->bool)->bool) /\
                           (!(cl:form->bool).
                                (cl:form->bool) IN
                                (hyps:(form->bool)->bool)
                                ==> 
                                (clause:(form->bool)->bool)
                                (cl:form->bool)) /\
                           ~(psatisfiable:(form->bool)->bool)
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (hyps:(form->bool)->bool))
                       ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                           (hyps:(form->bool)->bool)
                           {})
                  ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                      (hyps:(form->bool)->bool)
                      {} [346]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [EQ_SYM_EQ]),9,13,18,17,16,15,21,76,75,74,345;
                  (!(m:num) (hyps:(form->bool)->bool).
                       (m:num) < (n:num)
                       ==> (FINITE:((form->bool)->bool)->bool)
                           (hyps:(form->bool)->bool) /\
                           (CARD:(form->bool)->num)
                           ((UNIONS:((form->bool)->bool)->form->bool)
                           (hyps:(form->bool)->bool)) =
                           (m:num) /\
                           (!(cl:form->bool).
                                (cl:form->bool) IN
                                (hyps:(form->bool)->bool)
                                ==> 
                                (clause:(form->bool)->bool)
                                (cl:form->bool)) /\
                           ~(psatisfiable:(form->bool)->bool)
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (hyps:(form->bool)->bool))
                       ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                           (hyps:(form->bool)->bool)
                           {})
                  ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                      (hyps:(form->bool)->bool)
                      {} [347]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT
     (parse_term
        "(a ==> b /\\ c /\\ d ==> e) <=>\n                         (c ==> a /\\ b /\\ d ==> e)")]),9,13,18,17,16,15,21,76,75,74,346;
                  (presproof:((form->bool)->bool)->(form->bool)->bool)
                  (hyps:(form->bool)->bool)
                  {} [348]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_FORALL_THM]))),4,9,13,18,17,16,15,21,76,75,74,347;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,9,13,18,17,16,15,21,76,75,74,348;
                (presproof:((form->bool)->bool)->(form->bool)->bool)
                (hyps:(form->bool)->bool)
                {} [349]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?p. atom p /\\ p IN UNIONS hyps /\\ ~~p IN UNIONS hyps")
  (X_CHOOSE_THEN (parse_term "p:form") STRIP_ASSUME_TAC)),4,9,13,18,17,16,15,21,72,73;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,9,13,18,17,16,15,21,349;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(UNIONS hyps :form->bool)") ASSUME_TAC),4,9,13,18,17,16,15,19,20;
            (FINITE:((form->bool)->bool)->bool)
            (hyps:(form->bool)->bool) /\
            (CARD:(form->bool)->num)
            ((UNIONS:((form->bool)->bool)->form->bool)
            (hyps:(form->bool)->bool)) =
            (n:num) /\
            (!(cl:form->bool).
                 (cl:form->bool) IN (hyps:(form->bool)->bool)
                 ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
            ~(psatisfiable:(form->bool)->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (hyps:(form->bool)->bool))
            ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
                (hyps:(form->bool)->bool)
                {} [350]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,9,13,14;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,9,13,350;
          (FINITE:((form->bool)->bool)->bool) (hyps:(form->bool)->bool) /\
          (CARD:(form->bool)->num)
          ((UNIONS:((form->bool)->bool)->form->bool)
          (hyps:(form->bool)->bool)) =
          (n:num) /\
          (!(cl:form->bool).
               (cl:form->bool) IN (hyps:(form->bool)->bool)
               ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
          ~(psatisfiable:(form->bool)->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (hyps:(form->bool)->bool))
          ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
              (hyps:(form->bool)->bool)
              {} [351]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "hyps:(form->bool)->bool = {}")),4,9,10,12;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),4,9,351;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "{}:form->bool IN hyps")),4,6,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "hyps:(form->bool)->bool")),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !(n:num) (hyps:(form->bool)->bool).
      (FINITE:((form->bool)->bool)->bool) (hyps:(form->bool)->bool) /\
      (CARD:(form->bool)->num)
      ((UNIONS:((form->bool)->bool)->form->bool)
      (hyps:(form->bool)->bool)) =
      (n:num) /\
      (!(cl:form->bool).
           (cl:form->bool) IN (hyps:(form->bool)->bool)
           ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
      ~(psatisfiable:(form->bool)->bool)
       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
        (interp:(form->bool)->form)
       (hyps:(form->bool)->bool))
      ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
          (hyps:(form->bool)->bool)
          {} [352] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
  (FINITE:((form->bool)->bool)->bool) (hyps:(form->bool)->bool) /\
  (!(cl:form->bool).
       (cl:form->bool) IN (hyps:(form->bool)->bool)
       ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
  ~(psatisfiable:(form->bool)->bool)
   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
    (interp:(form->bool)->form)
   (hyps:(form->bool)->bool))
  ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
      (hyps:(form->bool)->bool)
      {} [353] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!n hyps. FINITE hyps /\\\n             (CARD(UNIONS hyps) = n) /\\\n             (!cl. cl IN hyps ==> clause cl) /\\\n             ~(psatisfiable (IMAGE interp hyps))\n             ==> presproof hyps {}")
  (fun th -> MESON_TAC [th])),352;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMAGE_CLAUSE]),353;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Via compactness etc., avoid the finiteness assumption for simplicity.     *)
(* ------------------------------------------------------------------------- *)

let PRESPROOF_REFUTATION_COMPLETE = Miz3_inline.prove
 (`(!cl. cl IN hyps ==> clause cl) /\
   ~(psatisfiable {interp cl | cl IN hyps})
   ==> presproof hyps {}`,
  ("@binding:Logic/resolution.ml:393:4:PRESPROOF_REFUTATION_COMPLETE:0", {miz|parameter hyps be (form->bool)->bool;
(!(cl:form->bool).
     (cl:form->bool) IN (hyps:(form->bool)->bool)
     ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
~(psatisfiable:(form->bool)->bool)
 {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                (hyps:(form->bool)->bool)}
==> (presproof:((form->bool)->bool)->(form->bool)->bool)
    (hyps:(form->bool)->bool)
    {} [1]
proof
  ~(psatisfiable:(form->bool)->bool)
   {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                  (hyps:(form->bool)->bool)}
  ==> (!(cl:form->bool).
           (cl:form->bool) IN (hyps:(form->bool)->bool)
           ==> (clause:(form->bool)->bool) (cl:form->bool))
  ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
      (hyps:(form->bool)->bool)
      {} [2]
  proof
    assume ~(psatisfiable:(form->bool)->bool)
            {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                           (hyps:(form->bool)->bool)} [3];
    assume !(cl:form->bool).
               (cl:form->bool) IN (hyps:(form->bool)->bool)
               ==> (clause:(form->bool)->bool) (cl:form->bool) [4];
    !(t:form->bool).
        ~(psatisfiable:(form->bool)->bool) (t:form->bool)
        ==> (t:form->bool) SUBSET
            {(interp:(form->bool)->form) (cl:form->bool) | 
            (cl:form->bool) IN
            (hyps:(form->bool)->bool)}
        ==> (FINITE:(form->bool)->bool) (t:form->bool)
        ==> (?(hyps1:(form->bool)->bool).
                 (presproof:((form->bool)->bool)->(form->bool)->bool)
                 (hyps1:(form->bool)->bool)
                 {} /\
                 (hyps1:(form->bool)->bool) SUBSET
                 (hyps:(form->bool)->bool)) [5]
    proof
      let t be form->bool;
      assume ~(psatisfiable:(form->bool)->bool) (t:form->bool) [6];
      assume (t:form->bool) SUBSET
             {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                            (hyps:(form->bool)->bool)} [7];
      assume (FINITE:(form->bool)->bool) (t:form->bool) [8];
      (FINITE:(form->bool)->bool) (t:form->bool) /\
      (t:form->bool) SUBSET
      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
      (interp:(form->bool)->form)
      (hyps:(form->bool)->bool) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM IMAGE_CLAUSE]),4,3,8,7,6;
      ?(h:(form->bool)->bool).
          (FINITE:((form->bool)->bool)->bool) (h:(form->bool)->bool) /\
          (h:(form->bool)->bool) SUBSET (hyps:(form->bool)->bool) /\
          (t:form->bool) SUBSET
          (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
          (interp:(form->bool)->form)
          (h:(form->bool)->bool) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET_IMAGE_IMP),4,3,8,7,6,9;
      ?(h:(form->bool)->bool).
          (FINITE:((form->bool)->bool)->bool) (h:(form->bool)->bool) /\
          (h:(form->bool)->bool) SUBSET (hyps:(form->bool)->bool) /\
          (t:form->bool) SUBSET
          {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                         (h:(form->bool)->bool)} [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMAGE_CLAUSE]),4,3,8,7,6,10;
      !(h:(form->bool)->bool).
          (t:form->bool) SUBSET
          {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                         (h:(form->bool)->bool)}
          ==> (h:(form->bool)->bool) SUBSET (hyps:(form->bool)->bool)
          ==> (FINITE:((form->bool)->bool)->bool)
              (h:(form->bool)->bool)
          ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
              (h:(form->bool)->bool)
              {} [12]
      proof
        let h be (form->bool)->bool;
        assume (t:form->bool) SUBSET
               {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                              (h:(form->bool)->bool)} [13];
        assume (h:(form->bool)->bool) SUBSET (hyps:(form->bool)->bool) [14];
        assume (FINITE:((form->bool)->bool)->bool)
               (h:(form->bool)->bool) [15];
        !(cl:form->bool).
            (cl:form->bool) IN (h:(form->bool)->bool)
            ==> (clause:(form->bool)->bool) (cl:form->bool) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),4,3,8,7,6,15,14,13;
        ((((==>) :bool->bool->bool)
          ((((SUBSET) :(form->bool)->(form->bool)->bool)
            (t :form->bool))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :((form->bool)->bool)->bool)
              (\(cl :form->bool).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                   (cl :form->bool)) (h :(form->bool)->bool)))
                ((interp :(form->bool)->form) (cl :form->bool)))))))))
         ((((==>) :bool->bool->bool)
           (((~) :bool->bool)
            ((psatisfiable :(form->bool)->bool) (t :form->bool))))
          (((~) :bool->bool)
           ((psatisfiable :(form->bool)->bool)
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :((form->bool)->bool)->bool)
               (\(cl :form->bool).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                    (cl :form->bool)) (h :(form->bool)->bool)))
                 ((interp :(form->bool)->form) (cl :form->bool))))))))))) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC
  [PSATISFIABLE_MONO; TAUT (parse_term "b ==> ~c ==> ~a <=> a /\\ b ==> c")]),4,3,8,7,15,14;
        ~(psatisfiable:(form->bool)->bool)
         {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                        (h:(form->bool)->bool)} [18] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "~(psatisfiable t)";
  parse_term "t SUBSET {interp cl | cl IN h}"]),4,3,8,7,6,15,14,13,17;
        (!(cl:form->bool).
             (cl:form->bool) IN (h:(form->bool)->bool)
             ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
        ~(psatisfiable:(form->bool)->bool)
         {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                        (h:(form->bool)->bool)} [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,8,7,6,15,14,13,16,18;
        (FINITE:((form->bool)->bool)->bool) (h:(form->bool)->bool) /\
        (!(cl:form->bool).
             (cl:form->bool) IN (h:(form->bool)->bool)
             ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
        ~(psatisfiable:(form->bool)->bool)
         {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                        (h:(form->bool)->bool)} [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,7,6,15,14,13,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRESPROOF_REFUTATION_COMPLETE_FINITE),4,3,8,7,6,15,14,13,20;
      !(h:(form->bool)->bool).
          (FINITE:((form->bool)->bool)->bool) (h:(form->bool)->bool) /\
          (h:(form->bool)->bool) SUBSET (hyps:(form->bool)->bool) /\
          (t:form->bool) SUBSET
          {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                         (h:(form->bool)->bool)}
          ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
              (h:(form->bool)->bool)
              {} [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,8,7,6,12;
      !(h:(form->bool)->bool).
          (FINITE:((form->bool)->bool)->bool) (h:(form->bool)->bool) /\
          (h:(form->bool)->bool) SUBSET (hyps:(form->bool)->bool) /\
          (t:form->bool) SUBSET
          {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                         (h:(form->bool)->bool)}
          ==> (presproof:((form->bool)->bool)->(form->bool)->bool)
              (h:(form->bool)->bool)
              {} /\
              (h:(form->bool)->bool) SUBSET (hyps:(form->bool)->bool) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC []),4,3,8,7,6,21;
      (?(h:(form->bool)->bool).
           (FINITE:((form->bool)->bool)->bool) (h:(form->bool)->bool) /\
           (h:(form->bool)->bool) SUBSET (hyps:(form->bool)->bool) /\
           (t:form->bool) SUBSET
           {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                          (h:(form->bool)->bool)})
      ==> (?(hyps1:(form->bool)->bool).
               (presproof:((form->bool)->bool)->(form->bool)->bool)
               (hyps1:(form->bool)->bool)
               {} /\
               (hyps1:(form->bool)->bool) SUBSET
               (hyps:(form->bool)->bool)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,8,7,6,22;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?h. FINITE h /\\ h SUBSET hyps /\\ t SUBSET {interp cl | cl IN h}")
  MP_TAC),4,3,8,7,6,11,23;
    (?(t:form->bool).
         (FINITE:(form->bool)->bool) (t:form->bool) /\
         (t:form->bool) SUBSET
         {(interp:(form->bool)->form) (cl:form->bool) | (cl:form->bool) IN
                                                        (hyps:(form->bool)->bool)} /\
         ~(psatisfiable:(form->bool)->bool) (t:form->bool))
    ==> (?(hyps1:(form->bool)->bool).
             (presproof:((form->bool)->bool)->(form->bool)->bool)
             (hyps1:(form->bool)->bool)
             {} /\
             (hyps1:(form->bool)->bool) SUBSET
             (hyps:(form->bool)->bool)) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:form->bool") STRIP_ASSUME_TAC)),4,3,5;
    ?(hyps1:(form->bool)->bool).
        (presproof:((form->bool)->bool)->(form->bool)->bool)
        (hyps1:(form->bool)->bool)
        {} /\
        (hyps1:(form->bool)->bool) SUBSET (hyps:(form->bool)->bool) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP UNPSATISFIABLE_FINITE_SUBSET))),4,3,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC PRESPROOF_MONO),4,3,25;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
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
!(p:form).
    (negative:form->bool)
    ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) =
    (negative:form->bool) (p:form) [1]
proof
  !(a0:form) (a1:form).
      (?(q:form).
           (formsubst:(num->term)->form->form) (i:num->term) (a0:form) =
           (q:form) --> (False:form)) =
      (?(q:form). (a0:form) = (q:form) --> (False:form)) /\
      (?(q:form).
           (formsubst:(num->term)->form->form) (i:num->term) (a1:form) =
           (q:form) --> (False:form)) =
      (?(q:form). (a1:form) = (q:form) --> (False:form))
      ==> ((formsubst:(num->term)->form->form) (i:num->term) (a1:form) =
           (False:form)) =
          (a1:form) =
          (False:form) [2]
  proof
    let a0 be form;
    !(r:form).
        (?(q:form).
             (formsubst:(num->term)->form->form) (i:num->term)
             (a0:form) =
             (q:form) --> (False:form)) =
        (?(q:form). (a0:form) = (q:form) --> (False:form)) /\
        (?(q:form).
             (formsubst:(num->term)->form->form) (i:num->term) (r:form) =
             (q:form) --> (False:form)) =
        (?(q:form). (r:form) = (q:form) --> (False:form))
        ==> ((formsubst:(num->term)->form->form) (i:num->term) (r:form) =
             (False:form)) =
            (r:form) =
            (False:form) [3]
    proof
      let r be form;
      (?(q:form).
           (formsubst:(num->term)->form->form) (i:num->term) (r:form) =
           (q:form) --> (False:form)) =
      (?(q:form). (r:form) = (q:form) --> (False:form))
      ==> (?(q:form).
               (formsubst:(num->term)->form->form) (i:num->term)
               (a0:form) =
               (q:form) --> (False:form)) =
          (?(q:form). (a0:form) = (q:form) --> (False:form))
      ==> ((formsubst:(num->term)->form->form) (i:num->term) (r:form) =
           (False:form)) =
          (r:form) =
          (False:form) [4]
      proof
        assume (?(q:form).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (r:form) =
                    (q:form) --> (False:form)) =
               (?(q:form). (r:form) = (q:form) --> (False:form)) [5];
        assume (?(q:form).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a0:form) =
                    (q:form) --> (False:form)) =
               (?(q:form). (a0:form) = (q:form) --> (False:form)) [6];
        ((formsubst:(num->term)->form->form) (i:num->term) (False:form) =
         (False:form)) =
        (False:form) =
        (False:form) /\
        (!(a0:num) (a1:(term)list).
             ((formsubst:(num->term)->form->form) (i:num->term)
              ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
              (False:form)) =
             (Atom:num->(term)list->form) (a0:num) (a1:(term)list) =
             (False:form)) /\
        (!(a0:form) (a1:form).
             ((formsubst:(num->term)->form->form) (i:num->term)
              (a0:form) =
              (False:form)) =
             (a0:form) =
             (False:form) /\
             ((formsubst:(num->term)->form->form) (i:num->term)
              (a1:form) =
              (False:form)) =
             (a1:form) =
             (False:form)
             ==> ((formsubst:(num->term)->form->form) (i:num->term)
                  ((a0:form) --> (a1:form)) =
                  (False:form)) =
                 (a0:form) --> (a1:form) =
                 (False:form)) /\
        (!(a0:num) (a1:form).
             ((formsubst:(num->term)->form->form) (i:num->term)
              (a1:form) =
              (False:form)) =
             (a1:form) =
             (False:form)
             ==> ((formsubst:(num->term)->form->form) (i:num->term)
                  ((!! :num->form->form) (a0:num) (a1:form)) =
                  (False:form)) =
                 (!! :num->form->form) (a0:num) (a1:form) =
                 (False:form)) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [formsubst; LET_DEF; LET_END_DEF; form_DISTINCT]),6,5;
        !(r:form).
            ((formsubst:(num->term)->form->form) (i:num->term) (r:form) =
             (False:form)) =
            (r:form) =
            (False:form) [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC form_INDUCTION),6,5,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "r:form"), (parse_term "r:form"))),6,5,8;
    qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "r:form")),3;
  !(a0:form) (a1:form).
      (?(q:form).
           (formsubst:(num->term)->form->form) (i:num->term) (a0:form) =
           (q:form) --> (False:form)) =
      (?(q:form). (a0:form) = (q:form) --> (False:form)) /\
      (?(q:form).
           (formsubst:(num->term)->form->form) (i:num->term) (a1:form) =
           (q:form) --> (False:form)) =
      (?(q:form). (a1:form) = (q:form) --> (False:form))
      ==> (?(q:form).
               (formsubst:(num->term)->form->form) (i:num->term)
               (a0:form) -->
               (formsubst:(num->term)->form->form) (i:num->term)
               (a1:form) =
               (q:form) --> (False:form)) =
          (?(q:form).
               (a0:form) --> (a1:form) = (q:form) --> (False:form)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [form_INJ; LEFT_EXISTS_AND_THM; GSYM EXISTS_REFL]),2;
  (!(a0:form) (a1:form).
       (?(q:form).
            (formsubst:(num->term)->form->form) (i:num->term) (a0:form) =
            (q:form) --> (False:form)) =
       (?(q:form). (a0:form) = (q:form) --> (False:form)) /\
       (?(q:form).
            (formsubst:(num->term)->form->form) (i:num->term) (a1:form) =
            (q:form) --> (False:form)) =
       (?(q:form). (a1:form) = (q:form) --> (False:form))
       ==> (?(q:form).
                (formsubst:(num->term)->form->form) (i:num->term)
                (a0:form) -->
                (formsubst:(num->term)->form->form) (i:num->term)
                (a1:form) =
                (q:form) --> (False:form)) =
           (?(q:form).
                (a0:form) --> (a1:form) = (q:form) --> (False:form))) /\
  (!(a0:num) (a1:form).
       (?(q:form).
            (formsubst:(num->term)->form->form) (i:num->term) (a1:form) =
            (q:form) --> (False:form)) =
       (?(q:form). (a1:form) = (q:form) --> (False:form))
       ==> ~(?(q:form).
                 (!! :num->form->form)
                 (if ?(y:num).
                         (y:num) IN
                         (FV:form->num->bool)
                         ((!! :num->form->form) (a0:num) (a1:form)) /\
                         (a0:num) IN
                         (FVT:term->num->bool)
                         ((valmod:num#term->(num->term)->num->term)
                          ((a0:num),(V:num->term) (a0:num))
                          (i:num->term)
                         (y:num))
                  then (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool)
                       ((formsubst:(num->term)->form->form)
                        ((valmod:num#term->(num->term)->num->term)
                         ((a0:num),(V:num->term) (a0:num))
                        (i:num->term))
                       (a1:form)))
                  else (a0:num))
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((a0:num),
                    (V:num->term)
                    (if ?(y:num).
                            (y:num) IN
                            (FV:form->num->bool)
                            ((!! :num->form->form) (a0:num) (a1:form)) /\
                            (a0:num) IN
                            (FVT:term->num->bool)
                            ((valmod:num#term->(num->term)->num->term)
                             ((a0:num),(V:num->term) (a0:num))
                             (i:num->term)
                            (y:num))
                     then (VARIANT:(num->bool)->num)
                          ((FV:form->num->bool)
                          ((formsubst:(num->term)->form->form)
                           ((valmod:num#term->(num->term)->num->term)
                            ((a0:num),(V:num->term) (a0:num))
                           (i:num->term))
                          (a1:form)))
                     else (a0:num)))
                  (i:num->term))
                 (a1:form)) =
                 (q:form) --> (False:form))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [form_DISTINCT]),9;
  (!(a0:form) (a1:form).
       (?(q:form).
            (formsubst:(num->term)->form->form) (i:num->term) (a0:form) =
            (q:form) --> (False:form)) =
       (?(q:form). (a0:form) = (q:form) --> (False:form)) /\
       (?(q:form).
            (formsubst:(num->term)->form->form) (i:num->term) (a1:form) =
            (q:form) --> (False:form)) =
       (?(q:form). (a1:form) = (q:form) --> (False:form))
       ==> (?(q:form).
                (formsubst:(num->term)->form->form) (i:num->term)
                (a0:form) -->
                (formsubst:(num->term)->form->form) (i:num->term)
                (a1:form) =
                (q:form) --> (False:form)) =
           (?(q:form).
                (a0:form) --> (a1:form) = (q:form) --> (False:form))) /\
  (!(a0:num) (a1:form).
       (?(q:form).
            (formsubst:(num->term)->form->form) (i:num->term) (a1:form) =
            (q:form) --> (False:form)) =
       (?(q:form). (a1:form) = (q:form) --> (False:form))
       ==> ~(?(q:form).
                 (let (v':num->term) =
                      (valmod:num#term->(num->term)->num->term)
                      ((a0:num),(V:num->term) (a0:num))
                      (i:num->term) in
                  let (z:num) =
                      (if ?(y:num).
                              (y:num) IN
                              (FV:form->num->bool)
                              ((!! :num->form->form) (a0:num)
                              (a1:form)) /\
                              (a0:num) IN
                              (FVT:term->num->bool)
                              ((v':num->term) (y:num))
                       then (VARIANT:(num->bool)->num)
                            ((FV:form->num->bool)
                            ((formsubst:(num->term)->form->form)
                             (v':num->term)
                            (a1:form)))
                       else (a0:num)) in
                  (!! :num->form->form) (z:num)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((a0:num),(V:num->term) (z:num))
                   (i:num->term))
                  (a1:form))) =
                 (q:form) --> (False:form))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (TOP_DEPTH_CONV let_CONV)),10;
  (negative:form->bool)
  ((formsubst:(num->term)->form->form) (i:num->term) (False:form)) =
  (negative:form->bool) (False:form) /\
  (!(a0:num) (a1:(term)list).
       (negative:form->bool)
       ((formsubst:(num->term)->form->form) (i:num->term)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) =
       (negative:form->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       (negative:form->bool)
       ((formsubst:(num->term)->form->form) (i:num->term) (a0:form)) =
       (negative:form->bool) (a0:form) /\
       (negative:form->bool)
       ((formsubst:(num->term)->form->form) (i:num->term) (a1:form)) =
       (negative:form->bool) (a1:form)
       ==> (negative:form->bool)
           ((formsubst:(num->term)->form->form) (i:num->term)
           ((a0:form) --> (a1:form))) =
           (negative:form->bool) ((a0:form) --> (a1:form))) /\
  (!(a0:num) (a1:form).
       (negative:form->bool)
       ((formsubst:(num->term)->form->form) (i:num->term) (a1:form)) =
       (negative:form->bool) (a1:form)
       ==> (negative:form->bool)
           ((formsubst:(num->term)->form->form) (i:num->term)
           ((!! :num->form->form) (a0:num) (a1:form))) =
           (negative:form->bool)
           ((!! :num->form->form) (a0:num) (a1:form))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [negative; form_DISTINCT; Not_DEF; formsubst]),11;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),12;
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
  ("@binding:Logic/resolution.ml:443:4:FORMSUBST_ATOM:0", {miz|!(p:form) (i:num->term).
    (atom:form->bool)
    ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) =
    (atom:form->bool) (p:form) [1]
proof
  (!(i:num->term).
       (atom:form->bool)
       ((formsubst:(num->term)->form->form) (i:num->term) (False:form)) =
       (atom:form->bool) (False:form)) /\
  (!(a0:num) (a1:(term)list) (i:num->term).
       (atom:form->bool)
       ((formsubst:(num->term)->form->form) (i:num->term)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) =
       (atom:form->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       (!(i:num->term).
            (atom:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a0:form)) =
            (atom:form->bool) (a0:form)) /\
       (!(i:num->term).
            (atom:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a1:form)) =
            (atom:form->bool) (a1:form))
       ==> (!(i:num->term).
                (atom:form->bool)
                ((formsubst:(num->term)->form->form) (i:num->term)
                ((a0:form) --> (a1:form))) =
                (atom:form->bool) ((a0:form) --> (a1:form)))) /\
  (!(a0:num) (a1:form).
       (!(i:num->term).
            (atom:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a1:form)) =
            (atom:form->bool) (a1:form))
       ==> (!(i:num->term).
                (atom:form->bool)
                ((formsubst:(num->term)->form->form) (i:num->term)
                ((!! :num->form->form) (a0:num) (a1:form))) =
                (atom:form->bool)
                ((!! :num->form->form) (a0:num) (a1:form)))) [2]
    by REWRITE_TAC [formsubst; atom; LET_DEF; LET_END_DEF];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),2;
|miz}));;

let FORMSUBST_NOT = Miz3_inline.prove
 (`!i p. formsubst i (Not p) = Not(formsubst i p)`,
  ("@binding:Logic/resolution.ml:448:4:FORMSUBST_NOT:0", {miz|!(i:num->term) (p:form).
    (formsubst:(num->term)->form->form) (i:num->term)
    ((Not:form->form) (p:form)) =
    (Not:form->form)
    ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) [1] by REWRITE_TAC [Not_DEF; formsubst];
|miz}));;

let NOT_NOT_ATOM = Miz3_inline.prove
 (`!p. ~atom(Not p)`,
  ("@binding:Logic/resolution.ml:452:4:NOT_NOT_ATOM:0", {miz|!(p:form). ~(atom:form->bool) ((Not:form->form) (p:form)) [1] by REWRITE_TAC [Not_DEF; atom; form_INJ];
|miz}));;

let FORMSUBST_LITERAL = Miz3_inline.prove
 (`!p i. literal (formsubst i p) = literal p`,
  ("@binding:Logic/resolution.ml:456:4:FORMSUBST_LITERAL:0", {miz|!(p:form) (i:num->term).
    (literal:form->bool)
    ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) =
    (literal:form->bool) (p:form) [1]
proof
  !(s:form) (r:form).
      (!(i:num->term).
           ((atom:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (s:form)) \/
            (?(q:form).
                 (atom:form->bool) (q:form) /\
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (s:form) =
                 (q:form) --> (False:form))) =
           ((atom:form->bool) (s:form) \/
            (?(q:form).
                 (atom:form->bool) (q:form) /\
                 (s:form) = (q:form) --> (False:form)))) /\
      (!(i:num->term).
           ((atom:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (r:form)) \/
            (?(q:form).
                 (atom:form->bool) (q:form) /\
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (r:form) =
                 (q:form) --> (False:form))) =
           ((atom:form->bool) (r:form) \/
            (?(q:form).
                 (atom:form->bool) (q:form) /\
                 (r:form) = (q:form) --> (False:form))))
      ==> (!(i:num->term).
               (?(q:form).
                    (atom:form->bool) (q:form) /\
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (s:form) -->
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (r:form) =
                    (q:form) --> (False:form)) =
               (?(q:form).
                    (atom:form->bool) (q:form) /\
                    (s:form) --> (r:form) = (q:form) --> (False:form))) [2]
  proof
    let s r be form;
    (!(i:num->term).
         ((atom:form->bool)
          ((formsubst:(num->term)->form->form) (i:num->term) (r:form)) \/
          (?(q:form).
               (atom:form->bool) (q:form) /\
               (formsubst:(num->term)->form->form) (i:num->term)
               (r:form) =
               (q:form) --> (False:form))) =
         ((atom:form->bool) (r:form) \/
          (?(q:form).
               (atom:form->bool) (q:form) /\
               (r:form) = (q:form) --> (False:form))))
    ==> (!(i:num->term).
             ((atom:form->bool)
              ((formsubst:(num->term)->form->form) (i:num->term)
              (s:form)) \/
              (?(q:form).
                   (atom:form->bool) (q:form) /\
                   (formsubst:(num->term)->form->form) (i:num->term)
                   (s:form) =
                   (q:form) --> (False:form))) =
             ((atom:form->bool) (s:form) \/
              (?(q:form).
                   (atom:form->bool) (q:form) /\
                   (s:form) = (q:form) --> (False:form))))
    ==> (!(i:num->term).
             (?(q:form).
                  (atom:form->bool) (q:form) /\
                  (formsubst:(num->term)->form->form) (i:num->term)
                  (s:form) -->
                  (formsubst:(num->term)->form->form) (i:num->term)
                  (r:form) =
                  (q:form) --> (False:form)) =
             (?(q:form).
                  (atom:form->bool) (q:form) /\
                  (s:form) --> (r:form) = (q:form) --> (False:form))) [3]
    proof
      assume !(i:num->term).
                 ((atom:form->bool)
                  ((formsubst:(num->term)->form->form) (i:num->term)
                  (r:form)) \/
                  (?(q:form).
                       (atom:form->bool) (q:form) /\
                       (formsubst:(num->term)->form->form)
                       (i:num->term)
                       (r:form) =
                       (q:form) --> (False:form))) =
                 ((atom:form->bool) (r:form) \/
                  (?(q:form).
                       (atom:form->bool) (q:form) /\
                       (r:form) = (q:form) --> (False:form))) [4];
      assume !(i:num->term).
                 ((atom:form->bool)
                  ((formsubst:(num->term)->form->form) (i:num->term)
                  (s:form)) \/
                  (?(q:form).
                       (atom:form->bool) (q:form) /\
                       (formsubst:(num->term)->form->form)
                       (i:num->term)
                       (s:form) =
                       (q:form) --> (False:form))) =
                 ((atom:form->bool) (s:form) \/
                  (?(q:form).
                       (atom:form->bool) (q:form) /\
                       (s:form) = (q:form) --> (False:form))) [5];
      !(i:num->term).
          (?(q:form).
               (atom:form->bool) (q:form) /\
               (formsubst:(num->term)->form->form) (i:num->term)
               (s:form) =
               (q:form)) =
          (?(q:form).
               (atom:form->bool) (q:form) /\ (s:form) = (q:form)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [FORMSUBST_NOT; FORMSUBST_ATOM]),5,4;
      (!(i:num->term).
           (?(q:form).
                (atom:form->bool) (q:form) /\
                (formsubst:(num->term)->form->form) (i:num->term)
                (s:form) -->
                (formsubst:(num->term)->form->form) (i:num->term)
                (False:form) =
                (q:form) --> (False:form)) =
           (?(q:form).
                (atom:form->bool) (q:form) /\
                (s:form) --> (False:form) = (q:form) --> (False:form))) /\
      (!(a0:num) (a1:(term)list) (i:num->term).
           (?(q:form).
                (atom:form->bool) (q:form) /\
                (formsubst:(num->term)->form->form) (i:num->term)
                (s:form) -->
                (formsubst:(num->term)->form->form) (i:num->term)
                ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
                (q:form) --> (False:form)) =
           (?(q:form).
                (atom:form->bool) (q:form) /\
                (s:form) -->
                (Atom:num->(term)list->form) (a0:num) (a1:(term)list) =
                (q:form) --> (False:form))) /\
      (!(a0:form) (a1:form).
           (!(i:num->term).
                (?(q:form).
                     (atom:form->bool) (q:form) /\
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (s:form) -->
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (a0:form) =
                     (q:form) --> (False:form)) =
                (?(q:form).
                     (atom:form->bool) (q:form) /\
                     (s:form) --> (a0:form) = (q:form) --> (False:form))) /\
           (!(i:num->term).
                (?(q:form).
                     (atom:form->bool) (q:form) /\
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (s:form) -->
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (a1:form) =
                     (q:form) --> (False:form)) =
                (?(q:form).
                     (atom:form->bool) (q:form) /\
                     (s:form) --> (a1:form) = (q:form) --> (False:form)))
           ==> (!(i:num->term).
                    (?(q:form).
                         (atom:form->bool) (q:form) /\
                         (formsubst:(num->term)->form->form)
                         (i:num->term)
                         (s:form) -->
                         (formsubst:(num->term)->form->form)
                         (i:num->term)
                         ((a0:form) --> (a1:form)) =
                         (q:form) --> (False:form)) =
                    (?(q:form).
                         (atom:form->bool) (q:form) /\
                         (s:form) --> (a0:form) --> (a1:form) =
                         (q:form) --> (False:form)))) /\
      (!(a0:num) (a1:form).
           (!(i:num->term).
                (?(q:form).
                     (atom:form->bool) (q:form) /\
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (s:form) -->
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (a1:form) =
                     (q:form) --> (False:form)) =
                (?(q:form).
                     (atom:form->bool) (q:form) /\
                     (s:form) --> (a1:form) = (q:form) --> (False:form)))
           ==> (!(i:num->term).
                    (?(q:form).
                         (atom:form->bool) (q:form) /\
                         (formsubst:(num->term)->form->form)
                         (i:num->term)
                         (s:form) -->
                         (formsubst:(num->term)->form->form)
                         (i:num->term)
                         ((!! :num->form->form) (a0:num) (a1:form)) =
                         (q:form) --> (False:form)) =
                    (?(q:form).
                         (atom:form->bool) (q:form) /\
                         (s:form) -->
                         (!! :num->form->form) (a0:num) (a1:form) =
                         (q:form) --> (False:form)))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [formsubst; LET_DEF; LET_END_DEF; form_DISTINCT; form_INJ]),5,4,6;
      !(r:form) (i:num->term).
          (?(q:form).
               (atom:form->bool) (q:form) /\
               (formsubst:(num->term)->form->form) (i:num->term)
               (s:form) -->
               (formsubst:(num->term)->form->form) (i:num->term)
               (r:form) =
               (q:form) --> (False:form)) =
          (?(q:form).
               (atom:form->bool) (q:form) /\
               (s:form) --> (r:form) = (q:form) --> (False:form)) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC form_INDUCTION),5,4,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "r:form"), (parse_term "r:form"))),5,4,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(a0:form) (a1:form).
      (!(i:num->term).
           ((atom:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a0:form)) \/
            (?(q:form).
                 (atom:form->bool) (q:form) /\
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a0:form) =
                 (q:form) --> (False:form))) =
           ((atom:form->bool) (a0:form) \/
            (?(q:form).
                 (atom:form->bool) (q:form) /\
                 (a0:form) = (q:form) --> (False:form)))) /\
      (!(i:num->term).
           ((atom:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a1:form)) \/
            (?(q:form).
                 (atom:form->bool) (q:form) /\
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (q:form) --> (False:form))) =
           ((atom:form->bool) (a1:form) \/
            (?(q:form).
                 (atom:form->bool) (q:form) /\
                 (a1:form) = (q:form) --> (False:form))))
      ==> (!(i:num->term).
               (?(q:form).
                    (atom:form->bool) (q:form) /\
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a0:form) -->
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a1:form) =
                    (q:form) --> (False:form)) =
               (?(q:form).
                    (atom:form->bool) (q:form) /\
                    (a0:form) --> (a1:form) = (q:form) --> (False:form))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "s:form"; parse_term "r:form"]),2;
  (!(a0:num) (a1:(term)list) (i:num->term).
       (literal:form->bool)
       ((Atom:num->(term)list->form) (a0:num)
       ((MAP:(term->term)->(term)list->(term)list)
        ((termsubst:(num->term)->term->term) (i:num->term))
       (a1:(term)list))) =
       (literal:form->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       (!(i:num->term).
            (literal:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a0:form)) =
            (literal:form->bool) (a0:form)) /\
       (!(i:num->term).
            (literal:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a1:form)) =
            (literal:form->bool) (a1:form))
       ==> (!(i:num->term).
                (literal:form->bool)
                ((formsubst:(num->term)->form->form) (i:num->term)
                 (a0:form) -->
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form)) =
                (literal:form->bool) ((a0:form) --> (a1:form)))) /\
  (!(a0:num) (a1:form).
       (!(i:num->term).
            (literal:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a1:form)) =
            (literal:form->bool) (a1:form))
       ==> (!(i:num->term).
                (literal:form->bool)
                ((!! :num->form->form)
                 (if ?(y:num).
                         (y:num) IN
                         (FV:form->num->bool)
                         ((!! :num->form->form) (a0:num) (a1:form)) /\
                         (a0:num) IN
                         (FVT:term->num->bool)
                         ((valmod:num#term->(num->term)->num->term)
                          ((a0:num),(V:num->term) (a0:num))
                          (i:num->term)
                         (y:num))
                  then (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool)
                       ((formsubst:(num->term)->form->form)
                        ((valmod:num#term->(num->term)->num->term)
                         ((a0:num),(V:num->term) (a0:num))
                        (i:num->term))
                       (a1:form)))
                  else (a0:num))
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((a0:num),
                   (V:num->term)
                   (if ?(y:num).
                           (y:num) IN
                           (FV:form->num->bool)
                           ((!! :num->form->form) (a0:num) (a1:form)) /\
                           (a0:num) IN
                           (FVT:term->num->bool)
                           ((valmod:num#term->(num->term)->num->term)
                            ((a0:num),(V:num->term) (a0:num))
                            (i:num->term)
                           (y:num))
                    then (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool)
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((a0:num),(V:num->term) (a0:num))
                          (i:num->term))
                         (a1:form)))
                    else (a0:num)))
                 (i:num->term))
                (a1:form))) =
                (literal:form->bool)
                ((!! :num->form->form) (a0:num) (a1:form)))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [literal; form_DISTINCT; atom; Not_DEF]),9;
  (!(a0:num) (a1:(term)list) (i:num->term).
       (literal:form->bool)
       ((Atom:num->(term)list->form) (a0:num)
       ((MAP:(term->term)->(term)list->(term)list)
        ((termsubst:(num->term)->term->term) (i:num->term))
       (a1:(term)list))) =
       (literal:form->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       (!(i:num->term).
            (literal:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a0:form)) =
            (literal:form->bool) (a0:form)) /\
       (!(i:num->term).
            (literal:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a1:form)) =
            (literal:form->bool) (a1:form))
       ==> (!(i:num->term).
                (literal:form->bool)
                ((formsubst:(num->term)->form->form) (i:num->term)
                 (a0:form) -->
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form)) =
                (literal:form->bool) ((a0:form) --> (a1:form)))) /\
  (!(a0:num) (a1:form).
       (!(i:num->term).
            (literal:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a1:form)) =
            (literal:form->bool) (a1:form))
       ==> (!(i:num->term).
                (literal:form->bool)
                (let (v':num->term) =
                     (valmod:num#term->(num->term)->num->term)
                     ((a0:num),(V:num->term) (a0:num))
                     (i:num->term) in
                 let (z:num) =
                     (if ?(y:num).
                             (y:num) IN
                             (FV:form->num->bool)
                             ((!! :num->form->form) (a0:num) (a1:form)) /\
                             (a0:num) IN
                             (FVT:term->num->bool)
                             ((v':num->term) (y:num))
                      then (VARIANT:(num->bool)->num)
                           ((FV:form->num->bool)
                           ((formsubst:(num->term)->form->form)
                            (v':num->term)
                           (a1:form)))
                      else (a0:num)) in
                 (!! :num->form->form) (z:num)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((a0:num),(V:num->term) (z:num))
                  (i:num->term))
                 (a1:form))) =
                (literal:form->bool)
                ((!! :num->form->form) (a0:num) (a1:form)))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (TOP_DEPTH_CONV let_CONV)),10;
  (!(i:num->term).
       (literal:form->bool)
       ((formsubst:(num->term)->form->form) (i:num->term) (False:form)) =
       (literal:form->bool) (False:form)) /\
  (!(a0:num) (a1:(term)list) (i:num->term).
       (literal:form->bool)
       ((formsubst:(num->term)->form->form) (i:num->term)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) =
       (literal:form->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       (!(i:num->term).
            (literal:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a0:form)) =
            (literal:form->bool) (a0:form)) /\
       (!(i:num->term).
            (literal:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a1:form)) =
            (literal:form->bool) (a1:form))
       ==> (!(i:num->term).
                (literal:form->bool)
                ((formsubst:(num->term)->form->form) (i:num->term)
                ((a0:form) --> (a1:form))) =
                (literal:form->bool) ((a0:form) --> (a1:form)))) /\
  (!(a0:num) (a1:form).
       (!(i:num->term).
            (literal:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a1:form)) =
            (literal:form->bool) (a1:form))
       ==> (!(i:num->term).
                (literal:form->bool)
                ((formsubst:(num->term)->form->form) (i:num->term)
                ((!! :num->form->form) (a0:num) (a1:form))) =
                (literal:form->bool)
                ((!! :num->form->form) (a0:num) (a1:form)))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst]),11;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),12;
|miz}));;

let QFREE_NOT = Miz3_inline.prove
 (`!p. qfree(Not p) = qfree p`,
  ("@binding:Logic/resolution.ml:467:4:QFREE_NOT:0", {miz|!(p:form).
    (qfree:form->bool) ((Not:form->form) (p:form)) =
    (qfree:form->bool) (p:form) [1] by REWRITE_TAC [Not_DEF; qfree];
|miz}));;

let QFREE_ATOM = Miz3_inline.prove
 (`!p. atom p ==> qfree p`,
  ("@binding:Logic/resolution.ml:471:4:QFREE_ATOM:0", {miz|!(p:form). (atom:form->bool) (p:form) ==> (qfree:form->bool) (p:form) [1]
proof
  ((atom:form->bool) (False:form) ==> (qfree:form->bool) (False:form)) /\
  (!(a0:num) (a1:(term)list).
       (atom:form->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))
       ==> (qfree:form->bool)
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       ((atom:form->bool) (a0:form) ==> (qfree:form->bool) (a0:form)) /\
       ((atom:form->bool) (a1:form) ==> (qfree:form->bool) (a1:form))
       ==> (atom:form->bool) ((a0:form) --> (a1:form))
       ==> (qfree:form->bool) ((a0:form) --> (a1:form))) /\
  (!(a0:num) (a1:form).
       ((atom:form->bool) (a1:form) ==> (qfree:form->bool) (a1:form))
       ==> (atom:form->bool) ((!! :num->form->form) (a0:num) (a1:form))
       ==> (qfree:form->bool)
           ((!! :num->form->form) (a0:num) (a1:form))) [2]
    by REWRITE_TAC [atom; qfree];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),2;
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
  ("@binding:Logic/resolution.ml:486:4:LIFTING_LEMMA:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :((form->bool)->bool)->bool)
   (\(B :form->bool).
    (((!) :((form->bool)->bool)->bool)
     (\(A' :form->bool).
      (((!) :((form->bool)->bool)->bool)
       (\(B' :form->bool).
        (((!) :((form->bool)->bool)->bool)
         (\(C' :form->bool).
          (((!) :(form->bool)->bool)
           (\(p :form).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((clause :(form->bool)->bool) (A :form->bool)))
               ((((/\) :bool->bool->bool)
                 ((clause :(form->bool)->bool) (B :form->bool)))
                ((((/\) :bool->bool->bool)
                  ((((=) :(num->bool)->(num->bool)->bool)
                    ((((INTER) :(num->bool)->(num->bool)->num->bool)
                      ((FVS :(form->bool)->num->bool) (A :form->bool)))
                     ((FVS :(form->bool)->num->bool) (B :form->bool))))
                   (EMPTY :num->bool)))
                 ((((/\) :bool->bool->bool)
                   ((((instance_of) :(form->bool)->(form->bool)->bool)
                     (A' :form->bool)) (A :form->bool)))
                  ((((/\) :bool->bool->bool)
                    ((((instance_of) :(form->bool)->(form->bool)->bool)
                      (B' :form->bool)) (B :form->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (A' :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :form->(form->bool)->bool)
                        ((~~ :form->form) (p :form))) (B' :form->bool)))
                     ((((=) :(form->bool)->(form->bool)->bool)
                       (C' :form->bool))
                      ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                         (p :form)) (A' :form->bool)) (B' :form->bool)))))))))))
             (((?) :((form->bool)->bool)->bool)
              (\(A1 :form->bool).
               (((?) :((form->bool)->bool)->bool)
                (\(B1 :form->bool).
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(form->bool)->(form->bool)->bool)
                     (A1 :form->bool)) (A :form->bool)))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(form->bool)->(form->bool)->bool)
                      (B1 :form->bool)) (B :form->bool)))
                   ((((/\) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((=) :(form->bool)->(form->bool)->bool)
                        (A1 :form->bool)) (EMPTY :form->bool))))
                    ((((/\) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((=) :(form->bool)->(form->bool)->bool)
                         (B1 :form->bool)) (EMPTY :form->bool))))
                     ((((/\) :bool->bool->bool)
                       (((?) :((num->term)->bool)->bool)
                        (\(i :num->term).
                         (((Unifies :(num->term)->(form->bool)->bool)
                           (i :num->term))
                          ((((UNION) :(form->bool)->(form->bool)->form->bool)
                            (A1 :form->bool))
                           ((GSPEC :(form->bool)->form->bool)
                            (\(v :form).
                             (((?) :(form->bool)->bool)
                              (\(l :form).
                               ((((SETSPEC :form->bool->form->bool)
                                  (v :form))
                                 ((((IN) :form->(form->bool)->bool)
                                   (l :form)) (B1 :form->bool)))
                                ((~~ :form->form) (l :form))))))))))))
                      (((!) :((num->term)->bool)->bool)
                       (\(j :num->term).
                        ((((==>) :bool->bool->bool)
                          (((ismgu :(form->bool)->(num->term)->bool)
                            ((((UNION) :(form->bool)->(form->bool)->form->bool)
                              (A1 :form->bool))
                             ((GSPEC :(form->bool)->form->bool)
                              (\(v :form).
                               (((?) :(form->bool)->bool)
                                (\(l :form).
                                 ((((SETSPEC :form->bool->form->bool)
                                    (v :form))
                                   ((((IN) :form->(form->bool)->bool)
                                     (l :form)) (B1 :form->bool)))
                                  ((~~ :form->form) (l :form)))))))))
                           (j :num->term)))
                         ((((instance_of) :(form->bool)->(form->bool)->bool)
                           (C' :form->bool))
                          (((IMAGE :(form->form)->(form->bool)->form->bool)
                            ((formsubst :(num->term)->form->form)
                             (j :num->term)))
                           ((((UNION) :(form->bool)->(form->bool)->form->bool)
                             ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                               (A :form->bool)) (A1 :form->bool)))
                            ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                              (B :form->bool)) (B1 :form->bool)))))))))))))))))))))))))))))) [1]
proof
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :((form->bool)->bool)->bool)
     (\(B' :form->bool).
      (((!) :((form->bool)->bool)->bool)
       (\(A' :form->bool).
        (((!) :((form->bool)->bool)->bool)
         (\(C' :form->bool).
          (((!) :((form->bool)->bool)->bool)
           (\(A :form->bool).
            (((!) :((form->bool)->bool)->bool)
             (\(B :form->bool).
              ((((==>) :bool->bool->bool)
                ((((=) :(form->bool)->(form->bool)->bool)
                  (C' :form->bool))
                 ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                    (p :form)) (A' :form->bool)) (B' :form->bool))))
               ((((==>) :bool->bool->bool)
                 ((((IN) :form->(form->bool)->bool)
                   ((~~ :form->form) (p :form))) (B' :form->bool)))
                ((((==>) :bool->bool->bool)
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (A' :form->bool)))
                 ((((==>) :bool->bool->bool)
                   ((((instance_of) :(form->bool)->(form->bool)->bool)
                     (B' :form->bool)) (B :form->bool)))
                  ((((==>) :bool->bool->bool)
                    ((((instance_of) :(form->bool)->(form->bool)->bool)
                      (A' :form->bool)) (A :form->bool)))
                   ((((==>) :bool->bool->bool)
                     ((((=) :(num->bool)->(num->bool)->bool)
                       ((((INTER) :(num->bool)->(num->bool)->num->bool)
                         ((FVS :(form->bool)->num->bool)
                          (A :form->bool)))
                        ((FVS :(form->bool)->num->bool)
                         (B :form->bool)))) (EMPTY :num->bool)))
                    ((((==>) :bool->bool->bool)
                      (((!) :(form->bool)->bool)
                       (\(p :form).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :form->(form->bool)->bool) (p :form))
                           (B :form->bool)))
                         ((literal :form->bool) (p :form))))))
                     ((((==>) :bool->bool->bool)
                       ((FINITE :(form->bool)->bool) (B :form->bool)))
                      ((((==>) :bool->bool->bool)
                        (((!) :(form->bool)->bool)
                         (\(p :form).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :form->(form->bool)->bool)
                              (p :form)) (A :form->bool)))
                           ((literal :form->bool) (p :form))))))
                       ((((==>) :bool->bool->bool)
                         ((FINITE :(form->bool)->bool) (A :form->bool)))
                        (((?) :((form->bool)->bool)->bool)
                         (\(A1 :form->bool).
                          (((?) :((form->bool)->bool)->bool)
                           (\(B1 :form->bool).
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                                (A1 :form->bool)) (A :form->bool)))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(form->bool)->(form->bool)->bool)
                                 (B1 :form->bool)) (B :form->bool)))
                              ((((/\) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :(form->bool)->(form->bool)->bool)
                                   (A1 :form->bool))
                                  (EMPTY :form->bool))))
                               ((((/\) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :(form->bool)->(form->bool)->bool)
                                    (B1 :form->bool))
                                   (EMPTY :form->bool))))
                                ((((/\) :bool->bool->bool)
                                  (((?) :((num->term)->bool)->bool)
                                   (\(i :num->term).
                                    (((Unifies :(num->term)->(form->bool)->bool)
                                      (i :num->term))
                                     ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                       (A1 :form->bool))
                                      ((GSPEC :(form->bool)->form->bool)
                                       (\(v :form).
                                        (((?) :(form->bool)->bool)
                                         (\(l :form).
                                          ((((SETSPEC :form->bool->form->bool)
                                             (v :form))
                                            ((((IN) :form->(form->bool)->bool)
                                              (l :form))
                                             (B1 :form->bool)))
                                           ((~~ :form->form) (l :form))))))))))))
                                 (((!) :((num->term)->bool)->bool)
                                  (\(j :num->term).
                                   ((((==>) :bool->bool->bool)
                                     (((ismgu :(form->bool)->(num->term)->bool)
                                       ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                         (A1 :form->bool))
                                        ((GSPEC :(form->bool)->form->bool)
                                         (\(v :form).
                                          (((?) :(form->bool)->bool)
                                           (\(l :form).
                                            ((((SETSPEC :form->bool->form->bool)
                                               (v :form))
                                              ((((IN) :form->(form->bool)->bool)
                                                (l :form))
                                               (B1 :form->bool)))
                                             ((~~ :form->form)
                                              (l :form)))))))))
                                      (j :num->term)))
                                    ((((instance_of) :(form->bool)->(form->bool)->bool)
                                      (C' :form->bool))
                                     (((IMAGE :(form->form)->(form->bool)->form->bool)
                                       ((formsubst :(num->term)->form->form)
                                        (j :num->term)))
                                      ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                        ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                          (A :form->bool))
                                         (A1 :form->bool)))
                                       ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                         (B :form->bool))
                                        (B1 :form->bool))))))))))))))))))))))))))))))))))))))) [2]
  proof
    let p be form;
    let B' A' C' A B be form->bool;
    assume (C':form->bool) =
           (resolve:form->(form->bool)->(form->bool)->form->bool)
           (p:form)
           (A':form->bool)
           (B':form->bool) [3];
    assume (~~ :form->form) (p:form) IN (B':form->bool) [4];
    assume (p:form) IN (A':form->bool) [5];
    assume (B':form->bool) instance_of (B:form->bool) [6];
    assume (A':form->bool) instance_of (A:form->bool) [7];
    assume (FVS:(form->bool)->num->bool) (A:form->bool) INTER
           (FVS:(form->bool)->num->bool) (B:form->bool) =
           {} [8];
    assume !(p:form).
               (p:form) IN (B:form->bool)
               ==> (literal:form->bool) (p:form) [9];
    assume (FINITE:(form->bool)->bool) (B:form->bool) [10];
    assume !(p:form).
               (p:form) IN (A:form->bool)
               ==> (literal:form->bool) (p:form) [11];
    assume (FINITE:(form->bool)->bool) (A:form->bool) [12];
    !(ia:num->term).
        ?(i:num->term).
            (IMAGE:(form->form)->(form->bool)->form->bool)
            ((formsubst:(num->term)->form->form) (ia:num->term))
            (A:form->bool) =
            (IMAGE:(form->form)->(form->bool)->form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term))
            (A:form->bool) /\
            (B':form->bool) =
            (IMAGE:(form->form)->(form->bool)->form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term))
            (B:form->bool) [13]
    proof
      let ia be num->term;
      !(ib:num->term).
          ?(i:num->term).
              (IMAGE:(form->form)->(form->bool)->form->bool)
              ((formsubst:(num->term)->form->form) (ia:num->term))
              (A:form->bool) =
              (IMAGE:(form->form)->(form->bool)->form->bool)
              ((formsubst:(num->term)->form->form) (i:num->term))
              (A:form->bool) /\
              (IMAGE:(form->form)->(form->bool)->form->bool)
              ((formsubst:(num->term)->form->form) (ib:num->term))
              (B:form->bool) =
              (IMAGE:(form->form)->(form->bool)->form->bool)
              ((formsubst:(num->term)->form->form) (i:num->term))
              (B:form->bool) [14]
      proof
        let ib be num->term;
        !(r:form).
            (?(x':form).
                 (r:form) =
                 (formsubst:(num->term)->form->form) (ia:num->term)
                 (x':form) /\
                 (x':form) IN (A:form->bool)) =
            (?(x':form).
                 (r:form) =
                 (formsubst:(num->term)->form->form)
                 (\(x:num).
                      if (x:num) IN
                         (FVS:(form->bool)->num->bool) (A:form->bool)
                      then (ia:num->term) (x:num)
                      else (ib:num->term) (x:num))
                 (x':form) /\
                 (x':form) IN (A:form->bool)) [15]
        proof
          let r be form;
          !(q:form).
              ((r:form) =
               (formsubst:(num->term)->form->form) (ia:num->term)
               (q:form) /\
               (q:form) IN (A:form->bool)) =
              ((r:form) =
               (formsubst:(num->term)->form->form)
               (\(x:num).
                    if (x:num) IN
                       (FVS:(form->bool)->num->bool) (A:form->bool)
                    then (ia:num->term) (x:num)
                    else (ib:num->term) (x:num))
               (q:form) /\
               (q:form) IN (A:form->bool)) [16]
          proof
            let q be form;
            (q:form) IN (A:form->bool)
            ==> ((r:form) =
                 (formsubst:(num->term)->form->form) (ia:num->term)
                 (q:form)) =
                (r:form) =
                (formsubst:(num->term)->form->form)
                (\(x:num).
                     if (x:num) IN
                        (FVS:(form->bool)->num->bool) (A:form->bool)
                     then (ia:num->term) (x:num)
                     else (ib:num->term) (x:num))
                (q:form) [17]
            proof
              assume (q:form) IN (A:form->bool) [18];
              !(x:num).
                  (x:num) IN (FV:form->num->bool) (q:form)
                  ==> (ia:num->term) (x:num) =
                      (\(x:num).
                           if (x:num) IN
                              (FVS:(form->bool)->num->bool)
                              (A:form->bool)
                           then (ia:num->term) (x:num)
                           else (ib:num->term) (x:num))
                      (x:num) [19]
              proof
                let x be num;
                (x:num) IN (FV:form->num->bool) (q:form)
                ==> (ia:num->term) (x:num) =
                    (\(x:num).
                         if (x:num) IN
                            (FVS:(form->bool)->num->bool)
                            (A:form->bool)
                         then (ia:num->term) (x:num)
                         else (ib:num->term) (x:num))
                    (x:num) [20]
                proof
                  assume (x:num) IN (FV:form->num->bool) (q:form) [21];
                  ?(t:num->bool).
                      (?(p:form).
                           (p:form) IN (A:form->bool) /\
                           (t:num->bool) =
                           (FV:form->num->bool) (p:form)) /\
                      (x:num) IN (t:num->bool) [22]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),12,11,10,9,8,5,4,3,18,21;
                  (x:num) IN
                  (FVS:(form->bool)->num->bool) (A:form->bool) [23]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FVS; IN_UNIONS; IN_ELIM_THM]),12,11,10,9,8,5,4,3,18,21,22;
                  (ia:num->term) (x:num) =
                  (if (x:num) IN
                      (FVS:(form->bool)->num->bool) (A:form->bool)
                   then (ia:num->term) (x:num)
                   else (ib:num->term) (x:num)) [24]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "x IN FVS(A)") (fun th -> REWRITE_TAC [th])),12,11,10,9,8,5,4,3,18,21,23;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),12,11,10,9,8,5,4,3,18,21,24;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),12,11,10,9,8,5,4,3,18,20;
              (formsubst:(num->term)->form->form) (ia:num->term)
              (q:form) =
              (formsubst:(num->term)->form->form)
              (\(x:num).
                   if (x:num) IN
                      (FVS:(form->bool)->num->bool) (A:form->bool)
                   then (ia:num->term) (x:num)
                   else (ib:num->term) (x:num))
              (q:form) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORMSUBST_VALUATION),12,11,10,9,8,5,4,3,18,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),12,11,10,9,8,5,4,3,18,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(b ==> (a <=> a')) ==> (a /\\ b <=> a' /\\ b)"))),12,11,10,9,8,5,4,3,17;
          !(x:form).
              ((r:form) =
               (formsubst:(num->term)->form->form) (ia:num->term)
               (x:form) /\
               (x:form) IN (A:form->bool)) =
              ((r:form) =
               (formsubst:(num->term)->form->form)
               (\(x:num).
                    if (x:num) IN
                       (FVS:(form->bool)->num->bool) (A:form->bool)
                    then (ia:num->term) (x:num)
                    else (ib:num->term) (x:num))
               (x:form) /\
               (x:form) IN (A:form->bool)) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form")),12,11,10,9,8,5,4,3,16;
          (\(x':form).
               (r:form) =
               (formsubst:(num->term)->form->form) (ia:num->term)
               (x':form) /\
               (x':form) IN (A:form->bool)) =
          (\(x':form).
               (r:form) =
               (formsubst:(num->term)->form->form)
               (\(x:num).
                    if (x:num) IN
                       (FVS:(form->bool)->num->bool) (A:form->bool)
                    then (ia:num->term) (x:num)
                    else (ib:num->term) (x:num))
               (x':form) /\
               (x':form) IN (A:form->bool)) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),12,11,10,9,8,5,4,3,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),12,11,10,9,8,5,4,3,27;
        !(x:form).
            (?(x':form).
                 (x:form) =
                 (formsubst:(num->term)->form->form) (ia:num->term)
                 (x':form) /\
                 (x':form) IN (A:form->bool)) =
            (?(x':form).
                 (x:form) =
                 (formsubst:(num->term)->form->form)
                 (\(x:num).
                      if (x:num) IN
                         (FVS:(form->bool)->num->bool) (A:form->bool)
                      then (ia:num->term) (x:num)
                      else (ib:num->term) (x:num))
                 (x':form) /\
                 (x':form) IN (A:form->bool)) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "r:form")),12,11,10,9,8,5,4,3,15;
        !(r:form).
            (?(x':form).
                 (r:form) =
                 (formsubst:(num->term)->form->form) (ib:num->term)
                 (x':form) /\
                 (x':form) IN (B:form->bool)) =
            (?(x':form).
                 (r:form) =
                 (formsubst:(num->term)->form->form)
                 (\(x:num).
                      if (x:num) IN
                         (FVS:(form->bool)->num->bool) (A:form->bool)
                      then (ia:num->term) (x:num)
                      else (ib:num->term) (x:num))
                 (x':form) /\
                 (x':form) IN (B:form->bool)) [29]
        proof
          let r be form;
          !(q:form).
              ((r:form) =
               (formsubst:(num->term)->form->form) (ib:num->term)
               (q:form) /\
               (q:form) IN (B:form->bool)) =
              ((r:form) =
               (formsubst:(num->term)->form->form)
               (\(x:num).
                    if (x:num) IN
                       (FVS:(form->bool)->num->bool) (A:form->bool)
                    then (ia:num->term) (x:num)
                    else (ib:num->term) (x:num))
               (q:form) /\
               (q:form) IN (B:form->bool)) [30]
          proof
            let q be form;
            (q:form) IN (B:form->bool)
            ==> ((r:form) =
                 (formsubst:(num->term)->form->form) (ib:num->term)
                 (q:form)) =
                (r:form) =
                (formsubst:(num->term)->form->form)
                (\(x:num).
                     if (x:num) IN
                        (FVS:(form->bool)->num->bool) (A:form->bool)
                     then (ia:num->term) (x:num)
                     else (ib:num->term) (x:num))
                (q:form) [31]
            proof
              assume (q:form) IN (B:form->bool) [32];
              !(x:num).
                  (x:num) IN (FV:form->num->bool) (q:form)
                  ==> (ib:num->term) (x:num) =
                      (\(x:num).
                           if (x:num) IN
                              (FVS:(form->bool)->num->bool)
                              (A:form->bool)
                           then (ia:num->term) (x:num)
                           else (ib:num->term) (x:num))
                      (x:num) [33]
              proof
                let x be num;
                (x:num) IN (FV:form->num->bool) (q:form)
                ==> (ib:num->term) (x:num) =
                    (\(x:num).
                         if (x:num) IN
                            (FVS:(form->bool)->num->bool)
                            (A:form->bool)
                         then (ia:num->term) (x:num)
                         else (ib:num->term) (x:num))
                    (x:num) [34]
                proof
                  assume (x:num) IN (FV:form->num->bool) (q:form) [35];
                  (!(x:num).
                       ~((?(t:num->bool).
                              (?(p:form).
                                   (p:form) IN (A:form->bool) /\
                                   (t:num->bool) =
                                   (FV:form->num->bool) (p:form)) /\
                              (x:num) IN (t:num->bool)) /\
                         (?(t:num->bool).
                              (?(p:form).
                                   (p:form) IN (B:form->bool) /\
                                   (t:num->bool) =
                                   (FV:form->num->bool) (p:form)) /\
                              (x:num) IN (t:num->bool))))
                  ==> ~(?(t:num->bool).
                            (?(p:form).
                                 (p:form) IN (A:form->bool) /\
                                 (t:num->bool) =
                                 (FV:form->num->bool) (p:form)) /\
                            (x:num) IN (t:num->bool)) [36]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),12,11,10,9,5,4,3,32,35;
                  (!(x:num).
                       ~((x:num) IN
                         (FVS:(form->bool)->num->bool) (A:form->bool) /\
                         (x:num) IN
                         (FVS:(form->bool)->num->bool) (B:form->bool)))
                  ==> ~((x:num) IN
                        (FVS:(form->bool)->num->bool) (A:form->bool)) [37]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FVS; IN_UNIONS; IN_ELIM_THM]),12,11,10,9,5,4,3,32,35,36;
                  (FVS:(form->bool)->num->bool) (A:form->bool) INTER
                  (FVS:(form->bool)->num->bool) (B:form->bool) =
                  {}
                  ==> ~((x:num) IN
                        (FVS:(form->bool)->num->bool) (A:form->bool)) [38]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INTER; NOT_IN_EMPTY]),12,11,10,9,5,4,3,32,35,37;
                  ~((x:num) IN
                    (FVS:(form->bool)->num->bool) (A:form->bool)) [39]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "FVS(A) INTER FVS(B) = {}")),12,11,10,9,8,5,4,3,32,35,38;
                  (ib:num->term) (x:num) =
                  (if (x:num) IN
                      (FVS:(form->bool)->num->bool) (A:form->bool)
                   then (ia:num->term) (x:num)
                   else (ib:num->term) (x:num)) [40]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "~(x IN FVS(A))") (fun th -> REWRITE_TAC [th])),12,11,10,9,8,5,4,3,32,35,39;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),12,11,10,9,8,5,4,3,32,35,40;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),12,11,10,9,8,5,4,3,32,34;
              (formsubst:(num->term)->form->form) (ib:num->term)
              (q:form) =
              (formsubst:(num->term)->form->form)
              (\(x:num).
                   if (x:num) IN
                      (FVS:(form->bool)->num->bool) (A:form->bool)
                   then (ia:num->term) (x:num)
                   else (ib:num->term) (x:num))
              (q:form) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORMSUBST_VALUATION),12,11,10,9,8,5,4,3,32,33;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),12,11,10,9,8,5,4,3,32,41;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(b ==> (a <=> a')) ==> (a /\\ b <=> a' /\\ b)"))),12,11,10,9,8,5,4,3,31;
          !(x:form).
              ((r:form) =
               (formsubst:(num->term)->form->form) (ib:num->term)
               (x:form) /\
               (x:form) IN (B:form->bool)) =
              ((r:form) =
               (formsubst:(num->term)->form->form)
               (\(x:num).
                    if (x:num) IN
                       (FVS:(form->bool)->num->bool) (A:form->bool)
                    then (ia:num->term) (x:num)
                    else (ib:num->term) (x:num))
               (x:form) /\
               (x:form) IN (B:form->bool)) [42]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form")),12,11,10,9,8,5,4,3,30;
          (\(x':form).
               (r:form) =
               (formsubst:(num->term)->form->form) (ib:num->term)
               (x':form) /\
               (x':form) IN (B:form->bool)) =
          (\(x':form).
               (r:form) =
               (formsubst:(num->term)->form->form)
               (\(x:num).
                    if (x:num) IN
                       (FVS:(form->bool)->num->bool) (A:form->bool)
                    then (ia:num->term) (x:num)
                    else (ib:num->term) (x:num))
               (x':form) /\
               (x':form) IN (B:form->bool)) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),12,11,10,9,8,5,4,3,42;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),12,11,10,9,8,5,4,3,43;
        !(x:form).
            (?(x':form).
                 (x:form) =
                 (formsubst:(num->term)->form->form) (ib:num->term)
                 (x':form) /\
                 (x':form) IN (B:form->bool)) =
            (?(x':form).
                 (x:form) =
                 (formsubst:(num->term)->form->form)
                 (\(x:num).
                      if (x:num) IN
                         (FVS:(form->bool)->num->bool) (A:form->bool)
                      then (ia:num->term) (x:num)
                      else (ib:num->term) (x:num))
                 (x':form) /\
                 (x':form) IN (B:form->bool)) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "r:form")),12,11,10,9,8,5,4,3,29;
        (!(x:form).
             (?(x':form).
                  (x:form) =
                  (formsubst:(num->term)->form->form) (ia:num->term)
                  (x':form) /\
                  (x':form) IN (A:form->bool)) =
             (?(x':form).
                  (x:form) =
                  (formsubst:(num->term)->form->form)
                  (\(x:num).
                       if (x:num) IN
                          (FVS:(form->bool)->num->bool) (A:form->bool)
                       then (ia:num->term) (x:num)
                       else (ib:num->term) (x:num))
                  (x':form) /\
                  (x':form) IN (A:form->bool))) /\
        (!(x:form).
             (?(x':form).
                  (x:form) =
                  (formsubst:(num->term)->form->form) (ib:num->term)
                  (x':form) /\
                  (x':form) IN (B:form->bool)) =
             (?(x':form).
                  (x:form) =
                  (formsubst:(num->term)->form->form)
                  (\(x:num).
                       if (x:num) IN
                          (FVS:(form->bool)->num->bool) (A:form->bool)
                       then (ia:num->term) (x:num)
                       else (ib:num->term) (x:num))
                  (x':form) /\
                  (x':form) IN (B:form->bool))) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),12,11,10,9,8,5,4,3,28,44;
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((formsubst:(num->term)->form->form) (ia:num->term))
        (A:form->bool) =
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((formsubst:(num->term)->form->form)
        (\(x:num).
             if (x:num) IN (FVS:(form->bool)->num->bool) (A:form->bool)
             then (ia:num->term) (x:num)
             else (ib:num->term) (x:num)))
        (A:form->bool) /\
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((formsubst:(num->term)->form->form) (ib:num->term))
        (B:form->bool) =
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((formsubst:(num->term)->form->form)
        (\(x:num).
             if (x:num) IN (FVS:(form->bool)->num->bool) (A:form->bool)
             then (ia:num->term) (x:num)
             else (ib:num->term) (x:num)))
        (B:form->bool) [46]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE]),12,11,10,9,8,5,4,3,45;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x. if x IN FVS(A) then ia(x) else ib(x):term")),12,11,10,9,8,5,4,3,46;
      (?(i:num->term).
           (B':form->bool) =
           (IMAGE:(form->form)->(form->bool)->form->bool)
           ((formsubst:(num->term)->form->form) (i:num->term))
           (B:form->bool))
      ==> (?(i:num->term).
               (IMAGE:(form->form)->(form->bool)->form->bool)
               ((formsubst:(num->term)->form->form) (ia:num->term))
               (A:form->bool) =
               (IMAGE:(form->form)->(form->bool)->form->bool)
               ((formsubst:(num->term)->form->form) (i:num->term))
               (A:form->bool) /\
               (B':form->bool) =
               (IMAGE:(form->form)->(form->bool)->form->bool)
               ((formsubst:(num->term)->form->form) (i:num->term))
               (B:form->bool)) [47]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "ib:num->term") SUBST1_TAC)),12,11,10,9,8,5,4,3,14;
      (B':form->bool) instance_of (B:form->bool)
      ==> (?(i:num->term).
               (IMAGE:(form->form)->(form->bool)->form->bool)
               ((formsubst:(num->term)->form->form) (ia:num->term))
               (A:form->bool) =
               (IMAGE:(form->form)->(form->bool)->form->bool)
               ((formsubst:(num->term)->form->form) (i:num->term))
               (A:form->bool) /\
               (B':form->bool) =
               (IMAGE:(form->form)->(form->bool)->form->bool)
               ((formsubst:(num->term)->form->form) (i:num->term))
               (B:form->bool)) [48]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [instance_of]),12,11,10,9,8,5,4,3,47;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "B' instance_of B")),12,11,10,9,8,6,5,4,3,48;
    (?(i:num->term).
         (A':form->bool) =
         (IMAGE:(form->form)->(form->bool)->form->bool)
         ((formsubst:(num->term)->form->form) (i:num->term))
         (A:form->bool))
    ==> (?(i:num->term).
             (A':form->bool) =
             (IMAGE:(form->form)->(form->bool)->form->bool)
             ((formsubst:(num->term)->form->form) (i:num->term))
             (A:form->bool) /\
             (B':form->bool) =
             (IMAGE:(form->form)->(form->bool)->form->bool)
             ((formsubst:(num->term)->form->form) (i:num->term))
             (B:form->bool)) [49]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "ia:num->term") SUBST1_TAC)),12,11,10,9,8,6,5,4,3,13;
    (A':form->bool) instance_of (A:form->bool)
    ==> (?(i:num->term).
             (A':form->bool) =
             (IMAGE:(form->form)->(form->bool)->form->bool)
             ((formsubst:(num->term)->form->form) (i:num->term))
             (A:form->bool) /\
             (B':form->bool) =
             (IMAGE:(form->form)->(form->bool)->form->bool)
             ((formsubst:(num->term)->form->form) (i:num->term))
             (B:form->bool)) [50]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [instance_of]),12,11,10,9,8,6,5,4,3,49;
    ?(i:num->term).
        (A':form->bool) =
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((formsubst:(num->term)->form->form) (i:num->term))
        (A:form->bool) /\
        (B':form->bool) =
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((formsubst:(num->term)->form->form) (i:num->term))
        (B:form->bool) [51]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "A' instance_of A")),12,11,10,9,8,7,6,5,4,3,50;
    (((!) :((num->term)->bool)->bool)
     (\(i :num->term).
      ((((==>) :bool->bool->bool)
        ((((=) :(form->bool)->(form->bool)->bool)
          (((IMAGE :(form->form)->(form->bool)->form->bool)
            ((formsubst :(num->term)->form->form) (i :num->term)))
           (B :form->bool))) (B' :form->bool)))
       ((((==>) :bool->bool->bool)
         ((((=) :(form->bool)->(form->bool)->bool)
           (((IMAGE :(form->form)->(form->bool)->form->bool)
             ((formsubst :(num->term)->form->form) (i :num->term)))
            (A :form->bool))) (A' :form->bool)))
        (((?) :((form->bool)->bool)->bool)
         (\(A1 :form->bool).
          (((?) :((form->bool)->bool)->bool)
           (\(B1 :form->bool).
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (A1 :form->bool)) (A :form->bool)))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(form->bool)->(form->bool)->bool)
                 (B1 :form->bool)) (B :form->bool)))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :(form->bool)->(form->bool)->bool)
                   (A1 :form->bool)) (EMPTY :form->bool))))
               ((((/\) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :(form->bool)->(form->bool)->bool)
                    (B1 :form->bool)) (EMPTY :form->bool))))
                ((((/\) :bool->bool->bool)
                  (((?) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((Unifies :(num->term)->(form->bool)->bool)
                      (i :num->term))
                     ((((UNION) :(form->bool)->(form->bool)->form->bool)
                       (A1 :form->bool))
                      ((GSPEC :(form->bool)->form->bool)
                       (\(v :form).
                        (((?) :(form->bool)->bool)
                         (\(l :form).
                          ((((SETSPEC :form->bool->form->bool)
                             (v :form))
                            ((((IN) :form->(form->bool)->bool)
                              (l :form)) (B1 :form->bool)))
                           ((~~ :form->form) (l :form))))))))))))
                 (((!) :((num->term)->bool)->bool)
                  (\(j :num->term).
                   ((((==>) :bool->bool->bool)
                     (((ismgu :(form->bool)->(num->term)->bool)
                       ((((UNION) :(form->bool)->(form->bool)->form->bool)
                         (A1 :form->bool))
                        ((GSPEC :(form->bool)->form->bool)
                         (\(v :form).
                          (((?) :(form->bool)->bool)
                           (\(l :form).
                            ((((SETSPEC :form->bool->form->bool)
                               (v :form))
                              ((((IN) :form->(form->bool)->bool)
                                (l :form)) (B1 :form->bool)))
                             ((~~ :form->form) (l :form)))))))))
                      (j :num->term)))
                    ((((instance_of) :(form->bool)->(form->bool)->bool)
                      (C' :form->bool))
                     (((IMAGE :(form->form)->(form->bool)->form->bool)
                       ((formsubst :(num->term)->form->form)
                        (j :num->term)))
                      ((((UNION) :(form->bool)->(form->bool)->form->bool)
                        ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                          (A :form->bool)) (A1 :form->bool)))
                       ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                         (B :form->bool)) (B1 :form->bool))))))))))))))))))))) [52]
    proof
      let i be num->term;
      assume (IMAGE:(form->form)->(form->bool)->form->bool)
             ((formsubst:(num->term)->form->form) (i:num->term))
             (B:form->bool) =
             (B':form->bool) [53];
      assume (IMAGE:(form->form)->(form->bool)->form->bool)
             ((formsubst:(num->term)->form->form) (i:num->term))
             (A:form->bool) =
             (A':form->bool) [54];
      (((!) :((form->bool)->bool)->bool)
       (\(A1 :form->bool).
        ((((==>) :bool->bool->bool)
          ((((=) :(form->bool)->(form->bool)->bool)
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(q :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (q :form))
                     (A :form->bool)))
                   ((((=) :form->form->bool)
                     (((formsubst :(num->term)->form->form)
                       (i :num->term)) (q :form))) (p :form))))
                 (q :form))))))) (A1 :form->bool)))
         (((?) :((form->bool)->bool)->bool)
          (\(A1 :form->bool).
           (((?) :((form->bool)->bool)->bool)
            (\(B1 :form->bool).
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(form->bool)->(form->bool)->bool)
                 (A1 :form->bool)) (A :form->bool)))
              ((((/\) :bool->bool->bool)
                ((((SUBSET) :(form->bool)->(form->bool)->bool)
                  (B1 :form->bool)) (B :form->bool)))
               ((((/\) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :(form->bool)->(form->bool)->bool)
                    (A1 :form->bool)) (EMPTY :form->bool))))
                ((((/\) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((=) :(form->bool)->(form->bool)->bool)
                     (B1 :form->bool)) (EMPTY :form->bool))))
                 ((((/\) :bool->bool->bool)
                   (((?) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((Unifies :(num->term)->(form->bool)->bool)
                       (i :num->term))
                      ((((UNION) :(form->bool)->(form->bool)->form->bool)
                        (A1 :form->bool))
                       ((GSPEC :(form->bool)->form->bool)
                        (\(v :form).
                         (((?) :(form->bool)->bool)
                          (\(l :form).
                           ((((SETSPEC :form->bool->form->bool)
                              (v :form))
                             ((((IN) :form->(form->bool)->bool)
                               (l :form)) (B1 :form->bool)))
                            ((~~ :form->form) (l :form))))))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((==>) :bool->bool->bool)
                      (((ismgu :(form->bool)->(num->term)->bool)
                        ((((UNION) :(form->bool)->(form->bool)->form->bool)
                          (A1 :form->bool))
                         ((GSPEC :(form->bool)->form->bool)
                          (\(v :form).
                           (((?) :(form->bool)->bool)
                            (\(l :form).
                             ((((SETSPEC :form->bool->form->bool)
                                (v :form))
                               ((((IN) :form->(form->bool)->bool)
                                 (l :form)) (B1 :form->bool)))
                              ((~~ :form->form) (l :form)))))))))
                       (j :num->term)))
                     ((((instance_of) :(form->bool)->(form->bool)->bool)
                       (C' :form->bool))
                      (((IMAGE :(form->form)->(form->bool)->form->bool)
                        ((formsubst :(num->term)->form->form)
                         (j :num->term)))
                       ((((UNION) :(form->bool)->(form->bool)->form->bool)
                         ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                           (A :form->bool)) (A1 :form->bool)))
                        ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                          (B :form->bool)) (B1 :form->bool)))))))))))))))))))) [55]
      proof
        let A1 be form->bool;
        assume {(q:form) | (q:form) IN (A:form->bool) /\
                           (formsubst:(num->term)->form->form)
                           (i:num->term)
                           (q:form) =
                           (p:form)} =
               (A1:form->bool) [56];
        (((!) :((form->bool)->bool)->bool)
         (\(B1 :form->bool).
          ((((==>) :bool->bool->bool)
            ((((=) :(form->bool)->(form->bool)->bool)
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(r :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :form->(form->bool)->bool) (r :form))
                       (B :form->bool)))
                     ((((=) :form->form->bool)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (r :form)))
                      ((~~ :form->form) (p :form))))) (r :form)))))))
             (B1 :form->bool)))
           (((?) :((form->bool)->bool)->bool)
            (\(A1 :form->bool).
             (((?) :((form->bool)->bool)->bool)
              (\(B1 :form->bool).
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(form->bool)->(form->bool)->bool)
                   (A1 :form->bool)) (A :form->bool)))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(form->bool)->(form->bool)->bool)
                    (B1 :form->bool)) (B :form->bool)))
                 ((((/\) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :(form->bool)->(form->bool)->bool)
                      (A1 :form->bool)) (EMPTY :form->bool))))
                  ((((/\) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((=) :(form->bool)->(form->bool)->bool)
                       (B1 :form->bool)) (EMPTY :form->bool))))
                   ((((/\) :bool->bool->bool)
                     (((?) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       (((Unifies :(num->term)->(form->bool)->bool)
                         (i :num->term))
                        ((((UNION) :(form->bool)->(form->bool)->form->bool)
                          (A1 :form->bool))
                         ((GSPEC :(form->bool)->form->bool)
                          (\(v :form).
                           (((?) :(form->bool)->bool)
                            (\(l :form).
                             ((((SETSPEC :form->bool->form->bool)
                                (v :form))
                               ((((IN) :form->(form->bool)->bool)
                                 (l :form)) (B1 :form->bool)))
                              ((~~ :form->form) (l :form))))))))))))
                    (((!) :((num->term)->bool)->bool)
                     (\(j :num->term).
                      ((((==>) :bool->bool->bool)
                        (((ismgu :(form->bool)->(num->term)->bool)
                          ((((UNION) :(form->bool)->(form->bool)->form->bool)
                            (A1 :form->bool))
                           ((GSPEC :(form->bool)->form->bool)
                            (\(v :form).
                             (((?) :(form->bool)->bool)
                              (\(l :form).
                               ((((SETSPEC :form->bool->form->bool)
                                  (v :form))
                                 ((((IN) :form->(form->bool)->bool)
                                   (l :form)) (B1 :form->bool)))
                                ((~~ :form->form) (l :form)))))))))
                         (j :num->term)))
                       ((((instance_of) :(form->bool)->(form->bool)->bool)
                         (C' :form->bool))
                        (((IMAGE :(form->form)->(form->bool)->form->bool)
                          ((formsubst :(num->term)->form->form)
                           (j :num->term)))
                         ((((UNION) :(form->bool)->(form->bool)->form->bool)
                           ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                             (A :form->bool)) (A1 :form->bool)))
                          ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                            (B :form->bool)) (B1 :form->bool)))))))))))))))))))) [57]
        proof
          let B1 be form->bool;
          assume {(r:form) | (r:form) IN (B:form->bool) /\
                             (formsubst:(num->term)->form->form)
                             (i:num->term)
                             (r:form) =
                             (~~ :form->form) (p:form)} =
                 (B1:form->bool) [58];
          !(p':form) (q:form).
              (formsubst:(num->term)->form->form) (i:num->term)
              (q:form) =
              (p:form)
              ==> (q:form) IN (A:form->bool)
              ==> (formsubst:(num->term)->form->form) (i:num->term)
                  (p':form) =
                  (p:form)
              ==> (p':form) IN (A:form->bool)
              ==> (formsubst:(num->term)->form->form) (i:num->term)
                  (p':form) =
                  (formsubst:(num->term)->form->form) (i:num->term)
                  (q:form) [59]
          proof
            let p' q be form;
            assume (formsubst:(num->term)->form->form) (i:num->term)
                   (q:form) =
                   (p:form) [60];
            assume (q:form) IN (A:form->bool) [61];
            assume (formsubst:(num->term)->form->form) (i:num->term)
                   (p':form) =
                   (p:form) [62];
            assume (p':form) IN (A:form->bool) [63];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [FORMSUBST_NEGATE]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,63,62,61,60;
          !(l:form) (p':form) (q:form).
              (q:form) = (~~ :form->form) (l:form)
              ==> (formsubst:(num->term)->form->form) (i:num->term)
                  (l:form) =
                  (~~ :form->form) (p:form)
              ==> (l:form) IN (B:form->bool)
              ==> (formsubst:(num->term)->form->form) (i:num->term)
                  (p':form) =
                  (p:form)
              ==> (p':form) IN (A:form->bool)
              ==> (formsubst:(num->term)->form->form) (i:num->term)
                  (p':form) =
                  (formsubst:(num->term)->form->form) (i:num->term)
                  (q:form) [64]
          proof
            let l p' q be form;
            assume (q:form) = (~~ :form->form) (l:form) [65];
            assume (formsubst:(num->term)->form->form) (i:num->term)
                   (l:form) =
                   (~~ :form->form) (p:form) [66];
            assume (l:form) IN (B:form->bool) [67];
            assume (formsubst:(num->term)->form->form) (i:num->term)
                   (p':form) =
                   (p:form) [68];
            assume (p':form) IN (A:form->bool) [69];
            (p:form) = (~~ :form->form) ((~~ :form->form) (p:form)) [70]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_NEGATE; FORMSUBST_LITERAL]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,69,68,67,66,65;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FORMSUBST_NEGATE]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,69,68,67,66,65,70;
          !(l:form) (p':form) (q:form).
              (formsubst:(num->term)->form->form) (i:num->term)
              (q:form) =
              (p:form)
              ==> (q:form) IN (A:form->bool)
              ==> (p':form) = (~~ :form->form) (l:form)
              ==> (formsubst:(num->term)->form->form) (i:num->term)
                  (l:form) =
                  (~~ :form->form) (p:form)
              ==> (l:form) IN (B:form->bool)
              ==> (formsubst:(num->term)->form->form) (i:num->term)
                  (p':form) =
                  (formsubst:(num->term)->form->form) (i:num->term)
                  (q:form) [71]
          proof
            let l p' q be form;
            assume (formsubst:(num->term)->form->form) (i:num->term)
                   (q:form) =
                   (p:form) [72];
            assume (q:form) IN (A:form->bool) [73];
            assume (p':form) = (~~ :form->form) (l:form) [74];
            assume (formsubst:(num->term)->form->form) (i:num->term)
                   (l:form) =
                   (~~ :form->form) (p:form) [75];
            assume (l:form) IN (B:form->bool) [76];
            (~~ :form->form) ((~~ :form->form) (p:form)) = (p:form) [77]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_NEGATE; FORMSUBST_LITERAL]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,76,75,74,73,72;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FORMSUBST_NEGATE]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,76,75,74,73,72,77;
          !(l':form) (l:form) (p':form) (q:form).
              (q:form) = (~~ :form->form) (l':form)
              ==> (formsubst:(num->term)->form->form) (i:num->term)
                  (l':form) =
                  (~~ :form->form) (p:form)
              ==> (l':form) IN (B:form->bool)
              ==> (p':form) = (~~ :form->form) (l:form)
              ==> (formsubst:(num->term)->form->form) (i:num->term)
                  (l:form) =
                  (~~ :form->form) (p:form)
              ==> (l:form) IN (B:form->bool)
              ==> (formsubst:(num->term)->form->form) (i:num->term)
                  (p':form) =
                  (formsubst:(num->term)->form->form) (i:num->term)
                  (q:form) [78]
          proof
            let l' l p' q be form;
            assume (q:form) = (~~ :form->form) (l':form) [79];
            assume (formsubst:(num->term)->form->form) (i:num->term)
                   (l':form) =
                   (~~ :form->form) (p:form) [80];
            assume (l':form) IN (B:form->bool) [81];
            assume (p':form) = (~~ :form->form) (l:form) [82];
            assume (formsubst:(num->term)->form->form) (i:num->term)
                   (l:form) =
                   (~~ :form->form) (p:form) [83];
            assume (l:form) IN (B:form->bool) [84];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [FORMSUBST_NEGATE]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,84,83,82,81,80,79;
          !(p':form) (q:form).
              ((p':form) IN (A:form->bool) /\
               (formsubst:(num->term)->form->form) (i:num->term)
               (p':form) =
               (p:form) \/
               (?(l:form).
                    ((l:form) IN (B:form->bool) /\
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (l:form) =
                     (~~ :form->form) (p:form)) /\
                    (p':form) = (~~ :form->form) (l:form))) /\
              ((q:form) IN (A:form->bool) /\
               (formsubst:(num->term)->form->form) (i:num->term)
               (q:form) =
               (p:form) \/
               (?(l:form).
                    ((l:form) IN (B:form->bool) /\
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (l:form) =
                     (~~ :form->form) (p:form)) /\
                    (q:form) = (~~ :form->form) (l:form)))
              ==> (formsubst:(num->term)->form->form) (i:num->term)
                  (p':form) =
                  (formsubst:(num->term)->form->form) (i:num->term)
                  (q:form) [85]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT STRIP_TAC),12,11,10,9,8,7,6,5,4,3,54,53,56,58,59,64,71,78;
          (Unifies:(num->term)->(form->bool)->bool) (i:num->term)
          ({(q:form) | (q:form) IN (A:form->bool) /\
                       (formsubst:(num->term)->form->form)
                       (i:num->term)
                       (q:form) =
                       (p:form)} UNION
           {(~~ :form->form) (l:form) | (l:form) IN
                                        {(r:form) | 
                                        (r:form) IN (B:form->bool) /\
                                        (formsubst:(num->term)->form->form)
                                        (i:num->term)
                                        (r:form) =
                                        (~~ :form->form) (p:form)}}) [86]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Unifies_DEF; IN_UNION; IN_ELIM_THM]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,85;
          (Unifies:(num->term)->(form->bool)->bool) (i:num->term)
          ((A1:form->bool) UNION
           {(~~ :form->form) (l:form) | (l:form) IN (B1:form->bool)}) [87]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["A1"; "B1"]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,86;
          ((((==>) :bool->bool->bool)
            (((Unifies :(num->term)->(form->bool)->bool)
              (i :num->term))
             ((((UNION) :(form->bool)->(form->bool)->form->bool)
               (A1 :form->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(l :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (l :form))
                     (B1 :form->bool))) ((~~ :form->form) (l :form))))))))))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               (A1 :form->bool)) (A :form->bool)))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (B1 :form->bool)) (B :form->bool)))
             ((((/\) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :(form->bool)->(form->bool)->bool)
                  (A1 :form->bool)) (EMPTY :form->bool))))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :(form->bool)->(form->bool)->bool)
                   (B1 :form->bool)) (EMPTY :form->bool))))
               ((((/\) :bool->bool->bool)
                 (((?) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((Unifies :(num->term)->(form->bool)->bool)
                     (i :num->term))
                    ((((UNION) :(form->bool)->(form->bool)->form->bool)
                      (A1 :form->bool))
                     ((GSPEC :(form->bool)->form->bool)
                      (\(v :form).
                       (((?) :(form->bool)->bool)
                        (\(l :form).
                         ((((SETSPEC :form->bool->form->bool)
                            (v :form))
                           ((((IN) :form->(form->bool)->bool)
                             (l :form)) (B1 :form->bool)))
                          ((~~ :form->form) (l :form))))))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(j :num->term).
                  ((((==>) :bool->bool->bool)
                    (((ismgu :(form->bool)->(num->term)->bool)
                      ((((UNION) :(form->bool)->(form->bool)->form->bool)
                        (A1 :form->bool))
                       ((GSPEC :(form->bool)->form->bool)
                        (\(v :form).
                         (((?) :(form->bool)->bool)
                          (\(l :form).
                           ((((SETSPEC :form->bool->form->bool)
                              (v :form))
                             ((((IN) :form->(form->bool)->bool)
                               (l :form)) (B1 :form->bool)))
                            ((~~ :form->form) (l :form)))))))))
                     (j :num->term)))
                   ((((instance_of) :(form->bool)->(form->bool)->bool)
                     (C' :form->bool))
                    (((IMAGE :(form->form)->(form->bool)->form->bool)
                      ((formsubst :(num->term)->form->form)
                       (j :num->term)))
                     ((((UNION) :(form->bool)->(form->bool)->form->bool)
                       ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                         (A :form->bool)) (A1 :form->bool)))
                      ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                        (B :form->bool)) (B1 :form->bool)))))))))))))) [88]
          proof
            assume (Unifies:(num->term)->(form->bool)->bool)
                   (i:num->term)
                   ((A1:form->bool) UNION
                    {(~~ :form->form) (l:form) | (l:form) IN
                                                 (B1:form->bool)}) [89];
            {(q:form) | (q:form) IN (A:form->bool) /\
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (q:form) =
                        (p:form)} SUBSET
            (A:form->bool) [90]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [SUBSET; IN_ELIM_THM]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89;
            (A1:form->bool) SUBSET (A:form->bool) [91]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "A1"),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,90;
            {(r:form) | (r:form) IN (B:form->bool) /\
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (r:form) =
                        (~~ :form->form) (p:form)} SUBSET
            (B:form->bool) [92]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [SUBSET; IN_ELIM_THM]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89;
            (B1:form->bool) SUBSET (B:form->bool) [93]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B1"),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,92;
            (?(x:form).
                 (p:form) =
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (x:form) /\
                 (x:form) IN (A:form->bool))
            ==> ~(!(x:form).
                      ~((x:form) IN (A:form->bool) /\
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (x:form) =
                        (p:form))) [94]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),12,11,10,9,8,7,6,4,3,54,53,56,58,89;
            (p:form) IN
            (IMAGE:(form->form)->(form->bool)->form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term))
            (A:form->bool)
            ==> ~(!(x:form).
                      ~((x:form) IN (A:form->bool) /\
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (x:form) =
                        (p:form))) [95]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),12,11,10,9,8,7,6,4,3,54,53,56,58,89,94;
            (p:form) IN (A':form->bool)
            ==> ~(!(x:form).
                      ~((x:form) IN (A:form->bool) /\
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (x:form) =
                        (p:form))) [96]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "A'"),12,11,10,9,8,7,6,4,3,54,53,56,58,89,95;
            ~(!(x:form).
                  ~((x:form) IN (A:form->bool) /\
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (x:form) =
                    (p:form))) [97]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p:form IN A'")),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,96;
            ~({(q:form) | (q:form) IN (A:form->bool) /\
                          (formsubst:(num->term)->form->form)
                          (i:num->term)
                          (q:form) =
                          (p:form)} =
              {}) [98]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,97;
            ~((A1:form->bool) = {}) [99]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "A1"),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,98;
            (?(x:form).
                 (~~ :form->form) (p:form) =
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (x:form) /\
                 (x:form) IN (B:form->bool))
            ==> ~(!(x:form).
                      ~((x:form) IN (B:form->bool) /\
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (x:form) =
                        (~~ :form->form) (p:form))) [100]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),12,11,10,9,8,7,6,5,3,54,53,56,58,89;
            (~~ :form->form) (p:form) IN
            (IMAGE:(form->form)->(form->bool)->form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term))
            (B:form->bool)
            ==> ~(!(x:form).
                      ~((x:form) IN (B:form->bool) /\
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (x:form) =
                        (~~ :form->form) (p:form))) [101]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),12,11,10,9,8,7,6,5,3,54,53,56,58,89,100;
            (~~ :form->form) (p:form) IN (B':form->bool)
            ==> ~(!(x:form).
                      ~((x:form) IN (B:form->bool) /\
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (x:form) =
                        (~~ :form->form) (p:form))) [102]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B'"),12,11,10,9,8,7,6,5,3,54,53,56,58,89,101;
            ~(!(x:form).
                  ~((x:form) IN (B:form->bool) /\
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (x:form) =
                    (~~ :form->form) (p:form))) [103]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~~p IN B'")),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,102;
            ~({(r:form) | (r:form) IN (B:form->bool) /\
                          (formsubst:(num->term)->form->form)
                          (i:num->term)
                          (r:form) =
                          (~~ :form->form) (p:form)} =
              {}) [104]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,103;
            ~((B1:form->bool) = {}) [105]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B1"),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,104;
            (Unifies:(num->term)->(form->bool)->bool) (i:num->term)
            ((A1:form->bool) UNION
             {(~~ :form->form) (l:form) | (l:form) IN (B1:form->bool)}) [106]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89;
            ?(i:num->term).
                (Unifies:(num->term)->(form->bool)->bool) (i:num->term)
                ((A1:form->bool) UNION
                 {(~~ :form->form) (l:form) | (l:form) IN
                                              (B1:form->bool)}) [107]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "i:num->term")),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,106;
            ~((B1:form->bool) = {})
            ==> ~((A1:form->bool) = {})
            ==> (B1:form->bool) SUBSET (B:form->bool)
            ==> (A1:form->bool) SUBSET (A:form->bool)
            ==> (!(j:num->term).
                     (ismgu:(form->bool)->(num->term)->bool)
                     ((A1:form->bool) UNION
                      {(~~ :form->form) (l:form) | (l:form) IN
                                                   (B1:form->bool)})
                     (j:num->term)
                     ==> (C':form->bool) instance_of
                         (IMAGE:(form->form)->(form->bool)->form->bool)
                         ((formsubst:(num->term)->form->form)
                         (j:num->term))
                         ((A:form->bool) DIFF (A1:form->bool) UNION
                          (B:form->bool) DIFF (B1:form->bool))) [108]
            proof
              assume ~((B1:form->bool) = {}) [109];
              assume ~((A1:form->bool) = {}) [110];
              assume (B1:form->bool) SUBSET (B:form->bool) [111];
              assume (A1:form->bool) SUBSET (A:form->bool) [112];
              !(j:num->term).
                  (ismgu:(form->bool)->(num->term)->bool)
                  ((A1:form->bool) UNION
                   {(~~ :form->form) (l:form) | (l:form) IN
                                                (B1:form->bool)})
                  (j:num->term)
                  ==> (C':form->bool) instance_of
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((formsubst:(num->term)->form->form)
                      (j:num->term))
                      ((A:form->bool) DIFF (A1:form->bool) UNION
                       (B:form->bool) DIFF (B1:form->bool)) [113]
              proof
                let j be num->term;
                ((((==>) :bool->bool->bool)
                  (((Unifies :(num->term)->(form->bool)->bool)
                    (j :num->term))
                   ((((UNION) :(form->bool)->(form->bool)->form->bool)
                     (A1 :form->bool))
                    ((GSPEC :(form->bool)->form->bool)
                     (\(v :form).
                      (((?) :(form->bool)->bool)
                       (\(l :form).
                        ((((SETSPEC :form->bool->form->bool) (v :form))
                          ((((IN) :form->(form->bool)->bool) (l :form))
                           (B1 :form->bool)))
                         ((~~ :form->form) (l :form))))))))))
                 ((((==>) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(j' :num->term).
                     ((((==>) :bool->bool->bool)
                       (((Unifies :(num->term)->(form->bool)->bool)
                         (j' :num->term))
                        ((((UNION) :(form->bool)->(form->bool)->form->bool)
                          (A1 :form->bool))
                         ((GSPEC :(form->bool)->form->bool)
                          (\(v :form).
                           (((?) :(form->bool)->bool)
                            (\(l :form).
                             ((((SETSPEC :form->bool->form->bool)
                                (v :form))
                               ((((IN) :form->(form->bool)->bool)
                                 (l :form)) (B1 :form->bool)))
                              ((~~ :form->form) (l :form))))))))))
                      (((?) :((num->term)->bool)->bool)
                       (\(k :num->term).
                        (((!) :(form->bool)->bool)
                         (\(p :form).
                          ((((==>) :bool->bool->bool)
                            ((qfree :form->bool) (p :form)))
                           ((((=) :form->form->bool)
                             (((formsubst :(num->term)->form->form)
                               (j' :num->term)) (p :form)))
                            (((formsubst :(num->term)->form->form)
                              (k :num->term))
                             (((formsubst :(num->term)->form->form)
                               (j :num->term)) (p :form)))))))))))))
                  ((((instance_of) :(form->bool)->(form->bool)->bool)
                    (C' :form->bool))
                   (((IMAGE :(form->form)->(form->bool)->form->bool)
                     ((formsubst :(num->term)->form->form)
                      (j :num->term)))
                    ((((UNION) :(form->bool)->(form->bool)->form->bool)
                      ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                        (A :form->bool)) (A1 :form->bool)))
                     ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                       (B :form->bool)) (B1 :form->bool))))))) [114]
                proof
                  assume (Unifies:(num->term)->(form->bool)->bool)
                         (j:num->term)
                         ((A1:form->bool) UNION
                          {(~~ :form->form) (l:form) | (l:form) IN
                                                       (B1:form->bool)}) [115];
                  !(k:num->term).
                      (!(p:form).
                           (qfree:form->bool) (p:form)
                           ==> (formsubst:(num->term)->form->form)
                               (k:num->term)
                               ((formsubst:(num->term)->form->form)
                                (j:num->term)
                               (p:form)) =
                               (formsubst:(num->term)->form->form)
                               (i:num->term)
                               (p:form))
                      ==> (resolve:form->(form->bool)->(form->bool)->form->bool)
                          (p:form)
                          (A':form->bool)
                          (B':form->bool) instance_of
                          (IMAGE:(form->form)->(form->bool)->form->bool)
                          ((formsubst:(num->term)->form->form)
                          (j:num->term))
                          ((A:form->bool) DIFF (A1:form->bool) UNION
                           (B:form->bool) DIFF (B1:form->bool)) [116]
                  proof
                    let k be num->term;
                    assume !(p:form).
                               (qfree:form->bool) (p:form)
                               ==> (formsubst:(num->term)->form->form)
                                   (k:num->term)
                                   ((formsubst:(num->term)->form->form)
                                    (j:num->term)
                                   (p:form)) =
                                   (formsubst:(num->term)->form->form)
                                   (i:num->term)
                                   (p:form) [117];
                    !(x:form).
                        ((?(x':form).
                              (x:form) =
                              (formsubst:(num->term)->form->form)
                              (i:num->term)
                              (x':form) /\
                              (x':form) IN (A:form->bool)) /\
                         ~((x:form) = (p:form))) =
                        (?(x':form).
                             (x:form) =
                             (formsubst:(num->term)->form->form)
                             (i:num->term)
                             (x':form) /\
                             (x':form) IN (A:form->bool) /\
                             ~((x':form) IN (A:form->bool) /\
                               (formsubst:(num->term)->form->form)
                               (i:num->term)
                               (x':form) =
                               (p:form))) [118]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117;
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    (A:form->bool) DELETE
                    (p:form) =
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    ((A:form->bool) DIFF
                     {(q:form) | (q:form) IN (A:form->bool) /\
                                 (formsubst:(num->term)->form->form)
                                 (i:num->term)
                                 (q:form) =
                                 (p:form)}) [119]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_DELETE; IN_DIFF; IN_ELIM_THM]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,118;
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    (A:form->bool) DELETE
                    (p:form) =
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    ((A:form->bool) DIFF (A1:form->bool)) [120]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "A1"),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,119;
                    !(x:form).
                        ((?(x':form).
                              (x:form) =
                              (formsubst:(num->term)->form->form)
                              (i:num->term)
                              (x':form) /\
                              (x':form) IN (B:form->bool)) /\
                         ~((x:form) = (~~ :form->form) (p:form))) =
                        (?(x':form).
                             (x:form) =
                             (formsubst:(num->term)->form->form)
                             (i:num->term)
                             (x':form) /\
                             (x':form) IN (B:form->bool) /\
                             ~((x':form) IN (B:form->bool) /\
                               (formsubst:(num->term)->form->form)
                               (i:num->term)
                               (x':form) =
                               (~~ :form->form) (p:form))) [121]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117;
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    (B:form->bool) DELETE
                    (~~ :form->form) (p:form) =
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    ((B:form->bool) DIFF
                     {(r:form) | (r:form) IN (B:form->bool) /\
                                 (formsubst:(num->term)->form->form)
                                 (i:num->term)
                                 (r:form) =
                                 (~~ :form->form) (p:form)}) [122]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_DELETE; IN_DIFF; IN_ELIM_THM]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,121;
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    (B:form->bool) DELETE
                    (~~ :form->form) (p:form) =
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    ((B:form->bool) DIFF (B1:form->bool)) [123]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B1"),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,122;
                    !(q:form).
                        (q:form) IN (A:form->bool) /\
                        ~((q:form) IN (A1:form->bool)) \/
                        (q:form) IN (B:form->bool) /\
                        ~((q:form) IN (B1:form->bool))
                        ==> (formsubst:(num->term)->form->form)
                            (k:num->term)
                            ((formsubst:(num->term)->form->form)
                             (j:num->term)
                            (q:form)) =
                            (formsubst:(num->term)->form->form)
                            (i:num->term)
                            (q:form) [124]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [QFREE_LITERAL]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117;
                    !(q:form).
                        (q:form) IN
                        (A:form->bool) DIFF (A1:form->bool) UNION
                        (B:form->bool) DIFF (B1:form->bool)
                        ==> (formsubst:(num->term)->form->form)
                            (k:num->term)
                            ((formsubst:(num->term)->form->form)
                             (j:num->term)
                            (q:form)) =
                            (formsubst:(num->term)->form->form)
                            (i:num->term)
                            (q:form) [125]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_DIFF]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,124;
                    !(s:form->bool).
                        (A:form->bool) DIFF (A1:form->bool) UNION
                        (B:form->bool) DIFF (B1:form->bool) =
                        (s:form->bool)
                        ==> (!(q:form).
                                 (q:form) IN (s:form->bool)
                                 ==> (formsubst:(num->term)->form->form)
                                     (k:num->term)
                                     ((formsubst:(num->term)->form->form)
                                      (j:num->term)
                                     (q:form)) =
                                     (formsubst:(num->term)->form->form)
                                     (i:num->term)
                                     (q:form))
                        ==> (IMAGE:(form->form)->(form->bool)->form->bool)
                            ((formsubst:(num->term)->form->form)
                            (i:num->term))
                            (s:form->bool) =
                            (IMAGE:(form->form)->(form->bool)->form->bool)
                            ((formsubst:(num->term)->form->form)
                             (k:num->term) o
                             (formsubst:(num->term)->form->form)
                             (j:num->term))
                            (s:form->bool) [126]
                    proof
                      let s be form->bool;
                      assume (A:form->bool) DIFF (A1:form->bool) UNION
                             (B:form->bool) DIFF (B1:form->bool) =
                             (s:form->bool) [127];
                      (!(q:form).
                           (q:form) IN (s:form->bool)
                           ==> (formsubst:(num->term)->form->form)
                               (k:num->term)
                               ((formsubst:(num->term)->form->form)
                                (j:num->term)
                               (q:form)) =
                               (formsubst:(num->term)->form->form)
                               (i:num->term)
                               (q:form))
                      ==> (!(x:form).
                               (?(x':form).
                                    (x:form) =
                                    (formsubst:(num->term)->form->form)
                                    (i:num->term)
                                    (x':form) /\
                                    (x':form) IN (s:form->bool)) =
                               (?(x':form).
                                    (x:form) =
                                    (formsubst:(num->term)->form->form)
                                    (k:num->term)
                                    ((formsubst:(num->term)->form->form)
                                     (j:num->term)
                                    (x':form)) /\
                                    (x':form) IN (s:form->bool))) [128]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,127;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; o_THM]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,127,128;
                    (!(q:form).
                         (q:form) IN
                         (A:form->bool) DIFF (A1:form->bool) UNION
                         (B:form->bool) DIFF (B1:form->bool)
                         ==> (formsubst:(num->term)->form->form)
                             (k:num->term)
                             ((formsubst:(num->term)->form->form)
                              (j:num->term)
                             (q:form)) =
                             (formsubst:(num->term)->form->form)
                             (i:num->term)
                             (q:form))
                    ==> (IMAGE:(form->form)->(form->bool)->form->bool)
                        ((formsubst:(num->term)->form->form)
                        (i:num->term))
                        ((A:form->bool) DIFF (A1:form->bool) UNION
                         (B:form->bool) DIFF (B1:form->bool)) =
                        (IMAGE:(form->form)->(form->bool)->form->bool)
                        ((formsubst:(num->term)->form->form)
                         (k:num->term) o
                         (formsubst:(num->term)->form->form)
                         (j:num->term))
                        ((A:form->bool) DIFF (A1:form->bool) UNION
                         (B:form->bool) DIFF (B1:form->bool)) [129]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "s:form->bool = A DIFF A1 UNION B DIFF B1")),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,126;
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    ((A:form->bool) DIFF (A1:form->bool) UNION
                     (B:form->bool) DIFF (B1:form->bool)) =
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (k:num->term) o
                     (formsubst:(num->term)->form->form) (j:num->term))
                    ((A:form->bool) DIFF (A1:form->bool) UNION
                     (B:form->bool) DIFF (B1:form->bool)) [130]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!q. q IN (A DIFF A1 UNION B DIFF B1)\n                    ==> (formsubst k (formsubst j q) = formsubst i q)")
  MP_TAC),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,125,129;
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    ((A:form->bool) DIFF (A1:form->bool)) UNION
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    ((B:form->bool) DIFF (B1:form->bool)) =
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (k:num->term) o
                     (formsubst:(num->term)->form->form) (j:num->term))
                    ((A:form->bool) DIFF (A1:form->bool)) UNION
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (k:num->term) o
                     (formsubst:(num->term)->form->form) (j:num->term))
                    ((B:form->bool) DIFF (B1:form->bool)) [131]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM IMAGE_UNION]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,130;
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    ((A:form->bool) DIFF (A1:form->bool)) UNION
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    (B:form->bool) DELETE
                    (~~ :form->form) (p:form) =
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (k:num->term) o
                     (formsubst:(num->term)->form->form) (j:num->term))
                    ((A:form->bool) DIFF (A1:form->bool)) UNION
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (k:num->term) o
                     (formsubst:(num->term)->form->form) (j:num->term))
                    ((B:form->bool) DIFF (B1:form->bool)) [132]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "IMAGE (formsubst i) B DELETE ~~p =\n                IMAGE (formsubst i) (B DIFF B1)")
  SUBST1_TAC),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,123,131;
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    (A:form->bool) DELETE
                    (p:form) UNION
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term))
                    (B:form->bool) DELETE
                    (~~ :form->form) (p:form) =
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (k:num->term) o
                     (formsubst:(num->term)->form->form) (j:num->term))
                    ((A:form->bool) DIFF (A1:form->bool)) UNION
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (k:num->term) o
                     (formsubst:(num->term)->form->form) (j:num->term))
                    ((B:form->bool) DIFF (B1:form->bool)) [133]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "IMAGE (formsubst i) A DELETE p =\n                IMAGE (formsubst i) (A DIFF A1)")
  SUBST1_TAC),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,120,132;
                    (resolve:form->(form->bool)->(form->bool)->form->bool)
                    (p:form)
                    ((IMAGE:(form->form)->(form->bool)->form->bool)
                     ((formsubst:(num->term)->form->form)
                     (i:num->term))
                    (A:form->bool))
                    ((IMAGE:(form->form)->(form->bool)->form->bool)
                     ((formsubst:(num->term)->form->form)
                     (i:num->term))
                    (B:form->bool)) =
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (k:num->term))
                    ((IMAGE:(form->form)->(form->bool)->form->bool)
                     ((formsubst:(num->term)->form->form)
                     (j:num->term))
                    ((A:form->bool) DIFF (A1:form->bool) UNION
                     (B:form->bool) DIFF (B1:form->bool))) [134]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMAGE_UNION; GSYM IMAGE_o; resolve]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,133;
                    (resolve:form->(form->bool)->(form->bool)->form->bool)
                    (p:form)
                    (A':form->bool)
                    (B':form->bool) =
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (k:num->term))
                    ((IMAGE:(form->form)->(form->bool)->form->bool)
                     ((formsubst:(num->term)->form->form)
                     (j:num->term))
                    ((A:form->bool) DIFF (A1:form->bool) UNION
                     (B:form->bool) DIFF (B1:form->bool))) [135]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["A'"; "B'"]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,134;
                    ?(i:num->term).
                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                        (p:form)
                        (A':form->bool)
                        (B':form->bool) =
                        (IMAGE:(form->form)->(form->bool)->form->bool)
                        ((formsubst:(num->term)->form->form)
                        (i:num->term))
                        ((IMAGE:(form->form)->(form->bool)->form->bool)
                         ((formsubst:(num->term)->form->form)
                         (j:num->term))
                        ((A:form->bool) DIFF (A1:form->bool) UNION
                         (B:form->bool) DIFF (B1:form->bool))) [136]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:num->term")),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,135;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [instance_of]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,117,136;
                  (?(k:num->term).
                       !(p:form).
                           (qfree:form->bool) (p:form)
                           ==> (formsubst:(num->term)->form->form)
                               (i:num->term)
                               (p:form) =
                               (formsubst:(num->term)->form->form)
                               (k:num->term)
                               ((formsubst:(num->term)->form->form)
                                (j:num->term)
                               (p:form)))
                  ==> (resolve:form->(form->bool)->(form->bool)->form->bool)
                      (p:form)
                      (A':form->bool)
                      (B':form->bool) instance_of
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((formsubst:(num->term)->form->form)
                      (j:num->term))
                      ((A:form->bool) DIFF (A1:form->bool) UNION
                       (B:form->bool) DIFF (B1:form->bool)) [137]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num->term") ((o) ASSUME_TAC GSYM))),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,116;
                  ((Unifies:(num->term)->(form->bool)->bool)
                   (i:num->term)
                   ((A1:form->bool) UNION
                    {(~~ :form->form) (l:form) | (l:form) IN
                                                 (B1:form->bool)})
                   ==> (?(k:num->term).
                            !(p:form).
                                (qfree:form->bool) (p:form)
                                ==> (formsubst:(num->term)->form->form)
                                    (i:num->term)
                                    (p:form) =
                                    (formsubst:(num->term)->form->form)
                                    (k:num->term)
                                    ((formsubst:(num->term)->form->form)
                                     (j:num->term)
                                    (p:form))))
                  ==> (C':form->bool) instance_of
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((formsubst:(num->term)->form->form)
                      (j:num->term))
                      ((A:form->bool) DIFF (A1:form->bool) UNION
                       (B:form->bool) DIFF (B1:form->bool)) [138]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,137;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "i:num->term")))),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,115,138;
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((Unifies :(num->term)->(form->bool)->bool)
                      (j :num->term))
                     ((((UNION) :(form->bool)->(form->bool)->form->bool)
                       (A1 :form->bool))
                      ((GSPEC :(form->bool)->form->bool)
                       (\(v :form).
                        (((?) :(form->bool)->bool)
                         (\(l :form).
                          ((((SETSPEC :form->bool->form->bool)
                             (v :form))
                            ((((IN) :form->(form->bool)->bool)
                              (l :form)) (B1 :form->bool)))
                           ((~~ :form->form) (l :form))))))))))
                   (((!) :((num->term)->bool)->bool)
                    (\(j' :num->term).
                     ((((==>) :bool->bool->bool)
                       (((Unifies :(num->term)->(form->bool)->bool)
                         (j' :num->term))
                        ((((UNION) :(form->bool)->(form->bool)->form->bool)
                          (A1 :form->bool))
                         ((GSPEC :(form->bool)->form->bool)
                          (\(v :form).
                           (((?) :(form->bool)->bool)
                            (\(l :form).
                             ((((SETSPEC :form->bool->form->bool)
                                (v :form))
                               ((((IN) :form->(form->bool)->bool)
                                 (l :form)) (B1 :form->bool)))
                              ((~~ :form->form) (l :form))))))))))
                      (((?) :((num->term)->bool)->bool)
                       (\(k :num->term).
                        (((!) :(form->bool)->bool)
                         (\(p :form).
                          ((((==>) :bool->bool->bool)
                            ((qfree :form->bool) (p :form)))
                           ((((=) :form->form->bool)
                             (((formsubst :(num->term)->form->form)
                               (j' :num->term)) (p :form)))
                            (((formsubst :(num->term)->form->form)
                              (k :num->term))
                             (((formsubst :(num->term)->form->form)
                               (j :num->term)) (p :form))))))))))))))
                 ((((instance_of) :(form->bool)->(form->bool)->bool)
                   (C' :form->bool))
                  (((IMAGE :(form->form)->(form->bool)->form->bool)
                    ((formsubst :(num->term)->form->form)
                     (j :num->term)))
                   ((((UNION) :(form->bool)->(form->bool)->form->bool)
                     ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                       (A :form->bool)) (A1 :form->bool)))
                    ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                      (B :form->bool)) (B1 :form->bool)))))) [139]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,114;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ISMGU]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,139;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "j:num->term")),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,112,111,110,109,113;
            (A1:form->bool) SUBSET (A:form->bool) /\
            (B1:form->bool) SUBSET (B:form->bool) /\
            ~((A1:form->bool) = {}) /\
            ~((B1:form->bool) = {})
            ==> (!(j:num->term).
                     (ismgu:(form->bool)->(num->term)->bool)
                     ((A1:form->bool) UNION
                      {(~~ :form->form) (l:form) | (l:form) IN
                                                   (B1:form->bool)})
                     (j:num->term)
                     ==> (C':form->bool) instance_of
                         (IMAGE:(form->form)->(form->bool)->form->bool)
                         ((formsubst:(num->term)->form->form)
                         (j:num->term))
                         ((A:form->bool) DIFF (A1:form->bool) UNION
                          (B:form->bool) DIFF (B1:form->bool))) [140]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,108;
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (A1 :form->bool)) (A :form->bool)))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(form->bool)->(form->bool)->bool)
                 (B1 :form->bool)) (B :form->bool)))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :(form->bool)->(form->bool)->bool)
                   (A1 :form->bool)) (EMPTY :form->bool))))
               ((((/\) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :(form->bool)->(form->bool)->bool)
                    (B1 :form->bool)) (EMPTY :form->bool))))
                ((((/\) :bool->bool->bool)
                  (((?) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((Unifies :(num->term)->(form->bool)->bool)
                      (i :num->term))
                     ((((UNION) :(form->bool)->(form->bool)->form->bool)
                       (A1 :form->bool))
                      ((GSPEC :(form->bool)->form->bool)
                       (\(v :form).
                        (((?) :(form->bool)->bool)
                         (\(l :form).
                          ((((SETSPEC :form->bool->form->bool)
                             (v :form))
                            ((((IN) :form->(form->bool)->bool)
                              (l :form)) (B1 :form->bool)))
                           ((~~ :form->form) (l :form))))))))))))
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(form->bool)->(form->bool)->bool)
                       (A1 :form->bool)) (A :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(form->bool)->(form->bool)->bool)
                        (B1 :form->bool)) (B :form->bool)))
                     ((((/\) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :(form->bool)->(form->bool)->bool)
                          (A1 :form->bool)) (EMPTY :form->bool))))
                      (((~) :bool->bool)
                       ((((=) :(form->bool)->(form->bool)->bool)
                         (B1 :form->bool)) (EMPTY :form->bool)))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((==>) :bool->bool->bool)
                      (((ismgu :(form->bool)->(num->term)->bool)
                        ((((UNION) :(form->bool)->(form->bool)->form->bool)
                          (A1 :form->bool))
                         ((GSPEC :(form->bool)->form->bool)
                          (\(v :form).
                           (((?) :(form->bool)->bool)
                            (\(l :form).
                             ((((SETSPEC :form->bool->form->bool)
                                (v :form))
                               ((((IN) :form->(form->bool)->bool)
                                 (l :form)) (B1 :form->bool)))
                              ((~~ :form->form) (l :form)))))))))
                       (j :num->term)))
                     ((((instance_of) :(form->bool)->(form->bool)->bool)
                       (C' :form->bool))
                      (((IMAGE :(form->form)->(form->bool)->form->bool)
                        ((formsubst :(num->term)->form->form)
                         (j :num->term)))
                       ((((UNION) :(form->bool)->(form->bool)->form->bool)
                         ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                           (A :form->bool)) (A1 :form->bool)))
                        ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                          (B :form->bool)) (B1 :form->bool)))))))))))))) [141]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 6 (REPEAT CONJ_TAC),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,91,93,99,105,107,140;
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (A1 :form->bool)) (A :form->bool)))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(form->bool)->(form->bool)->bool)
                 (B1 :form->bool)) (B :form->bool)))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :(form->bool)->(form->bool)->bool)
                   (A1 :form->bool)) (EMPTY :form->bool))))
               ((((/\) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :(form->bool)->(form->bool)->bool)
                    (B1 :form->bool)) (EMPTY :form->bool))))
                ((((/\) :bool->bool->bool)
                  (((?) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((Unifies :(num->term)->(form->bool)->bool)
                      (i :num->term))
                     ((((UNION) :(form->bool)->(form->bool)->form->bool)
                       (A1 :form->bool))
                      ((GSPEC :(form->bool)->form->bool)
                       (\(v :form).
                        (((?) :(form->bool)->bool)
                         (\(l :form).
                          ((((SETSPEC :form->bool->form->bool)
                             (v :form))
                            ((((IN) :form->(form->bool)->bool)
                              (l :form)) (B1 :form->bool)))
                           ((~~ :form->form) (l :form))))))))))))
                 (((!) :((num->term)->bool)->bool)
                  (\(j :num->term).
                   ((((==>) :bool->bool->bool)
                     (((ismgu :(form->bool)->(num->term)->bool)
                       ((((UNION) :(form->bool)->(form->bool)->form->bool)
                         (A1 :form->bool))
                        ((GSPEC :(form->bool)->form->bool)
                         (\(v :form).
                          (((?) :(form->bool)->bool)
                           (\(l :form).
                            ((((SETSPEC :form->bool->form->bool)
                               (v :form))
                              ((((IN) :form->(form->bool)->bool)
                                (l :form)) (B1 :form->bool)))
                             ((~~ :form->form) (l :form)))))))))
                      (j :num->term)))
                    ((((instance_of) :(form->bool)->(form->bool)->bool)
                      (C' :form->bool))
                     (((IMAGE :(form->form)->(form->bool)->form->bool)
                       ((formsubst :(num->term)->form->form)
                        (j :num->term)))
                      ((((UNION) :(form->bool)->(form->bool)->form->bool)
                        ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                          (A :form->bool)) (A1 :form->bool)))
                       ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                         (B :form->bool)) (B1 :form->bool))))))))))))) [142]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "a /\\ b /\\ c /\\ d /\\ e /\\\n                     (a /\\ b /\\ c /\\ d ==> f)\n                     ==> a /\\ b /\\ c /\\ d /\\ e /\\ f"))),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,141;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),12,11,10,9,8,7,6,5,4,3,54,53,56,58,89,142;
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(form->bool)->(form->bool)->bool)
              (A1 :form->bool)) (A :form->bool)))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               (B1 :form->bool)) (B :form->bool)))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :(form->bool)->(form->bool)->bool)
                 (A1 :form->bool)) (EMPTY :form->bool))))
             ((((/\) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :(form->bool)->(form->bool)->bool)
                  (B1 :form->bool)) (EMPTY :form->bool))))
              ((((/\) :bool->bool->bool)
                (((?) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((Unifies :(num->term)->(form->bool)->bool)
                    (i :num->term))
                   ((((UNION) :(form->bool)->(form->bool)->form->bool)
                     (A1 :form->bool))
                    ((GSPEC :(form->bool)->form->bool)
                     (\(v :form).
                      (((?) :(form->bool)->bool)
                       (\(l :form).
                        ((((SETSPEC :form->bool->form->bool) (v :form))
                          ((((IN) :form->(form->bool)->bool) (l :form))
                           (B1 :form->bool)))
                         ((~~ :form->form) (l :form))))))))))))
               (((!) :((num->term)->bool)->bool)
                (\(j :num->term).
                 ((((==>) :bool->bool->bool)
                   (((ismgu :(form->bool)->(num->term)->bool)
                     ((((UNION) :(form->bool)->(form->bool)->form->bool)
                       (A1 :form->bool))
                      ((GSPEC :(form->bool)->form->bool)
                       (\(v :form).
                        (((?) :(form->bool)->bool)
                         (\(l :form).
                          ((((SETSPEC :form->bool->form->bool)
                             (v :form))
                            ((((IN) :form->(form->bool)->bool)
                              (l :form)) (B1 :form->bool)))
                           ((~~ :form->form) (l :form)))))))))
                    (j :num->term)))
                  ((((instance_of) :(form->bool)->(form->bool)->bool)
                    (C' :form->bool))
                   (((IMAGE :(form->form)->(form->bool)->form->bool)
                     ((formsubst :(num->term)->form->form)
                      (j :num->term)))
                    ((((UNION) :(form->bool)->(form->bool)->form->bool)
                      ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                        (A :form->bool)) (A1 :form->bool)))
                     ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                       (B :form->bool)) (B1 :form->bool))))))))))))) [143]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "Unifies i (A1 UNION {~~l | l IN B1})") ASSUME_TAC),12,11,10,9,8,7,6,5,4,3,54,53,56,58,87,88;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "A1:form->bool"; parse_term "B1:form->bool"]),12,11,10,9,8,7,6,5,4,3,54,53,56,58,143;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "B1 = {r | r IN B /\\ (formsubst i r = ~~p)}")),12,11,10,9,8,7,6,5,4,3,54,53,56,57;
      (((?) :((form->bool)->bool)->bool)
       (\(A1 :form->bool).
        (((?) :((form->bool)->bool)->bool)
         (\(B1 :form->bool).
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(form->bool)->(form->bool)->bool)
              (A1 :form->bool)) (A :form->bool)))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               (B1 :form->bool)) (B :form->bool)))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :(form->bool)->(form->bool)->bool)
                 (A1 :form->bool)) (EMPTY :form->bool))))
             ((((/\) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :(form->bool)->(form->bool)->bool)
                  (B1 :form->bool)) (EMPTY :form->bool))))
              ((((/\) :bool->bool->bool)
                (((?) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((Unifies :(num->term)->(form->bool)->bool)
                    (i :num->term))
                   ((((UNION) :(form->bool)->(form->bool)->form->bool)
                     (A1 :form->bool))
                    ((GSPEC :(form->bool)->form->bool)
                     (\(v :form).
                      (((?) :(form->bool)->bool)
                       (\(l :form).
                        ((((SETSPEC :form->bool->form->bool) (v :form))
                          ((((IN) :form->(form->bool)->bool) (l :form))
                           (B1 :form->bool)))
                         ((~~ :form->form) (l :form))))))))))))
               (((!) :((num->term)->bool)->bool)
                (\(j :num->term).
                 ((((==>) :bool->bool->bool)
                   (((ismgu :(form->bool)->(num->term)->bool)
                     ((((UNION) :(form->bool)->(form->bool)->form->bool)
                       (A1 :form->bool))
                      ((GSPEC :(form->bool)->form->bool)
                       (\(v :form).
                        (((?) :(form->bool)->bool)
                         (\(l :form).
                          ((((SETSPEC :form->bool->form->bool)
                             (v :form))
                            ((((IN) :form->(form->bool)->bool)
                              (l :form)) (B1 :form->bool)))
                           ((~~ :form->form) (l :form)))))))))
                    (j :num->term)))
                  ((((instance_of) :(form->bool)->(form->bool)->bool)
                    (C' :form->bool))
                   (((IMAGE :(form->form)->(form->bool)->form->bool)
                     ((formsubst :(num->term)->form->form)
                      (j :num->term)))
                    ((((UNION) :(form->bool)->(form->bool)->form->bool)
                      ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                        (A :form->bool)) (A1 :form->bool)))
                     ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                       (B :form->bool)) (B1 :form->bool))))))))))))))))) [144]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "A1 = {q | q IN A /\\ (formsubst i q = p)}")),12,11,10,9,8,7,6,5,4,3,54,53,55;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),12,11,10,9,8,7,6,5,4,3,54,53,144;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?i. (A' = IMAGE (formsubst i) A) /\\\n                    (B' = IMAGE (formsubst i) B)")
  (X_CHOOSE_THEN (parse_term "i:num->term") ((o) STRIP_ASSUME_TAC GSYM))),12,11,10,9,8,7,6,5,4,3,51,52;
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :((form->bool)->bool)->bool)
     (\(B :form->bool).
      (((!) :((form->bool)->bool)->bool)
       (\(A' :form->bool).
        (((!) :((form->bool)->bool)->bool)
         (\(B' :form->bool).
          (((!) :((form->bool)->bool)->bool)
           (\(C' :form->bool).
            (((!) :(form->bool)->bool)
             (\(p :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((FINITE :(form->bool)->bool) (A :form->bool)))
                   (((!) :(form->bool)->bool)
                    (\(p :form).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (A :form->bool)))
                      ((literal :form->bool) (p :form)))))))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((FINITE :(form->bool)->bool) (B :form->bool)))
                    (((!) :(form->bool)->bool)
                     (\(p :form).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (B :form->bool)))
                       ((literal :form->bool) (p :form)))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :(num->bool)->(num->bool)->bool)
                      ((((INTER) :(num->bool)->(num->bool)->num->bool)
                        ((FVS :(form->bool)->num->bool)
                         (A :form->bool)))
                       ((FVS :(form->bool)->num->bool) (B :form->bool))))
                     (EMPTY :num->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((instance_of) :(form->bool)->(form->bool)->bool)
                       (A' :form->bool)) (A :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((instance_of) :(form->bool)->(form->bool)->bool)
                        (B' :form->bool)) (B :form->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (A' :form->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :form->(form->bool)->bool)
                          ((~~ :form->form) (p :form)))
                         (B' :form->bool)))
                       ((((=) :(form->bool)->(form->bool)->bool)
                         (C' :form->bool))
                        ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                           (p :form)) (A' :form->bool))
                         (B' :form->bool)))))))))))
               (((?) :((form->bool)->bool)->bool)
                (\(A1 :form->bool).
                 (((?) :((form->bool)->bool)->bool)
                  (\(B1 :form->bool).
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(form->bool)->(form->bool)->bool)
                       (A1 :form->bool)) (A :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(form->bool)->(form->bool)->bool)
                        (B1 :form->bool)) (B :form->bool)))
                     ((((/\) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :(form->bool)->(form->bool)->bool)
                          (A1 :form->bool)) (EMPTY :form->bool))))
                      ((((/\) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :(form->bool)->(form->bool)->bool)
                           (B1 :form->bool)) (EMPTY :form->bool))))
                       ((((/\) :bool->bool->bool)
                         (((?) :((num->term)->bool)->bool)
                          (\(i :num->term).
                           (((Unifies :(num->term)->(form->bool)->bool)
                             (i :num->term))
                            ((((UNION) :(form->bool)->(form->bool)->form->bool)
                              (A1 :form->bool))
                             ((GSPEC :(form->bool)->form->bool)
                              (\(v :form).
                               (((?) :(form->bool)->bool)
                                (\(l :form).
                                 ((((SETSPEC :form->bool->form->bool)
                                    (v :form))
                                   ((((IN) :form->(form->bool)->bool)
                                     (l :form)) (B1 :form->bool)))
                                  ((~~ :form->form) (l :form))))))))))))
                        (((!) :((num->term)->bool)->bool)
                         (\(j :num->term).
                          ((((==>) :bool->bool->bool)
                            (((ismgu :(form->bool)->(num->term)->bool)
                              ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                (A1 :form->bool))
                               ((GSPEC :(form->bool)->form->bool)
                                (\(v :form).
                                 (((?) :(form->bool)->bool)
                                  (\(l :form).
                                   ((((SETSPEC :form->bool->form->bool)
                                      (v :form))
                                     ((((IN) :form->(form->bool)->bool)
                                       (l :form)) (B1 :form->bool)))
                                    ((~~ :form->form) (l :form)))))))))
                             (j :num->term)))
                           ((((instance_of) :(form->bool)->(form->bool)->bool)
                             (C' :form->bool))
                            (((IMAGE :(form->form)->(form->bool)->form->bool)
                              ((formsubst :(num->term)->form->form)
                               (j :num->term)))
                             ((((UNION) :(form->bool)->(form->bool)->form->bool)
                               ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                 (A :form->bool)) (A1 :form->bool)))
                              ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                (B :form->bool)) (B1 :form->bool)))))))))))))))))))))))))))))) [145]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [clause]),145;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Method for renaming away (we rely on nothing but the basic property).     *)
(* ------------------------------------------------------------------------- *)

let FVS_CLAUSE_FINITE = Miz3_inline.prove
 (`!cl. clause(cl) ==> FINITE(FVS cl)`,
  ("@binding:Logic/resolution.ml:574:4:FVS_CLAUSE_FINITE:0", {miz|!(cl:form->bool).
    (clause:(form->bool)->bool) (cl:form->bool)
    ==> (FINITE:(num->bool)->bool)
        ((FVS:(form->bool)->num->bool) (cl:form->bool)) [1]
proof
  !(cl:form->bool).
      (!(p:form).
           (p:form) IN (cl:form->bool)
           ==> (literal:form->bool) (p:form))
      ==> (FINITE:(form->bool)->bool) (cl:form->bool)
      ==> (FINITE:(num->bool)->bool)
          ((UNIONS:((num->bool)->bool)->num->bool)
          {(FV:form->num->bool) (p:form) | (p:form) IN (cl:form->bool)}) [2]
  proof
    let cl be form->bool;
    assume !(p:form).
               (p:form) IN (cl:form->bool)
               ==> (literal:form->bool) (p:form) [3];
    assume (FINITE:(form->bool)->bool) (cl:form->bool) [4];
    (FINITE:((num->bool)->bool)->bool)
    ((IMAGE:(form->num->bool)->(form->bool)->(num->bool)->bool)
     (FV:form->num->bool)
    (cl:form->bool)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [FINITE_IMAGE]),4,3;
    !(x:num->bool).
        (?(x':form).
             (!(x'':num).
                  ((x'':num) IN (x:num->bool)) =
                  ((x'':num) IN (FV:form->num->bool) (x':form))) /\
             (x':form) IN (cl:form->bool)) =
        (?(p:form).
             (p:form) IN (cl:form->bool) /\
             (!(x':num).
                  ((x':num) IN (x:num->bool)) =
                  ((x':num) IN (FV:form->num->bool) (p:form)))) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,3;
    (IMAGE:(form->num->bool)->(form->bool)->(num->bool)->bool)
    (FV:form->num->bool)
    (cl:form->bool) =
    {(FV:form->num->bool) (p:form) | (p:form) IN (cl:form->bool)} [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM]),4,3,6;
    (FINITE:((num->bool)->bool)->bool)
    ((IMAGE:(form->num->bool)->(form->bool)->(num->bool)->bool)
     (FV:form->num->bool)
    (cl:form->bool)) =
    (FINITE:((num->bool)->bool)->bool)
    {(FV:form->num->bool) (p:form) | (p:form) IN (cl:form->bool)} [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),4,3,7;
    (FINITE:((num->bool)->bool)->bool)
    ((IMAGE:(form->num->bool)->(form->bool)->(num->bool)->bool)
     (FV:form->num->bool)
    (cl:form->bool))
    ==> (FINITE:((num->bool)->bool)->bool)
        {(FV:form->num->bool) (p:form) | (p:form) IN (cl:form->bool)} [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_IMP),4,3,8;
    (FINITE:((num->bool)->bool)->bool)
    {(FV:form->num->bool) (p:form) | (p:form) IN (cl:form->bool)} [10]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE (IMAGE FV cl)") MP_TAC),4,3,5,9;
    !(t:num->bool).
        (t:num->bool) IN
        {(FV:form->num->bool) (p:form) | (p:form) IN (cl:form->bool)}
        ==> (FINITE:(num->bool)->bool) (t:num->bool) [11]
      by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM; FV_FINITE]),4,3;
    ((((/\) :bool->bool->bool)
    ((FINITE :((num->bool)->bool)->bool)
     ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
      (\(v :num->bool).
       (((?) :(form->bool)->bool)
        (\(p :form).
         ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
            (v :num->bool))
           ((((IN) :form->(form->bool)->bool) (p :form))
            (cl :form->bool))) ((FV :form->num->bool) (p :form)))))))))
    (((!) :((num->bool)->bool)->bool)
    (\(t :num->bool).
     ((((==>) :bool->bool->bool)
       ((((IN) :(num->bool)->((num->bool)->bool)->bool) (t :num->bool))
        ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
         (\(v :num->bool).
          (((?) :(form->bool)->bool)
           (\(p :form).
            ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
               (v :num->bool))
              ((((IN) :form->(form->bool)->bool) (p :form))
               (cl :form->bool))) ((FV :form->num->bool) (p :form)))))))))
      ((FINITE :(num->bool)->bool) (t :num->bool)))))) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,10,11;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (MATCH_MP (TAUT (parse_term "(a ==> (b <=> c)) ==> a /\\ c ==> b"))
     (SPEC_ALL FINITE_FINITE_UNIONS))),4,3,12;
  !(cl:form->bool).
      (FINITE:(form->bool)->bool) (cl:form->bool) /\
      (!(p:form).
           (p:form) IN (cl:form->bool)
           ==> (literal:form->bool) (p:form))
      ==> (FINITE:(num->bool)->bool)
          ((UNIONS:((num->bool)->bool)->num->bool)
          {(FV:form->num->bool) (p:form) | (p:form) IN (cl:form->bool)}) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [clause; FVS]),13;
|miz}));;

let RENAME_AWAY = Miz3_inline.prove
 (`!cl s. FINITE(s) /\ clause(cl)
          ==> ?i. renaming(i) /\ (FVS(IMAGE (formsubst i) cl) INTER s = {})`,
  ("@binding:Logic/resolution.ml:587:4:RENAME_AWAY:0", {miz|!(cl:form->bool) (s:num->bool).
    (FINITE:(num->bool)->bool) (s:num->bool) /\
    (clause:(form->bool)->bool) (cl:form->bool)
    ==> (?(i:num->term).
             (renaming:(num->term)->bool) (i:num->term) /\
             (FVS:(form->bool)->num->bool)
             ((IMAGE:(form->form)->(form->bool)->form->bool)
              ((formsubst:(num->term)->form->form) (i:num->term))
             (cl:form->bool)) INTER
             (s:num->bool) =
             {}) [1]
proof
  !(cl:form->bool) (s:num->bool).
      (clause:(form->bool)->bool) (cl:form->bool)
      ==> (FINITE:(num->bool)->bool) (s:num->bool)
      ==> (?(i:num->term).
               (renaming:(num->term)->bool) (i:num->term) /\
               (FVS:(form->bool)->num->bool)
               ((IMAGE:(form->form)->(form->bool)->form->bool)
                ((formsubst:(num->term)->form->form) (i:num->term))
               (cl:form->bool)) INTER
               (s:num->bool) =
               {}) [2]
  proof
    let cl be form->bool;
    let s be num->bool;
    assume (clause:(form->bool)->bool) (cl:form->bool) [3];
    assume (FINITE:(num->bool)->bool) (s:num->bool) [4];
    (FINITE:(num->bool)->bool)
    ((s:num->bool) UNION (FVS:(form->bool)->num->bool) (cl:form->bool)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [FINITE_UNION; FVS_CLAUSE_FINITE]),4,3;
    !(x:num) (s:num->bool).
        (?(n:num).
             !(x:num). (x:num) IN (s:num->bool) ==> (x:num) < (n:num))
        ==> (?(n:num).
                 !(x':num).
                     (x':num) = (x:num) \/ (x':num) IN (s:num->bool)
                     ==> (x':num) < (n:num)) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC
  [ARITH_RULE (parse_term "(x < a ==> x < a + b + 1) /\\ b < a + b + 1")]),4,3;
    !(x:num) (s:num->bool).
        (?(n:num).
             !(x:num). (x:num) IN (s:num->bool) ==> (x:num) < (n:num))
        ==> (?(n:num).
                 !(x':num).
                     (x':num) IN (x:num) INSERT (s:num->bool)
                     ==> (x':num) < (n:num)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_INSERT]),4,3,6;
    (?(n:num). !(x:num). (x:num) IN {} ==> (x:num) < (n:num)) /\
    (!(x:num) (s:num->bool).
         (?(n:num).
              !(x:num). (x:num) IN (s:num->bool) ==> (x:num) < (n:num))
         ==> (?(n:num).
                  !(x':num).
                      (x':num) IN (x:num) INSERT (s:num->bool)
                      ==> (x':num) < (n:num))) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_IN_EMPTY]),4,3,7;
    !(s:num->bool).
        (FINITE:(num->bool)->bool) (s:num->bool)
        ==> (?(n:num).
                 !(x:num).
                     (x:num) IN (s:num->bool) ==> (x:num) < (n:num)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_INDUCT),4,3,8;
    (FINITE:(num->bool)->bool)
    ((s:num->bool) UNION (FVS:(form->bool)->num->bool) (cl:form->bool))
    ==> (?(n:num).
             !(x:num).
                 (x:num) IN
                 (s:num->bool) UNION
                 (FVS:(form->bool)->num->bool) (cl:form->bool)
                 ==> (x:num) < (n:num)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "s UNION FVS(cl)"), (parse_term "s:num->bool"))),4,3,9;
    ?(n:num).
        !(x:num).
            (x:num) IN
            (s:num->bool) UNION
            (FVS:(form->bool)->num->bool) (cl:form->bool)
            ==> (x:num) < (n:num) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(s UNION FVS(cl))") MP_TAC),4,3,5,10;
    ?(n:num).
        !(x:num).
            (x:num) IN (s:num->bool) \/
            (x:num) IN (FVS:(form->bool)->num->bool) (cl:form->bool)
            ==> (x:num) < (n:num) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM IN_UNION]),4,3,11;
    !(N:num).
        (!(x:num).
             (x:num) IN (s:num->bool) \/
             (x:num) IN (FVS:(form->bool)->num->bool) (cl:form->bool)
             ==> (x:num) < (N:num))
        ==> (?(i:num->term).
                 (renaming:(num->term)->bool) (i:num->term) /\
                 (FVS:(form->bool)->num->bool)
                 ((IMAGE:(form->form)->(form->bool)->form->bool)
                  ((formsubst:(num->term)->form->form) (i:num->term))
                 (cl:form->bool)) INTER
                 (s:num->bool) =
                 {}) [13]
    proof
      let N be num;
      assume !(x:num).
                 (x:num) IN (s:num->bool) \/
                 (x:num) IN
                 (FVS:(form->bool)->num->bool) (cl:form->bool)
                 ==> (x:num) < (N:num) [14];
      !(x:term).
          (termsubst:(num->term)->term->term)
          ((termsubst:(num->term)->term->term)
           (\(x:num).
                if (x:num) < (N:num)
                then (V:num->term) ((x:num) + (N:num))
                else if (x:num) < 2 * (N:num)
                     then (V:num->term) ((x:num) - (N:num))
                     else (V:num->term) (x:num)) o
           (\(x:num).
                if (x:num) < (N:num)
                then (V:num->term) ((x:num) + (N:num))
                else if (x:num) < 2 * (N:num)
                     then (V:num->term) ((x:num) - (N:num))
                     else (V:num->term) (x:num)))
          (x:term) =
          (x:term) [15]
      proof
        let x be term;
        !(x':num).
            (x':num) IN (FVT:term->num->bool) (x:term)
            ==> ((termsubst:(num->term)->term->term)
                 (\(x:num).
                      if (x:num) < (N:num)
                      then (V:num->term) ((x:num) + (N:num))
                      else if (x:num) < 2 * (N:num)
                           then (V:num->term) ((x:num) - (N:num))
                           else (V:num->term) (x:num)) o
                 (\(x:num).
                      if (x:num) < (N:num)
                      then (V:num->term) ((x:num) + (N:num))
                      else if (x:num) < 2 * (N:num)
                           then (V:num->term) ((x:num) - (N:num))
                           else (V:num->term) (x:num)))
                (x':num) =
                (V:num->term) (x':num) [16]
        proof
          let x' be num;
          (x':num) IN (FVT:term->num->bool) (x:term)
          ==> ((termsubst:(num->term)->term->term)
               (\(x:num).
                    if (x:num) < (N:num)
                    then (V:num->term) ((x:num) + (N:num))
                    else if (x:num) < 2 * (N:num)
                         then (V:num->term) ((x:num) - (N:num))
                         else (V:num->term) (x:num)) o
               (\(x:num).
                    if (x:num) < (N:num)
                    then (V:num->term) ((x:num) + (N:num))
                    else if (x:num) < 2 * (N:num)
                         then (V:num->term) ((x:num) - (N:num))
                         else (V:num->term) (x:num)))
              (x':num) =
              (V:num->term) (x':num) [17]
          proof
            assume (x':num) IN (FVT:term->num->bool) (x:term) [18];
            (x':num) + (N:num) < (N:num)
            ==> (x':num) < (N:num)
            ==> (V:num->term) (((x':num) + (N:num)) + (N:num)) =
                (V:num->term) (x':num) [19]
            proof
              assume (x':num) + (N:num) < (N:num) [20];
              assume (x':num) < (N:num) [21];
              (x':num) + (N:num) < (N:num) /\ (x':num) < (N:num)
              ==> ((x':num) + (N:num)) + (N:num) = (x':num) [22]
                from ARITH_TAC;
              ((x':num) + (N:num)) + (N:num) = (x':num) [23]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),21,20,22;
              (V:num->term) (((x':num) + (N:num)) + (N:num)) =
              (V:num->term) (x':num) [24]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),21,20,23;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [ADD_SUB]))),21,20,24;
            (x':num) + (N:num) < 2 * (N:num)
            ==> ~((x':num) + (N:num) < (N:num))
            ==> (x':num) < (N:num)
            ==> (V:num->term) (((x':num) + (N:num)) - (N:num)) =
                (V:num->term) (x':num) [25]
            proof
              assume (x':num) + (N:num) < 2 * (N:num) [26];
              assume ~((x':num) + (N:num) < (N:num)) [27];
              assume (x':num) < (N:num) [28];
              (x':num) + (N:num) < 2 * (N:num) /\
              ~((x':num) + (N:num) < (N:num)) /\
              (x':num) < (N:num)
              ==> ((x':num) + (N:num)) - (N:num) = (x':num) [29]
                from ARITH_TAC;
              ((x':num) + (N:num)) - (N:num) = (x':num) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),28,27,26,29;
              (V:num->term) (((x':num) + (N:num)) - (N:num)) =
              (V:num->term) (x':num) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),28,27,26,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [ADD_SUB]))),28,27,26,31;
            ~((x':num) + (N:num) < 2 * (N:num))
            ==> ~((x':num) + (N:num) < (N:num))
            ==> (x':num) < (N:num)
            ==> (V:num->term) ((x':num) + (N:num)) =
                (V:num->term) (x':num) [32]
            proof
              assume ~((x':num) + (N:num) < 2 * (N:num)) [33];
              assume ~((x':num) + (N:num) < (N:num)) [34];
              assume (x':num) < (N:num) [35];
              ~((x':num) + (N:num) < 2 * (N:num)) /\
              ~((x':num) + (N:num) < (N:num)) /\
              (x':num) < (N:num)
              ==> (x':num) + (N:num) = (x':num) [36] from ARITH_TAC;
              (x':num) + (N:num) = (x':num) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),35,34,33,36;
              (V:num->term) ((x':num) + (N:num)) =
              (V:num->term) (x':num) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),35,34,33,37;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [ADD_SUB]))),35,34,33,38;
            (x':num) - (N:num) < (N:num)
            ==> (x':num) < 2 * (N:num)
            ==> ~((x':num) < (N:num))
            ==> (V:num->term) ((x':num) - (N:num) + (N:num)) =
                (V:num->term) (x':num) [39]
            proof
              assume (x':num) - (N:num) < (N:num) [40];
              assume (x':num) < 2 * (N:num) [41];
              assume ~((x':num) < (N:num)) [42];
              (x':num) - (N:num) < (N:num) /\
              (x':num) < 2 * (N:num) /\
              ~((x':num) < (N:num))
              ==> (x':num) - (N:num) + (N:num) = (x':num) [43]
                from ARITH_TAC;
              (x':num) - (N:num) + (N:num) = (x':num) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),42,41,40,43;
              (V:num->term) ((x':num) - (N:num) + (N:num)) =
              (V:num->term) (x':num) [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),42,41,40,44;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [ADD_SUB]))),42,41,40,45;
            (x':num) - (N:num) < 2 * (N:num)
            ==> ~((x':num) - (N:num) < (N:num))
            ==> (x':num) < 2 * (N:num)
            ==> ~((x':num) < (N:num))
            ==> (V:num->term) ((x':num) - (N:num) - (N:num)) =
                (V:num->term) (x':num) [46]
            proof
              assume (x':num) - (N:num) < 2 * (N:num) [47];
              assume ~((x':num) - (N:num) < (N:num)) [48];
              assume (x':num) < 2 * (N:num) [49];
              assume ~((x':num) < (N:num)) [50];
              (x':num) - (N:num) < 2 * (N:num) /\
              ~((x':num) - (N:num) < (N:num)) /\
              (x':num) < 2 * (N:num) /\
              ~((x':num) < (N:num))
              ==> (x':num) - (N:num) - (N:num) = (x':num) [51]
                from ARITH_TAC;
              (x':num) - (N:num) - (N:num) = (x':num) [52]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),50,49,48,47,51;
              (V:num->term) ((x':num) - (N:num) - (N:num)) =
              (V:num->term) (x':num) [53]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),50,49,48,47,52;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [ADD_SUB]))),50,49,48,47,53;
            ~((x':num) - (N:num) < 2 * (N:num))
            ==> ~((x':num) - (N:num) < (N:num))
            ==> (x':num) < 2 * (N:num)
            ==> ~((x':num) < (N:num))
            ==> (V:num->term) ((x':num) - (N:num)) =
                (V:num->term) (x':num) [54]
            proof
              assume ~((x':num) - (N:num) < 2 * (N:num)) [55];
              assume ~((x':num) - (N:num) < (N:num)) [56];
              assume (x':num) < 2 * (N:num) [57];
              assume ~((x':num) < (N:num)) [58];
              ~((x':num) - (N:num) < 2 * (N:num)) /\
              ~((x':num) - (N:num) < (N:num)) /\
              (x':num) < 2 * (N:num) /\
              ~((x':num) < (N:num))
              ==> (x':num) - (N:num) = (x':num) [59] from ARITH_TAC;
              (x':num) - (N:num) = (x':num) [60]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),58,57,56,55,59;
              (V:num->term) ((x':num) - (N:num)) =
              (V:num->term) (x':num) [61]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),58,57,56,55,60;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [ADD_SUB]))),58,57,56,55,61;
            (x':num) < (N:num)
            ==> ~((x':num) < 2 * (N:num))
            ==> ~((x':num) < (N:num))
            ==> (V:num->term) ((x':num) + (N:num)) =
                (V:num->term) (x':num) [62]
            proof
              assume (x':num) < (N:num) [63];
              assume ~((x':num) < 2 * (N:num)) [64];
              assume ~((x':num) < (N:num)) [65];
              (x':num) < (N:num) /\
              ~((x':num) < 2 * (N:num)) /\
              ~((x':num) < (N:num))
              ==> (x':num) + (N:num) = (x':num) [66] from ARITH_TAC;
              (x':num) + (N:num) = (x':num) [67]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),65,64,63,66;
              (V:num->term) ((x':num) + (N:num)) =
              (V:num->term) (x':num) [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),65,64,63,67;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [ADD_SUB]))),65,64,63,68;
            (x':num) < 2 * (N:num)
            ==> ~((x':num) < (N:num))
            ==> ~((x':num) < 2 * (N:num))
            ==> ~((x':num) < (N:num))
            ==> (V:num->term) ((x':num) - (N:num)) =
                (V:num->term) (x':num) [69]
            proof
              assume (x':num) < 2 * (N:num) [70];
              assume ~((x':num) < (N:num)) [71];
              assume ~((x':num) < 2 * (N:num)) [72];
              assume ~((x':num) < (N:num)) [73];
              (x':num) < 2 * (N:num) /\
              ~((x':num) < (N:num)) /\
              ~((x':num) < 2 * (N:num)) /\
              ~((x':num) < (N:num))
              ==> (x':num) - (N:num) = (x':num) [74] from ARITH_TAC;
              (x':num) - (N:num) = (x':num) [75]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),73,72,73,70,74;
              (V:num->term) ((x':num) - (N:num)) =
              (V:num->term) (x':num) [76]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),73,72,73,70,75;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [ADD_SUB]))),73,72,73,70,76;
            (termsubst:(num->term)->term->term)
            (\(x:num).
                 if (x:num) < (N:num)
                 then (V:num->term) ((x:num) + (N:num))
                 else if (x:num) < 2 * (N:num)
                      then (V:num->term) ((x:num) - (N:num))
                      else (V:num->term) (x:num))
            (if (x':num) < (N:num)
             then (V:num->term) ((x':num) + (N:num))
             else if (x':num) < 2 * (N:num)
                  then (V:num->term) ((x':num) - (N:num))
                  else (V:num->term) (x':num)) =
            (V:num->term) (x':num) [77]
              by MIZ3_HOL_BRANCHES [] 8 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC [termsubst]))),19,25,32,39,46,54,62,69;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [termsubst; o_THM]),4,3,14,18,77;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,3,14,17;
        !(x':num).
            (x':num) IN (FVT:term->num->bool) (x:term)
            ==> ((termsubst:(num->term)->term->term)
                 (\(x:num).
                      if (x:num) < (N:num)
                      then (V:num->term) ((x:num) + (N:num))
                      else if (x:num) < 2 * (N:num)
                           then (V:num->term) ((x:num) - (N:num))
                           else (V:num->term) (x:num)) o
                 (\(x:num).
                      if (x:num) < (N:num)
                      then (V:num->term) ((x:num) + (N:num))
                      else if (x:num) < 2 * (N:num)
                           then (V:num->term) ((x:num) - (N:num))
                           else (V:num->term) (x:num)))
                (x':num) =
                (V:num->term) (x':num) [78]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_TAC),4,3,14,16;
        (termsubst:(num->term)->term->term)
        ((termsubst:(num->term)->term->term)
         (\(x:num).
              if (x:num) < (N:num)
              then (V:num->term) ((x:num) + (N:num))
              else if (x:num) < 2 * (N:num)
                   then (V:num->term) ((x:num) - (N:num))
                   else (V:num->term) (x:num)) o
         (\(x:num).
              if (x:num) < (N:num)
              then (V:num->term) ((x:num) + (N:num))
              else if (x:num) < 2 * (N:num)
                   then (V:num->term) ((x:num) - (N:num))
                   else (V:num->term) (x:num)))
        (x:term) =
        (termsubst:(num->term)->term->term) (V:num->term) (x:term) [79]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TERMSUBST_VALUATION),4,3,14,78;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM TERMSUBST_TRIV]),4,3,14,79;
      !(x:term).
          (termsubst:(num->term)->term->term)
          (\(x:num).
               if (x:num) < (N:num)
               then (V:num->term) ((x:num) + (N:num))
               else if (x:num) < 2 * (N:num)
                    then (V:num->term) ((x:num) - (N:num))
                    else (V:num->term) (x:num))
          ((termsubst:(num->term)->term->term)
           (\(x:num).
                if (x:num) < (N:num)
                then (V:num->term) ((x:num) + (N:num))
                else if (x:num) < 2 * (N:num)
                     then (V:num->term) ((x:num) - (N:num))
                     else (V:num->term) (x:num))
          (x:term)) =
          (x:term) [80]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_TERMSUBST]),4,3,14,15;
      (termsubst:(num->term)->term->term)
      (\(x:num).
           if (x:num) < (N:num)
           then (V:num->term) ((x:num) + (N:num))
           else if (x:num) < 2 * (N:num)
                then (V:num->term) ((x:num) - (N:num))
                else (V:num->term) (x:num)) o
      (termsubst:(num->term)->term->term)
      (\(x:num).
           if (x:num) < (N:num)
           then (V:num->term) ((x:num) + (N:num))
           else if (x:num) < 2 * (N:num)
                then (V:num->term) ((x:num) - (N:num))
                else (V:num->term) (x:num)) =
      (I:term->term) [81]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM; I_DEF]),4,3,14,80;
      (termsubst:(num->term)->term->term)
      (\(x:num).
           if (x:num) < (N:num)
           then (V:num->term) ((x:num) + (N:num))
           else if (x:num) < 2 * (N:num)
                then (V:num->term) ((x:num) - (N:num))
                else (V:num->term) (x:num)) o
      (termsubst:(num->term)->term->term)
      (\(x:num).
           if (x:num) < (N:num)
           then (V:num->term) ((x:num) + (N:num))
           else if (x:num) < 2 * (N:num)
                then (V:num->term) ((x:num) - (N:num))
                else (V:num->term) (x:num)) =
      (I:term->term) /\
      (termsubst:(num->term)->term->term)
      (\(x:num).
           if (x:num) < (N:num)
           then (V:num->term) ((x:num) + (N:num))
           else if (x:num) < 2 * (N:num)
                then (V:num->term) ((x:num) - (N:num))
                else (V:num->term) (x:num)) o
      (termsubst:(num->term)->term->term)
      (\(x:num).
           if (x:num) < (N:num)
           then (V:num->term) ((x:num) + (N:num))
           else if (x:num) < 2 * (N:num)
                then (V:num->term) ((x:num) - (N:num))
                else (V:num->term) (x:num)) =
      (I:term->term) [82]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC []),4,3,14,81;
      ?(j:num->term).
          (termsubst:(num->term)->term->term) (j:num->term) o
          (termsubst:(num->term)->term->term)
          (\(x:num).
               if (x:num) < (N:num)
               then (V:num->term) ((x:num) + (N:num))
               else if (x:num) < 2 * (N:num)
                    then (V:num->term) ((x:num) - (N:num))
                    else (V:num->term) (x:num)) =
          (I:term->term) /\
          (termsubst:(num->term)->term->term)
          (\(x:num).
               if (x:num) < (N:num)
               then (V:num->term) ((x:num) + (N:num))
               else if (x:num) < 2 * (N:num)
                    then (V:num->term) ((x:num) - (N:num))
                    else (V:num->term) (x:num)) o
          (termsubst:(num->term)->term->term) (j:num->term) =
          (I:term->term) [83]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x. if x < N then V(x + N) else if x < 2 * N then V(x - N)\n                    else V(x)")),4,3,14,82;
      (renaming:(num->term)->bool)
      (\(x:num).
           if (x:num) < (N:num)
           then (V:num->term) ((x:num) + (N:num))
           else if (x:num) < 2 * (N:num)
                then (V:num->term) ((x:num) - (N:num))
                else (V:num->term) (x:num)) [84]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [renaming]),4,3,14,83;
      !(x:num->bool) (p:form) (x':form).
          ((p:form) =
           (formsubst:(num->term)->form->form)
           (\(x:num).
                if (x:num) < (N:num)
                then (V:num->term) ((x:num) + (N:num))
                else if (x:num) < 2 * (N:num)
                     then (V:num->term) ((x:num) - (N:num))
                     else (V:num->term) (x:num))
           (x':form) /\
           (x':form) IN (cl:form->bool)) /\
          (x:num->bool) = (FV:form->num->bool) (p:form)
          ==> (FV:form->num->bool)
              ((formsubst:(num->term)->form->form)
               (\(x:num).
                    if (x:num) < (N:num)
                    then (V:num->term) ((x:num) + (N:num))
                    else if (x:num) < 2 * (N:num)
                         then (V:num->term) ((x:num) - (N:num))
                         else (V:num->term) (x:num))
              (x':form)) INTER
              (s:num->bool) =
              {} [85]
      proof
        let x be num->bool;
        !(p:form) (x':form).
            ((p:form) =
             (formsubst:(num->term)->form->form)
             (\(x:num).
                  if (x:num) < (N:num)
                  then (V:num->term) ((x:num) + (N:num))
                  else if (x:num) < 2 * (N:num)
                       then (V:num->term) ((x:num) - (N:num))
                       else (V:num->term) (x:num))
             (x':form) /\
             (x':form) IN (cl:form->bool)) /\
            (x:num->bool) = (FV:form->num->bool) (p:form)
            ==> (FV:form->num->bool)
                ((formsubst:(num->term)->form->form)
                 (\(x:num).
                      if (x:num) < (N:num)
                      then (V:num->term) ((x:num) + (N:num))
                      else if (x:num) < 2 * (N:num)
                           then (V:num->term) ((x:num) - (N:num))
                           else (V:num->term) (x:num))
                (x':form)) INTER
                (s:num->bool) =
                {} [86]
        proof
          let p be form;
          !(r:form).
              ((p:form) =
               (formsubst:(num->term)->form->form)
               (\(x:num).
                    if (x:num) < (N:num)
                    then (V:num->term) ((x:num) + (N:num))
                    else if (x:num) < 2 * (N:num)
                         then (V:num->term) ((x:num) - (N:num))
                         else (V:num->term) (x:num))
               (r:form) /\
               (r:form) IN (cl:form->bool)) /\
              (x:num->bool) = (FV:form->num->bool) (p:form)
              ==> (FV:form->num->bool)
                  ((formsubst:(num->term)->form->form)
                   (\(x:num).
                        if (x:num) < (N:num)
                        then (V:num->term) ((x:num) + (N:num))
                        else if (x:num) < 2 * (N:num)
                             then (V:num->term) ((x:num) - (N:num))
                             else (V:num->term) (x:num))
                  (r:form)) INTER
                  (s:num->bool) =
                  {} [87]
          proof
            let r be form;
            (x:num->bool) = (FV:form->num->bool) (p:form)
            ==> (r:form) IN (cl:form->bool)
            ==> (p:form) =
                (formsubst:(num->term)->form->form)
                (\(x:num).
                     if (x:num) < (N:num)
                     then (V:num->term) ((x:num) + (N:num))
                     else if (x:num) < 2 * (N:num)
                          then (V:num->term) ((x:num) - (N:num))
                          else (V:num->term) (x:num))
                (r:form)
            ==> (FV:form->num->bool)
                ((formsubst:(num->term)->form->form)
                 (\(x:num).
                      if (x:num) < (N:num)
                      then (V:num->term) ((x:num) + (N:num))
                      else if (x:num) < 2 * (N:num)
                           then (V:num->term) ((x:num) - (N:num))
                           else (V:num->term) (x:num))
                (r:form)) INTER
                (s:num->bool) =
                {} [88]
            proof
              assume (x:num->bool) = (FV:form->num->bool) (p:form) [89];
              assume (r:form) IN (cl:form->bool) [90];
              assume (p:form) =
                     (formsubst:(num->term)->form->form)
                     (\(x:num).
                          if (x:num) < (N:num)
                          then (V:num->term) ((x:num) + (N:num))
                          else if (x:num) < 2 * (N:num)
                               then (V:num->term) ((x:num) - (N:num))
                               else (V:num->term) (x:num))
                     (r:form) [91];
              !(x':num).
                  (x':num) IN (FV:form->num->bool) (r:form)
                  ==> (x':num) < (N:num) [92]
              proof
                let x' be num;
                assume (x':num) IN (FV:form->num->bool) (r:form) [93];
                (x':num) IN (s:num->bool) \/
                (?(t:num->bool).
                     (?(p:form).
                          (p:form) IN (cl:form->bool) /\
                          (t:num->bool) = (FV:form->num->bool) (p:form)) /\
                     (x':num) IN (t:num->bool)) [94]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,14,91,90,89,93;
                (x':num) IN (s:num->bool) \/
                (x':num) IN
                (FVS:(form->bool)->num->bool) (cl:form->bool) [95]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FVS; IN_UNIONS; IN_ELIM_THM]),4,3,14,91,90,89,93,94;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,14,91,90,89,93,95;
              !(x:num).
                  (x:num) IN (FV:form->num->bool) (r:form)
                  ==> (x:num) < (N:num) [96]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,14,91,90,89,92;
              (!(x:num).
                   (x:num) IN (FV:form->num->bool) (r:form)
                   ==> (x:num) < (N:num))
              ==> (FV:form->num->bool)
                  ((formsubst:(num->term)->form->form)
                   (\(x:num).
                        if (x:num) < (N:num)
                        then (V:num->term) ((x:num) + (N:num))
                        else if (x:num) < 2 * (N:num)
                             then (V:num->term) ((x:num) - (N:num))
                             else (V:num->term) (x:num))
                  (r:form)) INTER
                  (s:num->bool) =
                  {} [97]
              proof
                assume !(x:num).
                           (x:num) IN (FV:form->num->bool) (r:form)
                           ==> (x:num) < (N:num) [98];
                !(x:num).
                    ~((x:num) IN
                      (FV:form->num->bool)
                      ((formsubst:(num->term)->form->form)
                       (\(x:num).
                            if (x:num) < (N:num)
                            then (V:num->term) ((x:num) + (N:num))
                            else if (x:num) < 2 * (N:num)
                                 then (V:num->term) ((x:num) - (N:num))
                                 else (V:num->term) (x:num))
                      (r:form)) /\
                      (x:num) IN (s:num->bool)) [99]
                proof
                  let x be num;
                  (x:num) IN (s:num->bool)
                  ==> (?(y:num).
                           (y:num) IN (FV:form->num->bool) (r:form) /\
                           (x:num) IN
                           (FVT:term->num->bool)
                           (if (y:num) < (N:num)
                            then (V:num->term) ((y:num) + (N:num))
                            else if (y:num) < 2 * (N:num)
                                 then (V:num->term) ((y:num) - (N:num))
                                 else (V:num->term) (y:num)))
                  ==> (F:bool) [100]
                  proof
                    assume (x:num) IN (s:num->bool) [101];
                    !(y:num).
                        (y:num) IN (FV:form->num->bool) (r:form) /\
                        (x:num) IN
                        (FVT:term->num->bool)
                        (if (y:num) < (N:num)
                         then (V:num->term) ((y:num) + (N:num))
                         else if (y:num) < 2 * (N:num)
                              then (V:num->term) ((y:num) - (N:num))
                              else (V:num->term) (y:num))
                        ==> (F:bool) [102]
                    proof
                      let y be num;
                      (y:num) < (N:num)
                      ==> ~((y:num) IN (FV:form->num->bool) (r:form) /\
                            (x:num) = (y:num) + (N:num)) [103]
                      proof
                        assume (y:num) < (N:num) [104];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "~(x + N < N)");
  ARITH_RULE (parse_term "y < 2 * N ==> y - N < N")]),4,3,14,91,90,89,98,101,104;
                      (y:num) < 2 * (N:num)
                      ==> ~((y:num) < (N:num))
                      ==> ~((y:num) IN (FV:form->num->bool) (r:form) /\
                            (x:num) = (y:num) - (N:num)) [105]
                      proof
                        assume (y:num) < 2 * (N:num) [106];
                        assume ~((y:num) < (N:num)) [107];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "~(x + N < N)");
  ARITH_RULE (parse_term "y < 2 * N ==> y - N < N")]),4,3,14,91,90,89,98,101,107,106;
                      ~((y:num) < 2 * (N:num))
                      ==> ~((y:num) < (N:num))
                      ==> ~((y:num) IN (FV:form->num->bool) (r:form) /\
                            (x:num) = (y:num)) [108]
                      proof
                        assume ~((y:num) < 2 * (N:num)) [109];
                        assume ~((y:num) < (N:num)) [110];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "~(x + N < N)");
  ARITH_RULE (parse_term "y < 2 * N ==> y - N < N")]),4,3,14,91,90,89,98,101,110,109;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT
  (then_ COND_CASES_TAC (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY]))),4,3,14,91,90,89,98,101,103,105,108;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "y:num") MP_TAC)),4,3,14,91,90,89,98,101,102;
                  ~((?(y:num).
                         (y:num) IN (FV:form->num->bool) (r:form) /\
                         (x:num) IN
                         (FVT:term->num->bool)
                         (if (y:num) < (N:num)
                          then (V:num->term) ((y:num) + (N:num))
                          else if (y:num) < 2 * (N:num)
                               then (V:num->term) ((y:num) - (N:num))
                               else (V:num->term) (y:num))) /\
                    (x:num) IN (s:num->bool)) [111]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),4,3,14,91,90,89,98,100;
                  ~((x:num) IN
                    {(x:num) | ?(y:num).
                                   (y:num) IN
                                   (FV:form->num->bool) (r:form) /\
                                   (x:num) IN
                                   (FVT:term->num->bool)
                                   (if (y:num) < (N:num)
                                    then (V:num->term)
                                         ((y:num) + (N:num))
                                    else if (y:num) < 2 * (N:num)
                                         then (V:num->term)
                                              ((y:num) - (N:num))
                                         else (V:num->term) (y:num))} /\
                    (x:num) IN (s:num->bool)) [112]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),4,3,14,91,90,89,98,111;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FV]),4,3,14,91,90,89,98,112;
                (FV:form->num->bool)
                ((formsubst:(num->term)->form->form)
                 (\(x:num).
                      if (x:num) < (N:num)
                      then (V:num->term) ((x:num) + (N:num))
                      else if (x:num) < 2 * (N:num)
                           then (V:num->term) ((x:num) - (N:num))
                           else (V:num->term) (x:num))
                (r:form)) INTER
                (s:num->bool) =
                {} [113]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INTER; NOT_IN_EMPTY]),4,3,14,91,90,89,98,99;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,14,91,90,89,98,113;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x. x IN FV(r) ==> x < N:num") ASSUME_TAC),4,3,14,91,90,89,96,97;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,3,14,88;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "r:form")),4,3,14,87;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_TAC),4,3,14,86;
      !(x:num->bool).
          (x:num->bool) IN
          {(FV:form->num->bool) (p:form) | 
          (p:form) IN
          (IMAGE:(form->form)->(form->bool)->form->bool)
          ((formsubst:(num->term)->form->form)
          (\(x:num).
               if (x:num) < (N:num)
               then (V:num->term) ((x:num) + (N:num))
               else if (x:num) < 2 * (N:num)
                    then (V:num->term) ((x:num) - (N:num))
                    else (V:num->term) (x:num)))
          (cl:form->bool)}
          ==> (x:num->bool) INTER (s:num->bool) = {} [114]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [IN_IMAGE; LEFT_AND_EXISTS_THM; IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),4,3,14,85;
      (FVS:(form->bool)->num->bool)
      ((IMAGE:(form->form)->(form->bool)->form->bool)
       ((formsubst:(num->term)->form->form)
       (\(x:num).
            if (x:num) < (N:num)
            then (V:num->term) ((x:num) + (N:num))
            else if (x:num) < 2 * (N:num)
                 then (V:num->term) ((x:num) - (N:num))
                 else (V:num->term) (x:num)))
      (cl:form->bool)) INTER
      (s:num->bool) =
      {} [115]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"((UNIONS s) INTER y = {}) <=> !x. x IN s ==> (x INTER y = {})\"),\n      (SET_TAC [])) in\nREWRITE_TAC [FVS; lemma]"),4,3,14,114;
      (renaming:(num->term)->bool)
      (\(x:num).
           if (x:num) < (N:num)
           then (V:num->term) ((x:num) + (N:num))
           else if (x:num) < 2 * (N:num)
                then (V:num->term) ((x:num) - (N:num))
                else (V:num->term) (x:num)) /\
      (FVS:(form->bool)->num->bool)
      ((IMAGE:(form->form)->(form->bool)->form->bool)
       ((formsubst:(num->term)->form->form)
       (\(x:num).
            if (x:num) < (N:num)
            then (V:num->term) ((x:num) + (N:num))
            else if (x:num) < 2 * (N:num)
                 then (V:num->term) ((x:num) - (N:num))
                 else (V:num->term) (x:num)))
      (cl:form->bool)) INTER
      (s:num->bool) =
      {} [116]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,14,84,115;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x. if x < N then V(x + N) else if x < 2 * N then V(x - N)\n                  else V(x)")),4,3,14,116;
    (?(n:num).
         !(x:num).
             (x:num) IN (s:num->bool) \/
             (x:num) IN (FVS:(form->bool)->num->bool) (cl:form->bool)
             ==> (x:num) < (n:num))
    ==> (?(i:num->term).
             (renaming:(num->term)->bool) (i:num->term) /\
             (FVS:(form->bool)->num->bool)
             ((IMAGE:(form->form)->(form->bool)->form->bool)
              ((formsubst:(num->term)->form->form) (i:num->term))
             (cl:form->bool)) INTER
             (s:num->bool) =
             {}) [117]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N:num"))),4,3,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?n. !x. x IN s \\/ x IN FVS cl ==> x < n") MP_TAC),4,3,12,117;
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
  ("@binding:Logic/resolution.ml:660:4:PHOLDS_FORMSUBST:0", {miz|!(p:form) (i:num->term) (d:form->bool).
    (qfree:form->bool) (p:form)
    ==> (pholds:(form->bool)->form->bool) (d:form->bool)
        ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) =
        (pholds:(form->bool)->form->bool)
        ((d:form->bool) o
         (formsubst:(num->term)->form->form) (i:num->term))
        (p:form) [1]
proof
  (!(i:num->term) (d:form->bool).
       (qfree:form->bool) (False:form)
       ==> (pholds:(form->bool)->form->bool) (d:form->bool)
           ((formsubst:(num->term)->form->form) (i:num->term)
           (False:form)) =
           (pholds:(form->bool)->form->bool)
           ((d:form->bool) o
            (formsubst:(num->term)->form->form) (i:num->term))
           (False:form)) /\
  (!(a0:num) (a1:(term)list) (i:num->term) (d:form->bool).
       (qfree:form->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))
       ==> (pholds:(form->bool)->form->bool) (d:form->bool)
           ((formsubst:(num->term)->form->form) (i:num->term)
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) =
           (pholds:(form->bool)->form->bool)
           ((d:form->bool) o
            (formsubst:(num->term)->form->form) (i:num->term))
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       (!(i:num->term) (d:form->bool).
            (qfree:form->bool) (a0:form)
            ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                ((formsubst:(num->term)->form->form) (i:num->term)
                (a0:form)) =
                (pholds:(form->bool)->form->bool)
                ((d:form->bool) o
                 (formsubst:(num->term)->form->form) (i:num->term))
                (a0:form)) /\
       (!(i:num->term) (d:form->bool).
            (qfree:form->bool) (a1:form)
            ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                ((formsubst:(num->term)->form->form) (i:num->term)
                (a1:form)) =
                (pholds:(form->bool)->form->bool)
                ((d:form->bool) o
                 (formsubst:(num->term)->form->form) (i:num->term))
                (a1:form))
       ==> (!(i:num->term) (d:form->bool).
                (qfree:form->bool) ((a0:form) --> (a1:form))
                ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term)
                    ((a0:form) --> (a1:form))) =
                    (pholds:(form->bool)->form->bool)
                    ((d:form->bool) o
                     (formsubst:(num->term)->form->form) (i:num->term))
                    ((a0:form) --> (a1:form)))) /\
  (!(a0:num) (a1:form).
       (!(i:num->term) (d:form->bool).
            (qfree:form->bool) (a1:form)
            ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                ((formsubst:(num->term)->form->form) (i:num->term)
                (a1:form)) =
                (pholds:(form->bool)->form->bool)
                ((d:form->bool) o
                 (formsubst:(num->term)->form->form) (i:num->term))
                (a1:form))
       ==> (!(i:num->term) (d:form->bool).
                (qfree:form->bool)
                ((!! :num->form->form) (a0:num) (a1:form))
                ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                    ((formsubst:(num->term)->form->form) (i:num->term)
                    ((!! :num->form->form) (a0:num) (a1:form))) =
                    (pholds:(form->bool)->form->bool)
                    ((d:form->bool) o
                     (formsubst:(num->term)->form->form) (i:num->term))
                    ((!! :num->form->form) (a0:num) (a1:form)))) [2]
    by SIMP_TAC [o_THM; qfree; pholds; formsubst];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),2;
|miz}));;

let QFREE_INTERP = Miz3_inline.prove
 (`!cl. clause cl ==> qfree(interp cl)`,
  ("@binding:Logic/resolution.ml:666:4:QFREE_INTERP:0", {miz|!(cl:form->bool).
    (clause:(form->bool)->bool) (cl:form->bool)
    ==> (qfree:form->bool)
        ((interp:(form->bool)->form) (cl:form->bool)) [1]
proof
  !(cl:form->bool).
      (!(p:form).
           (p:form) IN (cl:form->bool)
           ==> (literal:form->bool) (p:form))
      ==> (FINITE:(form->bool)->bool) (cl:form->bool)
      ==> (qfree:form->bool)
          ((ITLIST:(form->form->form)->(form)list->form->form)
           ((||):form->form->form)
           ((list_of_set:(form->bool)->(form)list) (cl:form->bool))
          (False:form)) [2]
  proof
    let cl be form->bool;
    assume !(p:form).
               (p:form) IN (cl:form->bool)
               ==> (literal:form->bool) (p:form) [3];
    assume (FINITE:(form->bool)->bool) (cl:form->bool) [4];
    !(p:form).
        (MEM:form->(form)list->bool) (p:form)
        ((list_of_set:(form->bool)->(form)list) (cl:form->bool))
        ==> (qfree:form->bool) (p:form) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [MEM_LIST_OF_SET; QFREE_LITERAL]),4,3;
    (!(p:form).
         (MEM:form->(form)list->bool) (p:form) []
         ==> (qfree:form->bool) (p:form))
    ==> (qfree:form->bool)
        ((ITLIST:(form->form->form)->(form)list->form->form)
         ((||):form->form->form)
         []
        (False:form)) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [MEM; ITLIST; Or_DEF; qfree]),4,3;
    !(h:form) (t:(form)list).
        ((!(p:form).
              (MEM:form->(form)list->bool) (p:form) (t:(form)list)
              ==> (qfree:form->bool) (p:form))
         ==> (qfree:form->bool)
             ((ITLIST:(form->form->form)->(form)list->form->form)
              ((||):form->form->form)
              (t:(form)list)
             (False:form)))
        ==> (!(p:form).
                 (MEM:form->(form)list->bool) (p:form)
                 ((CONS:form->(form)list->(form)list) (h:form)
                 (t:(form)list))
                 ==> (qfree:form->bool) (p:form))
        ==> (qfree:form->bool)
            ((ITLIST:(form->form->form)->(form)list->form->form)
             ((||):form->form->form)
             ((CONS:form->(form)list->(form)list) (h:form)
             (t:(form)list))
            (False:form)) [7]
    proof
      let h be form;
      let t be (form)list;
      assume (!(p:form).
                  (MEM:form->(form)list->bool) (p:form) (t:(form)list)
                  ==> (qfree:form->bool) (p:form))
             ==> (qfree:form->bool)
                 ((ITLIST:(form->form->form)->(form)list->form->form)
                  ((||):form->form->form)
                  (t:(form)list)
                 (False:form)) [8];
      (!(p:form).
           (p:form) = (h:form) \/
           (MEM:form->(form)list->bool) (p:form) (t:(form)list)
           ==> (qfree:form->bool) (p:form))
      ==> ((qfree:form->bool) (h:form) /\
           (qfree:form->bool)
           ((ITLIST:(form->form->form)->(form)list->form->form)
            ((||):form->form->form)
            (t:(form)list)
           (False:form))) /\
          (qfree:form->bool)
          ((ITLIST:(form->form->form)->(form)list->form->form)
           ((||):form->form->form)
           (t:(form)list)
          (False:form)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,3,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MEM; ITLIST; Or_DEF; qfree]),4,3,8,9;
    !(l:(form)list).
        (!(p:form).
             (MEM:form->(form)list->bool) (p:form) (l:(form)list)
             ==> (qfree:form->bool) (p:form))
        ==> (qfree:form->bool)
            ((ITLIST:(form->form->form)->(form)list->form->form)
             ((||):form->form->form)
             (l:(form)list)
            (False:form)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),4,3,6,7;
    (!(p:form).
         (MEM:form->(form)list->bool) (p:form)
         ((list_of_set:(form->bool)->(form)list) (cl:form->bool))
         ==> (qfree:form->bool) (p:form))
    ==> (qfree:form->bool)
        ((ITLIST:(form->form->form)->(form)list->form->form)
         ((||):form->form->form)
         ((list_of_set:(form->bool)->(form)list) (cl:form->bool))
        (False:form)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC
  ((parse_term "list_of_set cl :form list"), (parse_term "l:form list"))),4,3,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!p. MEM p (list_of_set cl) ==> qfree p") MP_TAC),4,3,5,11;
  !(cl:form->bool).
      (FINITE:(form->bool)->bool) (cl:form->bool) /\
      (!(p:form).
           (p:form) IN (cl:form->bool)
           ==> (literal:form->bool) (p:form))
      ==> (qfree:form->bool)
          ((ITLIST:(form->form->form)->(form)list->form->form)
           ((||):form->form->form)
           ((list_of_set:(form->bool)->(form)list) (cl:form->bool))
          (False:form)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [clause; interp]),12;
|miz}));;

let PHOLDS_INTERP_IMAGE = Miz3_inline.prove
 (`!cl v d. clause cl
            ==> (pholds d (interp (IMAGE (formsubst v) cl)) <=>
                 pholds d (formsubst v (interp cl)))`,
  ("@binding:Logic/resolution.ml:675:4:PHOLDS_INTERP_IMAGE:0", {miz|!(cl:form->bool) (v:num->term) (d:form->bool).
    (clause:(form->bool)->bool) (cl:form->bool)
    ==> (pholds:(form->bool)->form->bool) (d:form->bool)
        ((interp:(form->bool)->form)
        ((IMAGE:(form->form)->(form->bool)->form->bool)
         ((formsubst:(num->term)->form->form) (v:num->term))
        (cl:form->bool))) =
        (pholds:(form->bool)->form->bool) (d:form->bool)
        ((formsubst:(num->term)->form->form) (v:num->term)
        ((interp:(form->bool)->form) (cl:form->bool))) [1]
proof
  !(d:form->bool) (cl:form->bool) (v:num->term).
      (clause:(form->bool)->bool) (cl:form->bool)
      ==> (pholds:(form->bool)->form->bool) (d:form->bool)
          ((interp:(form->bool)->form)
          ((IMAGE:(form->form)->(form->bool)->form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term))
          (cl:form->bool))) =
          (pholds:(form->bool)->form->bool) (d:form->bool)
          ((formsubst:(num->term)->form->form) (v:num->term)
          ((interp:(form->bool)->form) (cl:form->bool))) [2]
  proof
    let d cl be form->bool;
    let v be num->term;
    assume (clause:(form->bool)->bool) (cl:form->bool) [3];
    (!(p:form).
         (p:form) IN (cl:form->bool) ==> (literal:form->bool) (p:form))
    ==> (FINITE:(form->bool)->bool) (cl:form->bool)
    ==> (pholds:(form->bool)->form->bool) (d:form->bool)
        ((interp:(form->bool)->form)
        ((IMAGE:(form->form)->(form->bool)->form->bool)
         ((formsubst:(num->term)->form->form) (v:num->term))
        (cl:form->bool))) =
        (pholds:(form->bool)->form->bool) (d:form->bool)
        ((formsubst:(num->term)->form->form) (v:num->term)
        ((interp:(form->bool)->form) (cl:form->bool))) [4]
    proof
      assume !(p:form).
                 (p:form) IN (cl:form->bool)
                 ==> (literal:form->bool) (p:form) [5];
      assume (FINITE:(form->bool)->bool) (cl:form->bool) [6];
      (?(p:form).
           (?(x:form).
                (p:form) =
                (formsubst:(num->term)->form->form) (v:num->term)
                (x:form) /\
                (x:form) IN (cl:form->bool)) /\
           (pholds:(form->bool)->form->bool) (d:form->bool) (p:form)) =
      (?(p:form).
           (p:form) IN (cl:form->bool) /\
           (pholds:(form->bool)->form->bool)
           ((d:form->bool) o
            (formsubst:(num->term)->form->form) (v:num->term))
           (p:form)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PHOLDS_FORMSUBST; QFREE_LITERAL]),3,6,5;
      (?(p:form).
           (p:form) IN
           (IMAGE:(form->form)->(form->bool)->form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term))
           (cl:form->bool) /\
           (pholds:(form->bool)->form->bool) (d:form->bool) (p:form)) =
      (?(p:form).
           (p:form) IN (cl:form->bool) /\
           (pholds:(form->bool)->form->bool)
           ((d:form->bool) o
            (formsubst:(num->term)->form->form) (v:num->term))
           (p:form)) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),3,6,5,7;
      (pholds:(form->bool)->form->bool) (d:form->bool)
      ((interp:(form->bool)->form)
      ((IMAGE:(form->form)->(form->bool)->form->bool)
       ((formsubst:(num->term)->form->form) (v:num->term))
      (cl:form->bool))) =
      (pholds:(form->bool)->form->bool)
      ((d:form->bool) o
       (formsubst:(num->term)->form->form) (v:num->term))
      ((interp:(form->bool)->form) (cl:form->bool)) [9]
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
(!(cl:form->bool).
     (cl:form->bool) IN (hyps:(form->bool)->bool)
     ==> (clause:(form->bool)->bool) (cl:form->bool))
==> (!(cl:form->bool).
         (resproof:((form->bool)->bool)->(form->bool)->bool)
         (hyps:(form->bool)->bool)
         (cl:form->bool)
         ==> (clause:(form->bool)->bool) (cl:form->bool)) [1]
proof
  assume !(cl:form->bool).
             (cl:form->bool) IN (hyps:(form->bool)->bool)
             ==> (clause:(form->bool)->bool) (cl:form->bool) [2];
  (((!) :((form->bool)->bool)->bool)
   (\(cl2 :form->bool).
    (((!) :((form->bool)->bool)->bool)
     (\(cl1 :form->bool).
      (((!) :((form->bool)->bool)->bool)
       (\(ps1 :form->bool).
        (((!) :((form->bool)->bool)->bool)
         (\(cl2' :form->bool).
          (((!) :((form->bool)->bool)->bool)
           (\(ps2 :form->bool).
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((FINITE :(form->bool)->bool) (cl1 :form->bool)))
                   (((!) :(form->bool)->bool)
                    (\(p :form).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (cl1 :form->bool)))
                      ((literal :form->bool) (p :form)))))))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((FINITE :(form->bool)->bool) (cl2 :form->bool)))
                    (((!) :(form->bool)->bool)
                     (\(p :form).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (cl2 :form->bool)))
                       ((literal :form->bool) (p :form)))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :(form->bool)->(form->bool)->bool)
                      (((IMAGE :(form->form)->(form->bool)->form->bool)
                        ((formsubst :(num->term)->form->form)
                         (((rename :(form->bool)->(num->bool)->num->term)
                           (cl2 :form->bool))
                          ((FVS :(form->bool)->num->bool)
                           (cl1 :form->bool))))) (cl2 :form->bool)))
                     (cl2' :form->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(form->bool)->(form->bool)->bool)
                       (ps1 :form->bool)) (cl1 :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(form->bool)->(form->bool)->bool)
                        (ps2 :form->bool)) (cl2' :form->bool)))
                     ((((/\) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :(form->bool)->(form->bool)->bool)
                          (ps1 :form->bool)) (EMPTY :form->bool))))
                      ((((/\) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :(form->bool)->(form->bool)->bool)
                           (ps2 :form->bool)) (EMPTY :form->bool))))
                       ((((/\) :bool->bool->bool)
                         (((?) :((num->term)->bool)->bool)
                          (\(i :num->term).
                           (((Unifies :(num->term)->(form->bool)->bool)
                             (i :num->term))
                            ((((UNION) :(form->bool)->(form->bool)->form->bool)
                              (ps1 :form->bool))
                             ((GSPEC :(form->bool)->form->bool)
                              (\(v :form).
                               (((?) :(form->bool)->bool)
                                (\(p :form).
                                 ((((SETSPEC :form->bool->form->bool)
                                    (v :form))
                                   ((((IN) :form->(form->bool)->bool)
                                     (p :form)) (ps2 :form->bool)))
                                  ((~~ :form->form) (p :form))))))))))))
                        ((((=) :(num->term)->(num->term)->bool)
                          ((mgu :(form->bool)->num->term)
                           ((((UNION) :(form->bool)->(form->bool)->form->bool)
                             (ps1 :form->bool))
                            ((GSPEC :(form->bool)->form->bool)
                             (\(v :form).
                              (((?) :(form->bool)->bool)
                               (\(p :form).
                                ((((SETSPEC :form->bool->form->bool)
                                   (v :form))
                                  ((((IN) :form->(form->bool)->bool)
                                    (p :form)) (ps2 :form->bool)))
                                 ((~~ :form->form) (p :form))))))))))
                         (i :num->term)))))))))))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(form->bool)->bool)
                    (((IMAGE :(form->form)->(form->bool)->form->bool)
                      ((formsubst :(num->term)->form->form)
                       (i :num->term)))
                     ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                       (cl1 :form->bool)) (ps1 :form->bool)))))
                  ((FINITE :(form->bool)->bool)
                   (((IMAGE :(form->form)->(form->bool)->form->bool)
                     ((formsubst :(num->term)->form->form)
                      (i :num->term)))
                    ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                      (cl2' :form->bool)) (ps2 :form->bool))))))
                (((!) :(form->bool)->bool)
                 (\(p :form).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     ((((UNION) :(form->bool)->(form->bool)->form->bool)
                       (((IMAGE :(form->form)->(form->bool)->form->bool)
                         ((formsubst :(num->term)->form->form)
                          (i :num->term)))
                        ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                          (cl1 :form->bool)) (ps1 :form->bool))))
                      (((IMAGE :(form->form)->(form->bool)->form->bool)
                        ((formsubst :(num->term)->form->form)
                         (i :num->term)))
                       ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                         (cl2' :form->bool)) (ps2 :form->bool))))))
                   ((literal :form->bool) (p :form))))))))))))))))))) [3]
  proof
    let cl2 cl1 ps1 cl2' ps2 be form->bool;
    let i be num->term;
    (((!) :((num->term)->bool)->bool)
    (\(i' :num->term).
    ((((==>) :bool->bool->bool)
    ((((=) :(num->term)->(num->term)->bool)
    ((mgu :(form->bool)->num->term)
    ((((UNION) :(form->bool)->(form->bool)->form->bool) (ps1 :form->bool))
    ((GSPEC :(form->bool)->form->bool)
    (\(v :form).
    (((?) :(form->bool)->bool)
     (\(p :form).
      ((((SETSPEC :form->bool->form->bool) (v :form))
        ((((IN) :form->(form->bool)->bool) (p :form))
         (ps2 :form->bool))) ((~~ :form->form) (p :form))))))))))
    (i :num->term)))
    ((((==>) :bool->bool->bool)
    (((Unifies :(num->term)->(form->bool)->bool) (i' :num->term))
    ((((UNION) :(form->bool)->(form->bool)->form->bool) (ps1 :form->bool))
    ((GSPEC :(form->bool)->form->bool)
    (\(v :form).
    (((?) :(form->bool)->bool)
    (\(p :form).
     ((((SETSPEC :form->bool->form->bool) (v :form))
       ((((IN) :form->(form->bool)->bool) (p :form)) (ps2 :form->bool)))
      ((~~ :form->form) (p :form))))))))))
    ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
    ((((=) :(form->bool)->(form->bool)->bool) (ps2 :form->bool))
    (EMPTY :form->bool))))
    ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
    ((((=) :(form->bool)->(form->bool)->bool) (ps1 :form->bool))
    (EMPTY :form->bool))))
    ((((==>) :bool->bool->bool)
    ((((SUBSET) :(form->bool)->(form->bool)->bool) (ps2 :form->bool))
    (cl2' :form->bool)))
    ((((==>) :bool->bool->bool)
    ((((SUBSET) :(form->bool)->(form->bool)->bool) (ps1 :form->bool))
    (cl1 :form->bool)))
    ((((==>) :bool->bool->bool)
    ((((=) :(form->bool)->(form->bool)->bool)
      (((IMAGE :(form->form)->(form->bool)->form->bool)
        ((formsubst :(num->term)->form->form)
         (((rename :(form->bool)->(num->bool)->num->term)
           (cl2 :form->bool))
          ((FVS :(form->bool)->num->bool) (cl1 :form->bool)))))
       (cl2 :form->bool))) (cl2' :form->bool)))
    ((((==>) :bool->bool->bool)
     (((!) :(form->bool)->bool)
      (\(p :form).
       ((((==>) :bool->bool->bool)
         ((((IN) :form->(form->bool)->bool) (p :form))
          (cl2 :form->bool))) ((literal :form->bool) (p :form))))))
    ((((==>) :bool->bool->bool)
      ((FINITE :(form->bool)->bool) (cl2 :form->bool)))
     ((((==>) :bool->bool->bool)
       (((!) :(form->bool)->bool)
        (\(p :form).
         ((((==>) :bool->bool->bool)
           ((((IN) :form->(form->bool)->bool) (p :form))
            (cl1 :form->bool))) ((literal :form->bool) (p :form))))))
      ((((==>) :bool->bool->bool)
        ((FINITE :(form->bool)->bool) (cl1 :form->bool)))
       ((((/\) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((FINITE :(form->bool)->bool)
            (((IMAGE :(form->form)->(form->bool)->form->bool)
              ((formsubst :(num->term)->form->form) (i :num->term)))
             ((((DIFF) :(form->bool)->(form->bool)->form->bool)
               (cl1 :form->bool)) (ps1 :form->bool)))))
          ((FINITE :(form->bool)->bool)
           (((IMAGE :(form->form)->(form->bool)->form->bool)
             ((formsubst :(num->term)->form->form) (i :num->term)))
            ((((DIFF) :(form->bool)->(form->bool)->form->bool)
              (cl2' :form->bool)) (ps2 :form->bool))))))
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((==>) :bool->bool->bool)
            ((((IN) :form->(form->bool)->bool) (p :form))
             ((((UNION) :(form->bool)->(form->bool)->form->bool)
               (((IMAGE :(form->form)->(form->bool)->form->bool)
                 ((formsubst :(num->term)->form->form) (i :num->term)))
                ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                  (cl1 :form->bool)) (ps1 :form->bool))))
              (((IMAGE :(form->form)->(form->bool)->form->bool)
                ((formsubst :(num->term)->form->form) (i :num->term)))
               ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                 (cl2' :form->bool)) (ps2 :form->bool))))))
           ((literal :form->bool) (p :form))))))))))))))))))) [4]
    proof
      let i' be num->term;
      assume (mgu:(form->bool)->num->term)
             ((ps1:form->bool) UNION
              {(~~ :form->form) (p:form) | (p:form) IN (ps2:form->bool)}) =
             (i:num->term) [5];
      assume (Unifies:(num->term)->(form->bool)->bool) (i':num->term)
             ((ps1:form->bool) UNION
              {(~~ :form->form) (p:form) | (p:form) IN (ps2:form->bool)}) [6];
      assume ~((ps2:form->bool) = {}) [7];
      assume ~((ps1:form->bool) = {}) [8];
      assume (ps2:form->bool) SUBSET (cl2':form->bool) [9];
      assume (ps1:form->bool) SUBSET (cl1:form->bool) [10];
      assume (IMAGE:(form->form)->(form->bool)->form->bool)
             ((formsubst:(num->term)->form->form)
             ((rename:(form->bool)->(num->bool)->num->term)
              (cl2:form->bool)
             ((FVS:(form->bool)->num->bool) (cl1:form->bool))))
             (cl2:form->bool) =
             (cl2':form->bool) [11];
      assume !(p:form).
                 (p:form) IN (cl2:form->bool)
                 ==> (literal:form->bool) (p:form) [12];
      assume (FINITE:(form->bool)->bool) (cl2:form->bool) [13];
      assume !(p:form).
                 (p:form) IN (cl1:form->bool)
                 ==> (literal:form->bool) (p:form) [14];
      assume (FINITE:(form->bool)->bool) (cl1:form->bool) [15];
      (FINITE:(form->bool)->bool)
      ((IMAGE:(form->form)->(form->bool)->form->bool)
       ((formsubst:(num->term)->form->form) (i:num->term))
      ((cl1:form->bool) DIFF (ps1:form->bool))) /\
      (FINITE:(form->bool)->bool)
      ((IMAGE:(form->form)->(form->bool)->form->bool)
       ((formsubst:(num->term)->form->form) (i:num->term))
      ((cl2':form->bool) DIFF (ps2:form->bool))) [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (exec_tactic "let lemma = prove ((parse_term \"s DIFF t SUBSET s\"), (SET_TAC [])) in\nASM_MESON_TAC [clause; FINITE_IMAGE; lemma; FINITE_SUBSET]"),2,15,14,13,12,11,10,9,8,7,6,5;
      !(x:form) (p:form).
          ~((x:form) IN (ps1:form->bool))
          ==> (x:form) IN (cl1:form->bool)
          ==> (p:form) =
              (formsubst:(num->term)->form->form) (i:num->term)
              (x:form)
          ==> (literal:form->bool) (p:form) [17]
      proof
        let x p be form;
        assume ~((x:form) IN (ps1:form->bool)) [18];
        assume (x:form) IN (cl1:form->bool) [19];
        assume (p:form) =
               (formsubst:(num->term)->form->form) (i:num->term)
               (x:form) [20];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FORMSUBST_LITERAL]),2,15,14,13,12,11,10,9,8,7,6,5,20,19,18;
      !(x':form) (x:form) (p:form).
          ~((x:form) IN (ps2:form->bool))
          ==> (x':form) IN (cl2:form->bool)
          ==> (x:form) =
              (formsubst:(num->term)->form->form)
              ((rename:(form->bool)->(num->bool)->num->term)
               (cl2:form->bool)
              ((FVS:(form->bool)->num->bool) (cl1:form->bool)))
              (x':form)
          ==> (p:form) =
              (formsubst:(num->term)->form->form) (i:num->term)
              (x:form)
          ==> (literal:form->bool) (p:form) [21]
      proof
        let x' x p be form;
        assume ~((x:form) IN (ps2:form->bool)) [22];
        assume (x':form) IN (cl2:form->bool) [23];
        assume (x:form) =
               (formsubst:(num->term)->form->form)
               ((rename:(form->bool)->(num->bool)->num->term)
                (cl2:form->bool)
               ((FVS:(form->bool)->num->bool) (cl1:form->bool)))
               (x':form) [24];
        assume (p:form) =
               (formsubst:(num->term)->form->form) (i:num->term)
               (x:form) [25];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FORMSUBST_LITERAL]),2,15,14,13,12,11,10,9,8,7,6,5,25,24,23,22;
      !(p:form).
          (?(x:form).
               (p:form) =
               (formsubst:(num->term)->form->form) (i:num->term)
               (x:form) /\
               (x:form) IN (cl1:form->bool) /\
               ~((x:form) IN (ps1:form->bool))) \/
          (?(x:form).
               (p:form) =
               (formsubst:(num->term)->form->form) (i:num->term)
               (x:form) /\
               (?(x':form).
                    (x:form) =
                    (formsubst:(num->term)->form->form)
                    ((rename:(form->bool)->(num->bool)->num->term)
                     (cl2:form->bool)
                    ((FVS:(form->bool)->num->bool) (cl1:form->bool)))
                    (x':form) /\
                    (x':form) IN (cl2:form->bool)) /\
               ~((x:form) IN (ps2:form->bool)))
          ==> (literal:form->bool) (p:form) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),2,15,14,13,12,11,10,9,8,7,6,5,17,21;
      !(p:form).
          (p:form) IN
          (IMAGE:(form->form)->(form->bool)->form->bool)
          ((formsubst:(num->term)->form->form) (i:num->term))
          ((cl1:form->bool) DIFF (ps1:form->bool)) UNION
          (IMAGE:(form->form)->(form->bool)->form->bool)
          ((formsubst:(num->term)->form->form) (i:num->term))
          ((IMAGE:(form->form)->(form->bool)->form->bool)
           ((formsubst:(num->term)->form->form)
           ((rename:(form->bool)->(num->bool)->num->term)
            (cl2:form->bool)
           ((FVS:(form->bool)->num->bool) (cl1:form->bool))))
           (cl2:form->bool) DIFF
           (ps2:form->bool))
          ==> (literal:form->bool) (p:form) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_UNION; IN_DIFF]),2,15,14,13,12,11,10,9,8,7,6,5,26;
      !(p:form).
          (p:form) IN
          (IMAGE:(form->form)->(form->bool)->form->bool)
          ((formsubst:(num->term)->form->form) (i:num->term))
          ((cl1:form->bool) DIFF (ps1:form->bool)) UNION
          (IMAGE:(form->form)->(form->bool)->form->bool)
          ((formsubst:(num->term)->form->form) (i:num->term))
          ((cl2':form->bool) DIFF (ps2:form->bool))
          ==> (literal:form->bool) (p:form) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "cl2'"),2,15,14,13,12,11,10,9,8,7,6,5,27;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,15,14,13,12,11,10,9,8,7,6,5,16,28;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,4;
  (((!) :((form->bool)->bool)->bool)
   (\(cl1 :form->bool).
    (((!) :((form->bool)->bool)->bool)
     (\(cl2 :form->bool).
      (((!) :((form->bool)->bool)->bool)
       (\(cl2' :form->bool).
        (((!) :((form->bool)->bool)->bool)
         (\(ps1 :form->bool).
          (((!) :((form->bool)->bool)->bool)
           (\(ps2 :form->bool).
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((FINITE :(form->bool)->bool) (cl1 :form->bool)))
                   (((!) :(form->bool)->bool)
                    (\(p :form).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (cl1 :form->bool)))
                      ((literal :form->bool) (p :form)))))))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((FINITE :(form->bool)->bool) (cl2 :form->bool)))
                    (((!) :(form->bool)->bool)
                     (\(p :form).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (cl2 :form->bool)))
                       ((literal :form->bool) (p :form)))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :(form->bool)->(form->bool)->bool)
                      (((IMAGE :(form->form)->(form->bool)->form->bool)
                        ((formsubst :(num->term)->form->form)
                         (((rename :(form->bool)->(num->bool)->num->term)
                           (cl2 :form->bool))
                          ((FVS :(form->bool)->num->bool)
                           (cl1 :form->bool))))) (cl2 :form->bool)))
                     (cl2' :form->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(form->bool)->(form->bool)->bool)
                       (ps1 :form->bool)) (cl1 :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(form->bool)->(form->bool)->bool)
                        (ps2 :form->bool)) (cl2' :form->bool)))
                     ((((/\) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :(form->bool)->(form->bool)->bool)
                          (ps1 :form->bool)) (EMPTY :form->bool))))
                      ((((/\) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :(form->bool)->(form->bool)->bool)
                           (ps2 :form->bool)) (EMPTY :form->bool))))
                       ((((/\) :bool->bool->bool)
                         (((?) :((num->term)->bool)->bool)
                          (\(i :num->term).
                           (((Unifies :(num->term)->(form->bool)->bool)
                             (i :num->term))
                            ((((UNION) :(form->bool)->(form->bool)->form->bool)
                              (ps1 :form->bool))
                             ((GSPEC :(form->bool)->form->bool)
                              (\(v :form).
                               (((?) :(form->bool)->bool)
                                (\(p :form).
                                 ((((SETSPEC :form->bool->form->bool)
                                    (v :form))
                                   ((((IN) :form->(form->bool)->bool)
                                     (p :form)) (ps2 :form->bool)))
                                  ((~~ :form->form) (p :form))))))))))))
                        ((((=) :(num->term)->(num->term)->bool)
                          ((mgu :(form->bool)->num->term)
                           ((((UNION) :(form->bool)->(form->bool)->form->bool)
                             (ps1 :form->bool))
                            ((GSPEC :(form->bool)->form->bool)
                             (\(v :form).
                              (((?) :(form->bool)->bool)
                               (\(p :form).
                                ((((SETSPEC :form->bool->form->bool)
                                   (v :form))
                                  ((((IN) :form->(form->bool)->bool)
                                    (p :form)) (ps2 :form->bool)))
                                 ((~~ :form->form) (p :form))))))))))
                         (i :num->term)))))))))))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(form->bool)->bool)
                    (((IMAGE :(form->form)->(form->bool)->form->bool)
                      ((formsubst :(num->term)->form->form)
                       (i :num->term)))
                     ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                       (cl1 :form->bool)) (ps1 :form->bool)))))
                  ((FINITE :(form->bool)->bool)
                   (((IMAGE :(form->form)->(form->bool)->form->bool)
                     ((formsubst :(num->term)->form->form)
                      (i :num->term)))
                    ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                      (cl2' :form->bool)) (ps2 :form->bool))))))
                (((!) :(form->bool)->bool)
                 (\(p :form).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     ((((UNION) :(form->bool)->(form->bool)->form->bool)
                       (((IMAGE :(form->form)->(form->bool)->form->bool)
                         ((formsubst :(num->term)->form->form)
                          (i :num->term)))
                        ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                          (cl1 :form->bool)) (ps1 :form->bool))))
                      (((IMAGE :(form->form)->(form->bool)->form->bool)
                        ((formsubst :(num->term)->form->form)
                         (i :num->term)))
                       ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                         (cl2' :form->bool)) (ps2 :form->bool))))))
                   ((literal :form->bool) (p :form))))))))))))))))))) [29]
    by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),2,3;
  (((!) :((form->bool)->bool)->bool)
   (\(cl1 :form->bool).
    (((!) :((form->bool)->bool)->bool)
     (\(cl2 :form->bool).
      (((!) :((form->bool)->bool)->bool)
       (\(cl2' :form->bool).
        (((!) :((form->bool)->bool)->bool)
         (\(ps1 :form->bool).
          (((!) :((form->bool)->bool)->bool)
           (\(ps2 :form->bool).
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((clause :(form->bool)->bool) (cl1 :form->bool)))
                 ((((/\) :bool->bool->bool)
                   ((clause :(form->bool)->bool) (cl2 :form->bool)))
                  ((((/\) :bool->bool->bool)
                    ((((=) :(form->bool)->(form->bool)->bool)
                      (((IMAGE :(form->form)->(form->bool)->form->bool)
                        ((formsubst :(num->term)->form->form)
                         (((rename :(form->bool)->(num->bool)->num->term)
                           (cl2 :form->bool))
                          ((FVS :(form->bool)->num->bool)
                           (cl1 :form->bool))))) (cl2 :form->bool)))
                     (cl2' :form->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(form->bool)->(form->bool)->bool)
                       (ps1 :form->bool)) (cl1 :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(form->bool)->(form->bool)->bool)
                        (ps2 :form->bool)) (cl2' :form->bool)))
                     ((((/\) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :(form->bool)->(form->bool)->bool)
                          (ps1 :form->bool)) (EMPTY :form->bool))))
                      ((((/\) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :(form->bool)->(form->bool)->bool)
                           (ps2 :form->bool)) (EMPTY :form->bool))))
                       ((((/\) :bool->bool->bool)
                         (((?) :((num->term)->bool)->bool)
                          (\(i :num->term).
                           (((Unifies :(num->term)->(form->bool)->bool)
                             (i :num->term))
                            ((((UNION) :(form->bool)->(form->bool)->form->bool)
                              (ps1 :form->bool))
                             ((GSPEC :(form->bool)->form->bool)
                              (\(v :form).
                               (((?) :(form->bool)->bool)
                                (\(p :form).
                                 ((((SETSPEC :form->bool->form->bool)
                                    (v :form))
                                   ((((IN) :form->(form->bool)->bool)
                                     (p :form)) (ps2 :form->bool)))
                                  ((~~ :form->form) (p :form))))))))))))
                        ((((=) :(num->term)->(num->term)->bool)
                          ((mgu :(form->bool)->num->term)
                           ((((UNION) :(form->bool)->(form->bool)->form->bool)
                             (ps1 :form->bool))
                            ((GSPEC :(form->bool)->form->bool)
                             (\(v :form).
                              (((?) :(form->bool)->bool)
                               (\(p :form).
                                ((((SETSPEC :form->bool->form->bool)
                                   (v :form))
                                  ((((IN) :form->(form->bool)->bool)
                                    (p :form)) (ps2 :form->bool)))
                                 ((~~ :form->form) (p :form))))))))))
                         (i :num->term)))))))))))
               ((clause :(form->bool)->bool)
                (((IMAGE :(form->form)->(form->bool)->form->bool)
                  ((formsubst :(num->term)->form->form) (i :num->term)))
                 ((((UNION) :(form->bool)->(form->bool)->form->bool)
                   ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                     (cl1 :form->bool)) (ps1 :form->bool)))
                  ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                    (cl2' :form->bool)) (ps2 :form->bool)))))))))))))))))) [30]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [clause; IMAGE_UNION; FINITE_UNION]),2,29;
  ((((/\) :bool->bool->bool)
    (((!) :((form->bool)->bool)->bool)
     (\(cl :form->bool).
      ((((==>) :bool->bool->bool)
        ((((IN) :(form->bool)->((form->bool)->bool)->bool)
          (cl :form->bool)) (hyps :(form->bool)->bool)))
       ((clause :(form->bool)->bool) (cl :form->bool))))))
   (((!) :((form->bool)->bool)->bool)
    (\(cl1 :form->bool).
     (((!) :((form->bool)->bool)->bool)
      (\(cl2 :form->bool).
       (((!) :((form->bool)->bool)->bool)
        (\(cl2' :form->bool).
         (((!) :((form->bool)->bool)->bool)
          (\(ps1 :form->bool).
           (((!) :((form->bool)->bool)->bool)
            (\(ps2 :form->bool).
             (((!) :((num->term)->bool)->bool)
              (\(i :num->term).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((clause :(form->bool)->bool) (cl1 :form->bool)))
                  ((((/\) :bool->bool->bool)
                    ((clause :(form->bool)->bool) (cl2 :form->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((=) :(form->bool)->(form->bool)->bool)
                       (((IMAGE :(form->form)->(form->bool)->form->bool)
                         ((formsubst :(num->term)->form->form)
                          (((rename :(form->bool)->(num->bool)->num->term)
                            (cl2 :form->bool))
                           ((FVS :(form->bool)->num->bool)
                            (cl1 :form->bool))))) (cl2 :form->bool)))
                      (cl2' :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(form->bool)->(form->bool)->bool)
                        (ps1 :form->bool)) (cl1 :form->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(form->bool)->(form->bool)->bool)
                         (ps2 :form->bool)) (cl2' :form->bool)))
                      ((((/\) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :(form->bool)->(form->bool)->bool)
                           (ps1 :form->bool)) (EMPTY :form->bool))))
                       ((((/\) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :(form->bool)->(form->bool)->bool)
                            (ps2 :form->bool)) (EMPTY :form->bool))))
                        ((((/\) :bool->bool->bool)
                          (((?) :((num->term)->bool)->bool)
                           (\(i :num->term).
                            (((Unifies :(num->term)->(form->bool)->bool)
                              (i :num->term))
                             ((((UNION) :(form->bool)->(form->bool)->form->bool)
                               (ps1 :form->bool))
                              ((GSPEC :(form->bool)->form->bool)
                               (\(v :form).
                                (((?) :(form->bool)->bool)
                                 (\(p :form).
                                  ((((SETSPEC :form->bool->form->bool)
                                     (v :form))
                                    ((((IN) :form->(form->bool)->bool)
                                      (p :form)) (ps2 :form->bool)))
                                   ((~~ :form->form) (p :form))))))))))))
                         ((((=) :(num->term)->(num->term)->bool)
                           ((mgu :(form->bool)->num->term)
                            ((((UNION) :(form->bool)->(form->bool)->form->bool)
                              (ps1 :form->bool))
                             ((GSPEC :(form->bool)->form->bool)
                              (\(v :form).
                               (((?) :(form->bool)->bool)
                                (\(p :form).
                                 ((((SETSPEC :form->bool->form->bool)
                                    (v :form))
                                   ((((IN) :form->(form->bool)->bool)
                                     (p :form)) (ps2 :form->bool)))
                                  ((~~ :form->form) (p :form))))))))))
                          (i :num->term)))))))))))
                ((clause :(form->bool)->bool)
                 (((IMAGE :(form->form)->(form->bool)->form->bool)
                   ((formsubst :(num->term)->form->form)
                    (i :num->term)))
                  ((((UNION) :(form->bool)->(form->bool)->form->bool)
                    ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                      (cl1 :form->bool)) (ps1 :form->bool)))
                   ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                     (cl2' :form->bool)) (ps2 :form->bool))))))))))))))))))) [31]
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
(!(cl:form->bool).
     (cl:form->bool) IN (hyps:(form->bool)->bool)
     ==> (clause:(form->bool)->bool) (cl:form->bool)) /\
~(?(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
      (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
       (interp:(form->bool)->form)
      (hyps:(form->bool)->bool)))
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
      ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
        {}) /\
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
      (interp:(form->bool)->form)
      (hyps:(form->bool)->bool))
==> (resproof:((form->bool)->bool)->(form->bool)->bool)
    (hyps:(form->bool)->bool)
    {} [1]
proof
  ~(?(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
        (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
        (hyps:(form->bool)->bool)))
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
        ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
          {}) /\
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
        (interp:(form->bool)->form)
        (hyps:(form->bool)->bool))
  ==> (!(cl:form->bool).
           (cl:form->bool) IN (hyps:(form->bool)->bool)
           ==> (clause:(form->bool)->bool) (cl:form->bool))
  ==> (resproof:((form->bool)->bool)->(form->bool)->bool)
      (hyps:(form->bool)->bool)
      {} [2]
  proof
    assume ~(?(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                 (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (hyps:(form->bool)->bool)))
                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
                 ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                   {}) /\
                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                 (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                 (hyps:(form->bool)->bool)) [3];
    assume !(cl:form->bool).
               (cl:form->bool) IN (hyps:(form->bool)->bool)
               ==> (clause:(form->bool)->bool) (cl:form->bool) [4];
    !(p:form).
        (?(x:form->bool).
             (p:form) = (interp:(form->bool)->form) (x:form->bool) /\
             (x:form->bool) IN (hyps:(form->bool)->bool))
        ==> (qfree:form->bool) (p:form) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [QFREE_INTERP]),4,3;
    !(p:form).
        (p:form) IN
        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
        (interp:(form->bool)->form)
        (hyps:(form->bool)->bool)
        ==> (qfree:form->bool) (p:form) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_IMAGE]),4,3,5;
    ~(?(d:form->bool).
          (d:form->bool) psatisfies
          {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
          (!(x:num).
               (v':num->term) (x:num) IN
               (herbase:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool)
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (hyps:(form->bool)->bool)))) /\
          (p:form) IN
          (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
          (interp:(form->bool)->form)
          (hyps:(form->bool)->bool)})
    ==> (resproof:((form->bool)->bool)->(form->bool)->bool)
        (hyps:(form->bool)->bool)
        {} [7]
    proof
      assume ~(?(d:form->bool).
                   (d:form->bool) psatisfies
                   {(formsubst:(num->term)->form->form) (v':num->term)
                    (p:form) | (!(x:num).
                                    (v':num->term) (x:num) IN
                                    (herbase:(num#num->bool)->term->bool)
                                    ((functions:(form->bool)->num#num->bool)
                                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                     (interp:(form->bool)->form)
                                    (hyps:(form->bool)->bool)))) /\
                               (p:form) IN
                               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                               (interp:(form->bool)->form)
                               (hyps:(form->bool)->bool)}) [8];
      !(d:form->bool).
          (!(p:form).
               (p:form) IN
               {(interp:(form->bool)->form) (cl:form->bool) | 
               (cl:form->bool) IN
               {(IMAGE:(form->form)->(form->bool)->form->bool)
                ((formsubst:(num->term)->form->form) (v':num->term))
                (cl:form->bool) | (cl:form->bool),
               (v':num->term) | (cl:form->bool) IN
                                (hyps:(form->bool)->bool)}}
               ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                   (p:form))
          ==> (d:form->bool) psatisfies
              {(formsubst:(num->term)->form->form) (v':num->term)
               (p:form) | (!(x:num).
                               (v':num->term) (x:num) IN
                               (herbase:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (hyps:(form->bool)->bool)))) /\
                          (p:form) IN
                          (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                          (hyps:(form->bool)->bool)} [9]
      proof
        let d be form->bool;
        (!(p:form) (cl:form->bool) (cl':form->bool) 
             (v:num->term).
             ((cl':form->bool) IN (hyps:(form->bool)->bool) /\
              (cl:form->bool) =
              (IMAGE:(form->form)->(form->bool)->form->bool)
              ((formsubst:(num->term)->form->form) (v:num->term))
              (cl':form->bool)) /\
             (p:form) = (interp:(form->bool)->form) (cl:form->bool)
             ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                 ((formsubst:(num->term)->form->form) (v:num->term)
                 ((interp:(form->bool)->form) (cl':form->bool))))
        ==> (!(p:form) (v:num->term) (p':form) (x:form->bool).
                 ((!(x:num).
                       (v:num->term) (x:num) IN
                       (herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (hyps:(form->bool)->bool)))) /\
                  (p':form) =
                  (interp:(form->bool)->form) (x:form->bool) /\
                  (x:form->bool) IN (hyps:(form->bool)->bool)) /\
                 (p:form) =
                 (formsubst:(num->term)->form->form) (v:num->term)
                 (p':form)
                 ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                     ((formsubst:(num->term)->form->form) (v:num->term)
                     ((interp:(form->bool)->form) (x:form->bool)))) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,3;
        (!(p:form) (cl:form->bool) (cl':form->bool) 
             (v:num->term).
             ((cl':form->bool) IN (hyps:(form->bool)->bool) /\
              (cl:form->bool) =
              (IMAGE:(form->form)->(form->bool)->form->bool)
              ((formsubst:(num->term)->form->form) (v:num->term))
              (cl':form->bool)) /\
             (p:form) = (interp:(form->bool)->form) (cl:form->bool)
             ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                 ((interp:(form->bool)->form)
                 ((IMAGE:(form->form)->(form->bool)->form->bool)
                  ((formsubst:(num->term)->form->form) (v:num->term))
                 (cl':form->bool))))
        ==> (!(p:form) (v:num->term) (p':form) (x:form->bool).
                 ((!(x:num).
                       (v:num->term) (x:num) IN
                       (herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (hyps:(form->bool)->bool)))) /\
                  (p':form) =
                  (interp:(form->bool)->form) (x:form->bool) /\
                  (x:form->bool) IN (hyps:(form->bool)->bool)) /\
                 (p:form) =
                 (formsubst:(num->term)->form->form) (v:num->term)
                 (p':form)
                 ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                     ((formsubst:(num->term)->form->form) (v:num->term)
                     ((interp:(form->bool)->form) (x:form->bool)))) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [PHOLDS_INTERP_IMAGE]),4,3,10;
        (!(p:form).
             (p:form) IN
             {(interp:(form->bool)->form) (cl:form->bool) | 
             (cl:form->bool) IN
             {(IMAGE:(form->form)->(form->bool)->form->bool)
              ((formsubst:(num->term)->form->form) (v':num->term))
              (cl:form->bool) | (cl:form->bool),(v':num->term) | 
             (cl:form->bool) IN
             (hyps:(form->bool)->bool)}}
             ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                 (p:form))
        ==> (!(p:form).
                 (p:form) IN
                 {(formsubst:(num->term)->form->form) (v':num->term)
                  (p:form) | (!(x:num).
                                  (v':num->term) (x:num) IN
                                  (herbase:(num#num->bool)->term->bool)
                                  ((functions:(form->bool)->num#num->bool)
                                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                   (interp:(form->bool)->form)
                                  (hyps:(form->bool)->bool)))) /\
                             (p:form) IN
                             (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                             (hyps:(form->bool)->bool)}
                 ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                     (p:form)) [12] by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [IN_ELIM_THM;
  LEFT_IMP_EXISTS_THM;
  LEFT_AND_EXISTS_THM;
  RIGHT_AND_EXISTS_THM;
  IN_IMAGE]),4,3,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [psatisfies]),4,3,12;
      !(v:form->bool).
          (!(p:form).
               (p:form) IN
               {(interp:(form->bool)->form) (cl:form->bool) | 
               (cl:form->bool) IN
               {(IMAGE:(form->form)->(form->bool)->form->bool)
                ((formsubst:(num->term)->form->form) (v':num->term))
                (cl:form->bool) | (cl:form->bool),
               (v':num->term) | (cl:form->bool) IN
                                (hyps:(form->bool)->bool)}}
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (p:form))
          ==> (v:form->bool) psatisfies
              {(formsubst:(num->term)->form->form) (v':num->term)
               (p:form) | (!(x:num).
                               (v':num->term) (x:num) IN
                               (herbase:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (hyps:(form->bool)->bool)))) /\
                          (p:form) IN
                          (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                          (hyps:(form->bool)->bool)} [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "d:form->bool")),4,3,9;
      (?(v:form->bool).
           !(p:form).
               (p:form) IN
               {(interp:(form->bool)->form) (cl:form->bool) | 
               (cl:form->bool) IN
               {(IMAGE:(form->form)->(form->bool)->form->bool)
                ((formsubst:(num->term)->form->form) (v':num->term))
                (cl:form->bool) | (cl:form->bool),
               (v':num->term) | (cl:form->bool) IN
                                (hyps:(form->bool)->bool)}}
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (p:form))
      ==> (?(d:form->bool).
               (d:form->bool) psatisfies
               {(formsubst:(num->term)->form->form) (v':num->term)
                (p:form) | (!(x:num).
                                (v':num->term) (x:num) IN
                                (herbase:(num#num->bool)->term->bool)
                                ((functions:(form->bool)->num#num->bool)
                                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                 (interp:(form->bool)->form)
                                (hyps:(form->bool)->bool)))) /\
                           (p:form) IN
                           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                           (hyps:(form->bool)->bool)}) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,13;
      ~(?(v:form->bool).
            !(p:form).
                (p:form) IN
                {(interp:(form->bool)->form) (cl:form->bool) | 
                (cl:form->bool) IN
                {(IMAGE:(form->form)->(form->bool)->form->bool)
                 ((formsubst:(num->term)->form->form) (v':num->term))
                 (cl:form->bool) | (cl:form->bool),
                (v':num->term) | (cl:form->bool) IN
                                 (hyps:(form->bool)->bool)}}
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (p:form)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC th)
       (MATCH_MP_TAC (TAUT (parse_term "(b ==> a) ==> ~a ==> ~b"))))),4,3,8,14;
      ~(psatisfiable:(form->bool)->bool)
       {(interp:(form->bool)->form) (cl:form->bool) | 
       (cl:form->bool) IN
       {(IMAGE:(form->form)->(form->bool)->form->bool)
        ((formsubst:(num->term)->form->form) (v':num->term))
        (cl:form->bool) | (cl:form->bool),
       (v':num->term) | (cl:form->bool) IN (hyps:(form->bool)->bool)}} [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [psatisfiable]),4,3,8,15;
      !(cl:form->bool) (cl':form->bool) (v:num->term).
          (cl':form->bool) IN (hyps:(form->bool)->bool) /\
          (cl:form->bool) =
          (IMAGE:(form->form)->(form->bool)->form->bool)
          ((formsubst:(num->term)->form->form) (v:num->term))
          (cl':form->bool)
          ==> (clause:(form->bool)->bool)
              ((IMAGE:(form->form)->(form->bool)->form->bool)
               ((formsubst:(num->term)->form->form) (v:num->term))
              (cl':form->bool)) [17]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [IMAGE_FORMSUBST_CLAUSE]),4,3,8;
      !(cl:form->bool).
          (cl:form->bool) IN
          {(IMAGE:(form->form)->(form->bool)->form->bool)
           ((formsubst:(num->term)->form->form) (v':num->term))
           (cl:form->bool) | (cl:form->bool),
          (v':num->term) | (cl:form->bool) IN (hyps:(form->bool)->bool)}
          ==> (clause:(form->bool)->bool) (cl:form->bool) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),4,3,8,17;
      !(cl:form->bool).
          (?(cl':form->bool) (v:num->term).
               (cl':form->bool) IN (hyps:(form->bool)->bool) /\
               (cl:form->bool) =
               (IMAGE:(form->form)->(form->bool)->form->bool)
               ((formsubst:(num->term)->form->form) (v:num->term))
               (cl':form->bool))
          ==> (?(cl':form->bool).
                   (resproof:((form->bool)->bool)->(form->bool)->bool)
                   (hyps:(form->bool)->bool)
                   (cl':form->bool) /\
                   (?(i:num->term).
                        (cl:form->bool) =
                        (IMAGE:(form->form)->(form->bool)->form->bool)
                        ((formsubst:(num->term)->form->form)
                        (i:num->term))
                        (cl':form->bool))) [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [resproof_RULES]),4,3,8;
      !(cl:form->bool).
          (cl:form->bool) IN
          {(IMAGE:(form->form)->(form->bool)->form->bool)
           ((formsubst:(num->term)->form->form) (v':num->term))
           (cl:form->bool) | (cl:form->bool),
          (v':num->term) | (cl:form->bool) IN (hyps:(form->bool)->bool)}
          ==> (?(cl':form->bool).
                   (resproof:((form->bool)->bool)->(form->bool)->bool)
                   (hyps:(form->bool)->bool)
                   (cl':form->bool) /\
                   (cl:form->bool) instance_of (cl':form->bool)) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; instance_of; IN_ELIM_THM]),4,3,8,19;
      !(p:form) (A':form->bool) (B':form->bool).
          (?(cl:form->bool).
               (resproof:((form->bool)->bool)->(form->bool)->bool)
               (hyps:(form->bool)->bool)
               (cl:form->bool) /\
               (A':form->bool) instance_of (cl:form->bool)) /\
          (?(cl:form->bool).
               (resproof:((form->bool)->bool)->(form->bool)->bool)
               (hyps:(form->bool)->bool)
               (cl:form->bool) /\
               (B':form->bool) instance_of (cl:form->bool)) /\
          (p:form) IN (A':form->bool) /\
          (~~ :form->form) (p:form) IN (B':form->bool)
          ==> (?(cl:form->bool).
                   (resproof:((form->bool)->bool)->(form->bool)->bool)
                   (hyps:(form->bool)->bool)
                   (cl:form->bool) /\
                   (resolve:form->(form->bool)->(form->bool)->form->bool)
                   (p:form)
                   (A':form->bool)
                   (B':form->bool) instance_of
                   (cl:form->bool)) [21]
      proof
        let p be form;
        let A' B' be form->bool;
        !(A:form->bool).
            (A':form->bool) instance_of (A:form->bool)
            ==> (resproof:((form->bool)->bool)->(form->bool)->bool)
                (hyps:(form->bool)->bool)
                (A:form->bool)
            ==> (?(cl:form->bool).
                     (resproof:((form->bool)->bool)->(form->bool)->bool)
                     (hyps:(form->bool)->bool)
                     (cl:form->bool) /\
                     (B':form->bool) instance_of (cl:form->bool)) /\
                (p:form) IN (A':form->bool) /\
                (~~ :form->form) (p:form) IN (B':form->bool)
            ==> (?(cl:form->bool).
                     (resproof:((form->bool)->bool)->(form->bool)->bool)
                     (hyps:(form->bool)->bool)
                     (cl:form->bool) /\
                     (resolve:form->(form->bool)->(form->bool)->form->bool)
                     (p:form)
                     (A':form->bool)
                     (B':form->bool) instance_of
                     (cl:form->bool)) [22]
        proof
          let A be form->bool;
          assume (A':form->bool) instance_of (A:form->bool) [23];
          assume (resproof:((form->bool)->bool)->(form->bool)->bool)
                 (hyps:(form->bool)->bool)
                 (A:form->bool) [24];
          !(B:form->bool).
              (~~ :form->form) (p:form) IN (B':form->bool)
              ==> (p:form) IN (A':form->bool)
              ==> (B':form->bool) instance_of (B:form->bool)
              ==> (resproof:((form->bool)->bool)->(form->bool)->bool)
                  (hyps:(form->bool)->bool)
                  (B:form->bool)
              ==> (?(cl:form->bool).
                       (resproof:((form->bool)->bool)->(form->bool)->bool)
                       (hyps:(form->bool)->bool)
                       (cl:form->bool) /\
                       (resolve:form->(form->bool)->(form->bool)->form->bool)
                       (p:form)
                       (A':form->bool)
                       (B':form->bool) instance_of
                       (cl:form->bool)) [25]
          proof
            let B be form->bool;
            assume (~~ :form->form) (p:form) IN (B':form->bool) [26];
            assume (p:form) IN (A':form->bool) [27];
            assume (B':form->bool) instance_of (B:form->bool) [28];
            assume (resproof:((form->bool)->bool)->(form->bool)->bool)
                   (hyps:(form->bool)->bool)
                   (B:form->bool) [29];
            (((!) :((form->bool)->bool)->bool)
             (\(C :form->bool).
              ((((==>) :bool->bool->bool)
                ((((=) :(form->bool)->(form->bool)->bool)
                  (((IMAGE :(form->form)->(form->bool)->form->bool)
                    ((formsubst :(num->term)->form->form)
                     (((rename :(form->bool)->(num->bool)->num->term)
                       (B :form->bool))
                      ((FVS :(form->bool)->num->bool) (A :form->bool)))))
                   (B :form->bool))) (C :form->bool)))
               ((((==>) :bool->bool->bool)
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((clause :(form->bool)->bool) (A :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((clause :(form->bool)->bool) (C :form->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((=) :(num->bool)->(num->bool)->bool)
                         ((((INTER) :(num->bool)->(num->bool)->num->bool)
                           ((FVS :(form->bool)->num->bool)
                            (A :form->bool)))
                          ((FVS :(form->bool)->num->bool)
                           (C :form->bool)))) (EMPTY :num->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((instance_of) :(form->bool)->(form->bool)->bool)
                          (A' :form->bool)) (A :form->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((instance_of) :(form->bool)->(form->bool)->bool)
                           (B' :form->bool)) (C :form->bool)))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :form->(form->bool)->bool) (p :form))
                           (A' :form->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :form->(form->bool)->bool)
                             ((~~ :form->form) (p :form)))
                            (B' :form->bool)))
                          ((((=) :(form->bool)->(form->bool)->bool)
                            ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                               (p :form)) (A' :form->bool))
                             (B' :form->bool)))
                           ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                              (p :form)) (A' :form->bool))
                            (B' :form->bool)))))))))))
                  (((?) :((form->bool)->bool)->bool)
                   (\(A1 :form->bool).
                    (((?) :((form->bool)->bool)->bool)
                     (\(B1 :form->bool).
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(form->bool)->(form->bool)->bool)
                          (A1 :form->bool)) (A :form->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(form->bool)->(form->bool)->bool)
                           (B1 :form->bool)) (C :form->bool)))
                        ((((/\) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :(form->bool)->(form->bool)->bool)
                             (A1 :form->bool)) (EMPTY :form->bool))))
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :(form->bool)->(form->bool)->bool)
                              (B1 :form->bool)) (EMPTY :form->bool))))
                          ((((/\) :bool->bool->bool)
                            (((?) :((num->term)->bool)->bool)
                             (\(i :num->term).
                              (((Unifies :(num->term)->(form->bool)->bool)
                                (i :num->term))
                               ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                 (A1 :form->bool))
                                ((GSPEC :(form->bool)->form->bool)
                                 (\(v :form).
                                  (((?) :(form->bool)->bool)
                                   (\(l :form).
                                    ((((SETSPEC :form->bool->form->bool)
                                       (v :form))
                                      ((((IN) :form->(form->bool)->bool)
                                        (l :form)) (B1 :form->bool)))
                                     ((~~ :form->form) (l :form))))))))))))
                           (((!) :((num->term)->bool)->bool)
                            (\(j :num->term).
                             ((((==>) :bool->bool->bool)
                               (((ismgu :(form->bool)->(num->term)->bool)
                                 ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                   (A1 :form->bool))
                                  ((GSPEC :(form->bool)->form->bool)
                                   (\(v :form).
                                    (((?) :(form->bool)->bool)
                                     (\(l :form).
                                      ((((SETSPEC :form->bool->form->bool)
                                         (v :form))
                                        ((((IN) :form->(form->bool)->bool)
                                          (l :form)) (B1 :form->bool)))
                                       ((~~ :form->form) (l :form)))))))))
                                (j :num->term)))
                              ((((instance_of) :(form->bool)->(form->bool)->bool)
                                ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                   (p :form)) (A' :form->bool))
                                 (B' :form->bool)))
                               (((IMAGE :(form->form)->(form->bool)->form->bool)
                                 ((formsubst :(num->term)->form->form)
                                  (j :num->term)))
                                ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                  ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                    (A :form->bool)) (A1 :form->bool)))
                                 ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                   (C :form->bool)) (B1 :form->bool)))))))))))))))))))
                (((?) :((form->bool)->bool)->bool)
                 (\(cl :form->bool).
                  ((((/\) :bool->bool->bool)
                    (((resproof :((form->bool)->bool)->(form->bool)->bool)
                      (hyps :(form->bool)->bool)) (cl :form->bool)))
                   ((((instance_of) :(form->bool)->(form->bool)->bool)
                     ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                        (p :form)) (A' :form->bool)) (B' :form->bool)))
                    (cl :form->bool))))))))) [30]
            proof
              let C be form->bool;
              assume (IMAGE:(form->form)->(form->bool)->form->bool)
                     ((formsubst:(num->term)->form->form)
                     ((rename:(form->bool)->(num->bool)->num->term)
                      (B:form->bool)
                     ((FVS:(form->bool)->num->bool) (A:form->bool))))
                     (B:form->bool) =
                     (C:form->bool) [31];
              (FINITE:(num->bool)->bool)
              ((FVS:(form->bool)->num->bool) (A:form->bool)) /\
              (clause:(form->bool)->bool) (B:form->bool) [32]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FVS_CLAUSE_FINITE; RESPROOF_CLAUSE]),4,3,8,24,23,29,28,27,26,31;
              ((((==>) :bool->bool->bool)
                ((((=) :(num->bool)->(num->bool)->bool)
                  ((((INTER) :(num->bool)->(num->bool)->num->bool)
                    ((FVS :(form->bool)->num->bool) (C :form->bool)))
                   ((FVS :(form->bool)->num->bool) (A :form->bool))))
                 (EMPTY :num->bool)))
               ((((==>) :bool->bool->bool)
                 (((?) :((num->term)->bool)->bool)
                  (\(j :num->term).
                   ((((/\) :bool->bool->bool)
                     ((((=) :(term->term)->(term->term)->bool)
                       ((((o) :(term->term)->(term->term)->term->term)
                         ((termsubst :(num->term)->term->term)
                          (j :num->term)))
                        ((termsubst :(num->term)->term->term)
                         (((rename :(form->bool)->(num->bool)->num->term)
                           (B :form->bool))
                          ((FVS :(form->bool)->num->bool)
                           (A :form->bool)))))) (I :term->term)))
                    ((((=) :(term->term)->(term->term)->bool)
                      ((((o) :(term->term)->(term->term)->term->term)
                        ((termsubst :(num->term)->term->term)
                         (((rename :(form->bool)->(num->bool)->num->term)
                           (B :form->bool))
                          ((FVS :(form->bool)->num->bool)
                           (A :form->bool)))))
                       ((termsubst :(num->term)->term->term)
                        (j :num->term)))) (I :term->term))))))
                ((((==>) :bool->bool->bool)
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((clause :(form->bool)->bool) (A :form->bool)))
                     ((((/\) :bool->bool->bool)
                       ((clause :(form->bool)->bool) (C :form->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((=) :(num->bool)->(num->bool)->bool)
                          ((((INTER) :(num->bool)->(num->bool)->num->bool)
                            ((FVS :(form->bool)->num->bool)
                             (A :form->bool)))
                           ((FVS :(form->bool)->num->bool)
                            (C :form->bool)))) (EMPTY :num->bool)))
                       ((((instance_of) :(form->bool)->(form->bool)->bool)
                         (B' :form->bool)) (C :form->bool))))))
                   (((?) :((form->bool)->bool)->bool)
                    (\(A1 :form->bool).
                     (((?) :((form->bool)->bool)->bool)
                      (\(B1 :form->bool).
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(form->bool)->(form->bool)->bool)
                           (A1 :form->bool)) (A :form->bool)))
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(form->bool)->(form->bool)->bool)
                            (B1 :form->bool)) (C :form->bool)))
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :(form->bool)->(form->bool)->bool)
                              (A1 :form->bool)) (EMPTY :form->bool))))
                          ((((/\) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :(form->bool)->(form->bool)->bool)
                               (B1 :form->bool)) (EMPTY :form->bool))))
                           ((((/\) :bool->bool->bool)
                             (((?) :((num->term)->bool)->bool)
                              (\(i :num->term).
                               (((Unifies :(num->term)->(form->bool)->bool)
                                 (i :num->term))
                                ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                  (A1 :form->bool))
                                 ((GSPEC :(form->bool)->form->bool)
                                  (\(v :form).
                                   (((?) :(form->bool)->bool)
                                    (\(l :form).
                                     ((((SETSPEC :form->bool->form->bool)
                                        (v :form))
                                       ((((IN) :form->(form->bool)->bool)
                                         (l :form)) (B1 :form->bool)))
                                      ((~~ :form->form) (l :form))))))))))))
                            (((!) :((num->term)->bool)->bool)
                             (\(j :num->term).
                              ((((==>) :bool->bool->bool)
                                (((ismgu :(form->bool)->(num->term)->bool)
                                  ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                    (A1 :form->bool))
                                   ((GSPEC :(form->bool)->form->bool)
                                    (\(v :form).
                                     (((?) :(form->bool)->bool)
                                      (\(l :form).
                                       ((((SETSPEC :form->bool->form->bool)
                                          (v :form))
                                         ((((IN) :form->(form->bool)->bool)
                                           (l :form)) (B1 :form->bool)))
                                        ((~~ :form->form) (l :form)))))))))
                                 (j :num->term)))
                               ((((instance_of) :(form->bool)->(form->bool)->bool)
                                 ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                    (p :form)) (A' :form->bool))
                                  (B' :form->bool)))
                                (((IMAGE :(form->form)->(form->bool)->form->bool)
                                  ((formsubst :(num->term)->form->form)
                                   (j :num->term)))
                                 ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                   ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                     (A :form->bool)) (A1 :form->bool)))
                                  ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                    (C :form->bool)) (B1 :form->bool)))))))))))))))))))
                 (((?) :((form->bool)->bool)->bool)
                  (\(cl :form->bool).
                   ((((/\) :bool->bool->bool)
                     (((resproof :((form->bool)->bool)->(form->bool)->bool)
                       (hyps :(form->bool)->bool)) (cl :form->bool)))
                    ((((instance_of) :(form->bool)->(form->bool)->bool)
                      ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                         (p :form)) (A' :form->bool)) (B' :form->bool)))
                     (cl :form->bool)))))))) [33]
              proof
                assume (FVS:(form->bool)->num->bool) (C:form->bool) INTER
                       (FVS:(form->bool)->num->bool) (A:form->bool) =
                       {} [34];
                (((!) :((num->term)->bool)->bool)
                 (\(j :num->term).
                  ((((==>) :bool->bool->bool)
                    (((!) :(term->bool)->bool)
                     (\(x :term).
                      ((((=) :term->term->bool)
                        (((termsubst :(num->term)->term->term)
                          (j :num->term))
                         (((termsubst :(num->term)->term->term)
                           (((rename :(form->bool)->(num->bool)->num->term)
                             (B :form->bool))
                            ((FVS :(form->bool)->num->bool)
                             (A :form->bool)))) (x :term)))) (x :term)))))
                   ((((==>) :bool->bool->bool)
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((clause :(form->bool)->bool) (A :form->bool)))
                        ((((/\) :bool->bool->bool)
                          ((clause :(form->bool)->bool)
                           (C :form->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((=) :(num->bool)->(num->bool)->bool)
                             ((((INTER) :(num->bool)->(num->bool)->num->bool)
                               ((FVS :(form->bool)->num->bool)
                                (A :form->bool)))
                              ((FVS :(form->bool)->num->bool)
                               (C :form->bool)))) (EMPTY :num->bool)))
                          ((((instance_of) :(form->bool)->(form->bool)->bool)
                            (B' :form->bool)) (C :form->bool))))))
                      (((?) :((form->bool)->bool)->bool)
                       (\(A1 :form->bool).
                        (((?) :((form->bool)->bool)->bool)
                         (\(B1 :form->bool).
                          ((((/\) :bool->bool->bool)
                            ((((SUBSET) :(form->bool)->(form->bool)->bool)
                              (A1 :form->bool)) (A :form->bool)))
                           ((((/\) :bool->bool->bool)
                             ((((SUBSET) :(form->bool)->(form->bool)->bool)
                               (B1 :form->bool)) (C :form->bool)))
                            ((((/\) :bool->bool->bool)
                              (((~) :bool->bool)
                               ((((=) :(form->bool)->(form->bool)->bool)
                                 (A1 :form->bool)) (EMPTY :form->bool))))
                             ((((/\) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :(form->bool)->(form->bool)->bool)
                                  (B1 :form->bool))
                                 (EMPTY :form->bool))))
                              ((((/\) :bool->bool->bool)
                                (((?) :((num->term)->bool)->bool)
                                 (\(i :num->term).
                                  (((Unifies :(num->term)->(form->bool)->bool)
                                    (i :num->term))
                                   ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                     (A1 :form->bool))
                                    ((GSPEC :(form->bool)->form->bool)
                                     (\(v :form).
                                      (((?) :(form->bool)->bool)
                                       (\(l :form).
                                        ((((SETSPEC :form->bool->form->bool)
                                           (v :form))
                                          ((((IN) :form->(form->bool)->bool)
                                            (l :form))
                                           (B1 :form->bool)))
                                         ((~~ :form->form) (l :form))))))))))))
                               (((!) :((num->term)->bool)->bool)
                                (\(j :num->term).
                                 ((((==>) :bool->bool->bool)
                                   (((ismgu :(form->bool)->(num->term)->bool)
                                     ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                       (A1 :form->bool))
                                      ((GSPEC :(form->bool)->form->bool)
                                       (\(v :form).
                                        (((?) :(form->bool)->bool)
                                         (\(l :form).
                                          ((((SETSPEC :form->bool->form->bool)
                                             (v :form))
                                            ((((IN) :form->(form->bool)->bool)
                                              (l :form))
                                             (B1 :form->bool)))
                                           ((~~ :form->form) (l :form)))))))))
                                    (j :num->term)))
                                  ((((instance_of) :(form->bool)->(form->bool)->bool)
                                    ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                       (p :form)) (A' :form->bool))
                                     (B' :form->bool)))
                                   (((IMAGE :(form->form)->(form->bool)->form->bool)
                                     ((formsubst :(num->term)->form->form)
                                      (j :num->term)))
                                    ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                      ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                        (A :form->bool))
                                       (A1 :form->bool)))
                                     ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                       (C :form->bool))
                                      (B1 :form->bool)))))))))))))))))))
                    (((?) :((form->bool)->bool)->bool)
                     (\(cl :form->bool).
                      ((((/\) :bool->bool->bool)
                        (((resproof :((form->bool)->bool)->(form->bool)->bool)
                          (hyps :(form->bool)->bool)) (cl :form->bool)))
                       ((((instance_of) :(form->bool)->(form->bool)->bool)
                         ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                            (p :form)) (A' :form->bool))
                          (B' :form->bool))) (cl :form->bool))))))))) [35]
                proof
                  let j be num->term;
                  assume !(x:term).
                             (termsubst:(num->term)->term->term)
                             (j:num->term)
                             ((termsubst:(num->term)->term->term)
                              ((rename:(form->bool)->(num->bool)->num->term)
                               (B:form->bool)
                              ((FVS:(form->bool)->num->bool)
                              (A:form->bool)))
                             (x:term)) =
                             (x:term) [36];
                  (clause:(form->bool)->bool) (A:form->bool) [37]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESPROOF_CLAUSE]),4,3,8,24,23,29,28,27,26,31,34,36;
                  (clause:(form->bool)->bool) (C:form->bool) [38]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IMAGE_FORMSUBST_CLAUSE; RESPROOF_CLAUSE]),4,3,8,24,23,29,28,27,26,31,34,36;
                  (FVS:(form->bool)->num->bool) (A:form->bool) INTER
                  (FVS:(form->bool)->num->bool) (C:form->bool) =
                  {} [39]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [INTER_COMM]),4,3,8,24,23,29,28,27,26,31,34,36,34;
                  !(k:num->term).
                      ?(i:num->term).
                          (IMAGE:(form->form)->(form->bool)->form->bool)
                          ((formsubst:(num->term)->form->form)
                          (k:num->term))
                          (B:form->bool) =
                          (IMAGE:(form->form)->(form->bool)->form->bool)
                          ((formsubst:(num->term)->form->form)
                          (i:num->term))
                          (C:form->bool) [40]
                  proof
                    let k be num->term;
                    !(v:num).
                        (termsubst:(num->term)->term->term)
                        (k:num->term)
                        ((V:num->term) (v:num)) =
                        ((termsubst:(num->term)->term->term)
                         ((termsubst:(num->term)->term->term)
                          (k:num->term) o
                          (j:num->term)) o
                         (termsubst:(num->term)->term->term)
                         ((rename:(form->bool)->(num->bool)->num->term)
                          (B:form->bool)
                         ((FVS:(form->bool)->num->bool) (A:form->bool))))
                        ((V:num->term) (v:num)) [41]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [termsubst; GSYM TERMSUBST_TERMSUBST; o_THM]),4,3,8,24,23,29,27,26,31,34,36;
                    !(l:(term)list).
                        (ALL:(term->bool)->(term)list->bool)
                        (\(x:term).
                             (termsubst:(num->term)->term->term)
                             (k:num->term)
                             (x:term) =
                             (termsubst:(num->term)->term->term)
                             ((termsubst:(num->term)->term->term)
                              (k:num->term) o
                              (j:num->term))
                             ((termsubst:(num->term)->term->term)
                              ((rename:(form->bool)->(num->bool)->num->term)
                               (B:form->bool)
                              ((FVS:(form->bool)->num->bool)
                              (A:form->bool)))
                             (x:term)))
                        (l:(term)list)
                        ==> (MAP:(term->term)->(term)list->(term)list)
                            ((termsubst:(num->term)->term->term)
                            (k:num->term))
                            (l:(term)list) =
                            (MAP:(term->term)->(term)list->(term)list)
                            ((termsubst:(num->term)->term->term)
                             ((termsubst:(num->term)->term->term)
                              (k:num->term) o
                              (j:num->term)) o
                             (termsubst:(num->term)->term->term)
                             ((rename:(form->bool)->(num->bool)->num->term)
                              (B:form->bool)
                             ((FVS:(form->bool)->num->bool)
                             (A:form->bool))))
                            (l:(term)list) [42]
                    proof
                      let l be (term)list;
                      assume (ALL:(term->bool)->(term)list->bool)
                             (\(x:term).
                              (termsubst:(num->term)->term->term)
                              (k:num->term)
                              (x:term) =
                              (termsubst:(num->term)->term->term)
                              ((termsubst:(num->term)->term->term)
                               (k:num->term) o
                               (j:num->term))
                              ((termsubst:(num->term)->term->term)
                               ((rename:(form->bool)->(num->bool)->num->term)
                                (B:form->bool)
                               ((FVS:(form->bool)->num->bool)
                               (A:form->bool)))
                              (x:term)))
                             (l:(term)list) [43];
                      (ALL:(term->bool)->(term)list->bool)
                      (\(x:term).
                           (termsubst:(num->term)->term->term)
                           (k:num->term)
                           (x:term) =
                           ((termsubst:(num->term)->term->term)
                            ((termsubst:(num->term)->term->term)
                             (k:num->term) o
                             (j:num->term)) o
                            (termsubst:(num->term)->term->term)
                            ((rename:(form->bool)->(num->bool)->num->term)
                             (B:form->bool)
                            ((FVS:(form->bool)->num->bool)
                            (A:form->bool))))
                           (x:term))
                      (l:(term)list) [44]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [o_THM]),4,3,8,24,23,29,27,26,31,34,36,43;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MAP_EQ),4,3,8,24,23,29,27,26,31,34,36,43,44;
                    !(s:num) (l:(term)list).
                        (ALL:(term->bool)->(term)list->bool)
                        (\(x:term).
                             (termsubst:(num->term)->term->term)
                             (k:num->term)
                             (x:term) =
                             ((termsubst:(num->term)->term->term)
                              ((termsubst:(num->term)->term->term)
                               (k:num->term) o
                               (j:num->term)) o
                              (termsubst:(num->term)->term->term)
                              ((rename:(form->bool)->(num->bool)->num->term)
                               (B:form->bool)
                              ((FVS:(form->bool)->num->bool)
                              (A:form->bool))))
                             (x:term))
                        (l:(term)list)
                        ==> (termsubst:(num->term)->term->term)
                            (k:num->term)
                            ((Fn:num->(term)list->term) (s:num)
                            (l:(term)list)) =
                            ((termsubst:(num->term)->term->term)
                             ((termsubst:(num->term)->term->term)
                              (k:num->term) o
                              (j:num->term)) o
                             (termsubst:(num->term)->term->term)
                             ((rename:(form->bool)->(num->bool)->num->term)
                              (B:form->bool)
                             ((FVS:(form->bool)->num->bool)
                             (A:form->bool))))
                            ((Fn:num->(term)list->term) (s:num)
                            (l:(term)list)) [45]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [termsubst; term_INJ; o_THM; GSYM MAP_o]),4,3,8,24,23,29,27,26,31,34,36,42;
                    (!(v:num).
                         (termsubst:(num->term)->term->term)
                         (k:num->term)
                         ((V:num->term) (v:num)) =
                         ((termsubst:(num->term)->term->term)
                          ((termsubst:(num->term)->term->term)
                           (k:num->term) o
                           (j:num->term)) o
                          (termsubst:(num->term)->term->term)
                          ((rename:(form->bool)->(num->bool)->num->term)
                           (B:form->bool)
                          ((FVS:(form->bool)->num->bool)
                          (A:form->bool))))
                         ((V:num->term) (v:num))) /\
                    (!(s:num) (l:(term)list).
                         (ALL:(term->bool)->(term)list->bool)
                         (\(x:term).
                              (termsubst:(num->term)->term->term)
                              (k:num->term)
                              (x:term) =
                              ((termsubst:(num->term)->term->term)
                               ((termsubst:(num->term)->term->term)
                                (k:num->term) o
                                (j:num->term)) o
                               (termsubst:(num->term)->term->term)
                               ((rename:(form->bool)->(num->bool)->num->term)
                                (B:form->bool)
                               ((FVS:(form->bool)->num->bool)
                               (A:form->bool))))
                              (x:term))
                         (l:(term)list)
                         ==> (termsubst:(num->term)->term->term)
                             (k:num->term)
                             ((Fn:num->(term)list->term) (s:num)
                             (l:(term)list)) =
                             ((termsubst:(num->term)->term->term)
                              ((termsubst:(num->term)->term->term)
                               (k:num->term) o
                               (j:num->term)) o
                              (termsubst:(num->term)->term->term)
                              ((rename:(form->bool)->(num->bool)->num->term)
                               (B:form->bool)
                              ((FVS:(form->bool)->num->bool)
                              (A:form->bool))))
                             ((Fn:num->(term)list->term) (s:num)
                             (l:(term)list))) [46]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,8,24,23,29,27,26,31,34,36,41,45;
                    !(x:term).
                        (termsubst:(num->term)->term->term)
                        (k:num->term)
                        (x:term) =
                        ((termsubst:(num->term)->term->term)
                         ((termsubst:(num->term)->term->term)
                          (k:num->term) o
                          (j:num->term)) o
                         (termsubst:(num->term)->term->term)
                         ((rename:(form->bool)->(num->bool)->num->term)
                          (B:form->bool)
                         ((FVS:(form->bool)->num->bool) (A:form->bool))))
                        (x:term) [47]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC term_INDUCT),4,3,8,24,23,29,27,26,31,34,36,46;
                    (termsubst:(num->term)->term->term) (k:num->term) =
                    (termsubst:(num->term)->term->term)
                    ((termsubst:(num->term)->term->term) (k:num->term) o
                     (j:num->term)) o
                    (termsubst:(num->term)->term->term)
                    ((rename:(form->bool)->(num->bool)->num->term)
                     (B:form->bool)
                    ((FVS:(form->bool)->num->bool) (A:form->bool))) [48]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),4,3,8,24,23,29,27,26,31,34,36,47;
                    (!(p:form).
                         (qfree:form->bool) (p:form)
                         ==> (formsubst:(num->term)->form->form)
                             (k:num->term)
                             (p:form) =
                             (formsubst:(num->term)->form->form)
                             ((termsubst:(num->term)->term->term)
                              (k:num->term) o
                              (j:num->term))
                             ((formsubst:(num->term)->form->form)
                              ((rename:(form->bool)->(num->bool)->num->term)
                               (B:form->bool)
                              ((FVS:(form->bool)->num->bool)
                              (A:form->bool)))
                             (p:form)))
                    ==> (!(x:form).
                             (?(x':form).
                                  (x:form) =
                                  (formsubst:(num->term)->form->form)
                                  (k:num->term)
                                  (x':form) /\
                                  (x':form) IN (B:form->bool)) =
                             (?(x':form).
                                  (x:form) =
                                  (formsubst:(num->term)->form->form)
                                  ((termsubst:(num->term)->term->term)
                                   (k:num->term) o
                                   (j:num->term))
                                  ((formsubst:(num->term)->form->form)
                                   ((rename:(form->bool)->(num->bool)->num->term)
                                    (B:form->bool)
                                   ((FVS:(form->bool)->num->bool)
                                   (A:form->bool)))
                                  (x':form)) /\
                                  (x':form) IN (B:form->bool))) [49]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESPROOF_CLAUSE; clause; QFREE_LITERAL]),4,3,8,24,23,29,27,26,31,34,36;
                    (!(p:form).
                         (qfree:form->bool) (p:form)
                         ==> (formsubst:(num->term)->form->form)
                             (k:num->term)
                             (p:form) =
                             (formsubst:(num->term)->form->form)
                             ((termsubst:(num->term)->term->term)
                              (k:num->term) o
                              (j:num->term))
                             ((formsubst:(num->term)->form->form)
                              ((rename:(form->bool)->(num->bool)->num->term)
                               (B:form->bool)
                              ((FVS:(form->bool)->num->bool)
                              (A:form->bool)))
                             (p:form)))
                    ==> (IMAGE:(form->form)->(form->bool)->form->bool)
                        ((formsubst:(num->term)->form->form)
                        (k:num->term))
                        (B:form->bool) =
                        (IMAGE:(form->form)->(form->bool)->form->bool)
                        ((formsubst:(num->term)->form->form)
                         ((termsubst:(num->term)->term->term)
                          (k:num->term) o
                          (j:num->term)) o
                         (formsubst:(num->term)->form->form)
                         ((rename:(form->bool)->(num->bool)->num->term)
                          (B:form->bool)
                         ((FVS:(form->bool)->num->bool) (A:form->bool))))
                        (B:form->bool) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; o_THM]),4,3,8,24,23,29,27,26,31,34,36,49;
                    (termsubst:(num->term)->term->term) (k:num->term) =
                    (termsubst:(num->term)->term->term)
                    ((termsubst:(num->term)->term->term) (k:num->term) o
                     (j:num->term)) o
                    (termsubst:(num->term)->term->term)
                    ((rename:(form->bool)->(num->bool)->num->term)
                     (B:form->bool)
                    ((FVS:(form->bool)->num->bool) (A:form->bool)))
                    ==> (IMAGE:(form->form)->(form->bool)->form->bool)
                        ((formsubst:(num->term)->form->form)
                        (k:num->term))
                        (B:form->bool) =
                        (IMAGE:(form->form)->(form->bool)->form->bool)
                        ((formsubst:(num->term)->form->form)
                         ((termsubst:(num->term)->term->term)
                          (k:num->term) o
                          (j:num->term)) o
                         (formsubst:(num->term)->form->form)
                         ((rename:(form->bool)->(num->bool)->num->term)
                          (B:form->bool)
                         ((FVS:(form->bool)->num->bool) (A:form->bool))))
                        (B:form->bool) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM FORMSUBST_TERMSUBST_LEMMA]),4,3,8,24,23,29,27,26,31,34,36,50;
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form) (k:num->term))
                    (B:form->bool) =
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((formsubst:(num->term)->form->form)
                     ((termsubst:(num->term)->term->term) (k:num->term) o
                      (j:num->term)) o
                     (formsubst:(num->term)->form->form)
                     ((rename:(form->bool)->(num->bool)->num->term)
                      (B:form->bool)
                     ((FVS:(form->bool)->num->bool) (A:form->bool))))
                    (B:form->bool) [52] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "termsubst k = termsubst (termsubst k o j) o termsubst (rename B (FVS A))")
  MP_TAC),4,3,8,24,23,29,27,26,31,34,36,48,51;
                    ?(i:num->term).
                        (IMAGE:(form->form)->(form->bool)->form->bool)
                        ((formsubst:(num->term)->form->form)
                        (k:num->term))
                        (B:form->bool) =
                        (IMAGE:(form->form)->(form->bool)->form->bool)
                        ((formsubst:(num->term)->form->form)
                         (i:num->term) o
                         (formsubst:(num->term)->form->form)
                         ((rename:(form->bool)->(num->bool)->num->term)
                          (B:form->bool)
                         ((FVS:(form->bool)->num->bool) (A:form->bool))))
                        (B:form->bool) [53]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "termsubst k o (j:num->term)")),4,3,8,24,23,29,27,26,31,34,36,52;
                    ?(i:num->term).
                        (IMAGE:(form->form)->(form->bool)->form->bool)
                        ((formsubst:(num->term)->form->form)
                        (k:num->term))
                        (B:form->bool) =
                        (IMAGE:(form->form)->(form->bool)->form->bool)
                        ((formsubst:(num->term)->form->form)
                        (i:num->term))
                        ((IMAGE:(form->form)->(form->bool)->form->bool)
                         ((formsubst:(num->term)->form->form)
                         ((rename:(form->bool)->(num->bool)->num->term)
                          (B:form->bool)
                         ((FVS:(form->bool)->num->bool) (A:form->bool))))
                        (B:form->bool)) [54]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM IMAGE_o]),4,3,8,24,23,29,27,26,31,34,36,53;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),4,3,8,24,23,29,27,26,31,34,36,54;
                  (?(i:num->term).
                       (B':form->bool) =
                       (IMAGE:(form->form)->(form->bool)->form->bool)
                       ((formsubst:(num->term)->form->form)
                       (i:num->term))
                       (B:form->bool))
                  ==> (?(i:num->term).
                           (B':form->bool) =
                           (IMAGE:(form->form)->(form->bool)->form->bool)
                           ((formsubst:(num->term)->form->form)
                           (i:num->term))
                           (C:form->bool)) [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num->term") SUBST1_TAC)),4,3,8,24,23,29,27,26,31,34,36,40;
                  (B':form->bool) instance_of (B:form->bool)
                  ==> (B':form->bool) instance_of (C:form->bool) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [instance_of]),4,3,8,24,23,29,27,26,31,34,36,55;
                  (B':form->bool) instance_of (C:form->bool) [57]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "B' instance_of B")),4,3,8,24,23,29,28,27,26,31,34,36,56;
                  (clause:(form->bool)->bool) (A:form->bool) /\
                  (clause:(form->bool)->bool) (C:form->bool) /\
                  (FVS:(form->bool)->num->bool) (A:form->bool) INTER
                  (FVS:(form->bool)->num->bool) (C:form->bool) =
                  {} /\
                  (B':form->bool) instance_of (C:form->bool) [58]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),4,3,8,24,23,29,28,27,26,31,34,36,37,38,39,57;
                  (((!) :((form->bool)->bool)->bool)
                   (\(A1 :form->bool).
                    (((!) :((form->bool)->bool)->bool)
                     (\(B1 :form->bool).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(form->bool)->(form->bool)->bool)
                            (A1 :form->bool)) (A :form->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((SUBSET) :(form->bool)->(form->bool)->bool)
                             (B1 :form->bool)) (C :form->bool)))
                          ((((/\) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :(form->bool)->(form->bool)->bool)
                               (A1 :form->bool)) (EMPTY :form->bool))))
                           ((((/\) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :(form->bool)->(form->bool)->bool)
                                (B1 :form->bool)) (EMPTY :form->bool))))
                            ((((/\) :bool->bool->bool)
                              (((?) :((num->term)->bool)->bool)
                               (\(i :num->term).
                                (((Unifies :(num->term)->(form->bool)->bool)
                                  (i :num->term))
                                 ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                   (A1 :form->bool))
                                  ((GSPEC :(form->bool)->form->bool)
                                   (\(v :form).
                                    (((?) :(form->bool)->bool)
                                     (\(l :form).
                                      ((((SETSPEC :form->bool->form->bool)
                                         (v :form))
                                        ((((IN) :form->(form->bool)->bool)
                                          (l :form)) (B1 :form->bool)))
                                       ((~~ :form->form) (l :form))))))))))))
                             (((!) :((num->term)->bool)->bool)
                              (\(j :num->term).
                               ((((==>) :bool->bool->bool)
                                 (((ismgu :(form->bool)->(num->term)->bool)
                                   ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                     (A1 :form->bool))
                                    ((GSPEC :(form->bool)->form->bool)
                                     (\(v :form).
                                      (((?) :(form->bool)->bool)
                                       (\(l :form).
                                        ((((SETSPEC :form->bool->form->bool)
                                           (v :form))
                                          ((((IN) :form->(form->bool)->bool)
                                            (l :form))
                                           (B1 :form->bool)))
                                         ((~~ :form->form) (l :form)))))))))
                                  (j :num->term)))
                                ((((instance_of) :(form->bool)->(form->bool)->bool)
                                  ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                     (p :form)) (A' :form->bool))
                                   (B' :form->bool)))
                                 (((IMAGE :(form->form)->(form->bool)->form->bool)
                                   ((formsubst :(num->term)->form->form)
                                    (j :num->term)))
                                  ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                    ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                      (A :form->bool))
                                     (A1 :form->bool)))
                                   ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                     (C :form->bool)) (B1 :form->bool))))))))))))))
                       (((?) :((form->bool)->bool)->bool)
                        (\(cl :form->bool).
                         ((((/\) :bool->bool->bool)
                           (((resproof :((form->bool)->bool)->(form->bool)->bool)
                             (hyps :(form->bool)->bool))
                            (cl :form->bool)))
                          ((((instance_of) :(form->bool)->(form->bool)->bool)
                            ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                               (p :form)) (A' :form->bool))
                             (B' :form->bool))) (cl :form->bool)))))))))) [59]
                  proof
                    let A1 B1 be form->bool;
                    ((((==>) :bool->bool->bool)
                      (((?) :((num->term)->bool)->bool)
                       (\(i :num->term).
                        (((Unifies :(num->term)->(form->bool)->bool)
                          (i :num->term))
                         ((((UNION) :(form->bool)->(form->bool)->form->bool)
                           (A1 :form->bool))
                          ((GSPEC :(form->bool)->form->bool)
                           (\(v :form).
                            (((?) :(form->bool)->bool)
                             (\(l :form).
                              ((((SETSPEC :form->bool->form->bool)
                                 (v :form))
                                ((((IN) :form->(form->bool)->bool)
                                  (l :form)) (B1 :form->bool)))
                               ((~~ :form->form) (l :form))))))))))))
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :(form->bool)->(form->bool)->bool)
                          (B1 :form->bool)) (EMPTY :form->bool))))
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :(form->bool)->(form->bool)->bool)
                           (A1 :form->bool)) (EMPTY :form->bool))))
                       ((((==>) :bool->bool->bool)
                         ((((SUBSET) :(form->bool)->(form->bool)->bool)
                           (B1 :form->bool)) (C :form->bool)))
                        ((((==>) :bool->bool->bool)
                          ((((SUBSET) :(form->bool)->(form->bool)->bool)
                            (A1 :form->bool)) (A :form->bool)))
                         ((((==>) :bool->bool->bool)
                           (((!) :((num->term)->bool)->bool)
                            (\(j :num->term).
                             ((((==>) :bool->bool->bool)
                               (((ismgu :(form->bool)->(num->term)->bool)
                                 ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                   (A1 :form->bool))
                                  ((GSPEC :(form->bool)->form->bool)
                                   (\(v :form).
                                    (((?) :(form->bool)->bool)
                                     (\(l :form).
                                      ((((SETSPEC :form->bool->form->bool)
                                         (v :form))
                                        ((((IN) :form->(form->bool)->bool)
                                          (l :form)) (B1 :form->bool)))
                                       ((~~ :form->form) (l :form)))))))))
                                (j :num->term)))
                              ((((instance_of) :(form->bool)->(form->bool)->bool)
                                ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                   (p :form)) (A' :form->bool))
                                 (B' :form->bool)))
                               (((IMAGE :(form->form)->(form->bool)->form->bool)
                                 ((formsubst :(num->term)->form->form)
                                  (j :num->term)))
                                ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                  ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                    (A :form->bool)) (A1 :form->bool)))
                                 ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                   (C :form->bool)) (B1 :form->bool)))))))))
                          (((?) :((form->bool)->bool)->bool)
                           (\(cl :form->bool).
                            ((((/\) :bool->bool->bool)
                              (((resproof :((form->bool)->bool)->(form->bool)->bool)
                                (hyps :(form->bool)->bool))
                               (cl :form->bool)))
                             ((((instance_of) :(form->bool)->(form->bool)->bool)
                               ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                  (p :form)) (A' :form->bool))
                                (B' :form->bool))) (cl :form->bool))))))))))) [60]
                    proof
                      assume ?(i:num->term).
                                 (Unifies:(num->term)->(form->bool)->bool)
                                 (i:num->term)
                                 ((A1:form->bool) UNION
                                  {(~~ :form->form) (l:form) | (l:form) IN
                                                               (B1:form->bool)}) [61];
                      assume ~((B1:form->bool) = {}) [62];
                      assume ~((A1:form->bool) = {}) [63];
                      assume (B1:form->bool) SUBSET (C:form->bool) [64];
                      assume (A1:form->bool) SUBSET (A:form->bool) [65];
                      (FINITE:(form->bool)->bool) (A1:form->bool) [66]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESPROOF_CLAUSE; clause; FINITE_SUBSET]),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61;
                      !(x:form).
                          (?(l:form).
                               (l:form) IN (B1:form->bool) /\
                               (x:form) = (~~ :form->form) (l:form)) =
                          (?(x':form).
                               (x:form) = (~~ :form->form) (x':form) /\
                               (x':form) IN (B1:form->bool)) [67]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61;
                      {(~~ :form->form) (l:form) | (l:form) IN
                                                   (B1:form->bool)} =
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      (~~ :form->form)
                      (B1:form->bool) [68]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM]),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61,67;
                      (FINITE:(form->bool)->bool)
                      ((IMAGE:(form->form)->(form->bool)->form->bool)
                       (~~ :form->form)
                      (B1:form->bool)) [69]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESPROOF_CLAUSE; clause; FINITE_SUBSET; FINITE_IMAGE]),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61;
                      (FINITE:(form->bool)->bool)
                      {(~~ :form->form) (l:form) | (l:form) IN
                                                   (B1:form->bool)} [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "{~~l | l IN B1} = IMAGE (~~) B1") SUBST1_TAC),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61,68,69;
                      !(p:form).
                          (p:form) IN (A1:form->bool) \/
                          (?(l:form).
                               (l:form) IN (B1:form->bool) /\
                               (p:form) = (~~ :form->form) (l:form))
                          ==> (qfree:form->bool) (p:form) [71] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [RESPROOF_CLAUSE;
  clause;
  QFREE_LITERAL;
  SUBSET;
  IMAGE_FORMSUBST_CLAUSE;
  QFREE_NEGATE]),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61;
                      !(p:form).
                          (p:form) IN
                          (A1:form->bool) UNION
                          {(~~ :form->form) (l:form) | (l:form) IN
                                                       (B1:form->bool)}
                          ==> (qfree:form->bool) (p:form) [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_ELIM_THM]),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61,71;
                      ((((/\) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((FINITE :(form->bool)->bool)
                           (A1 :form->bool)))
                         ((FINITE :(form->bool)->bool)
                          ((GSPEC :(form->bool)->form->bool)
                           (\(v :form).
                            (((?) :(form->bool)->bool)
                             (\(l :form).
                              ((((SETSPEC :form->bool->form->bool)
                                 (v :form))
                                ((((IN) :form->(form->bool)->bool)
                                  (l :form)) (B1 :form->bool)))
                               ((~~ :form->form) (l :form))))))))))
                       (((!) :(form->bool)->bool)
                        (\(p :form).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :form->(form->bool)->bool)
                             (p :form))
                            ((((UNION) :(form->bool)->(form->bool)->form->bool)
                              (A1 :form->bool))
                             ((GSPEC :(form->bool)->form->bool)
                              (\(v :form).
                               (((?) :(form->bool)->bool)
                                (\(l :form).
                                 ((((SETSPEC :form->bool->form->bool)
                                    (v :form))
                                   ((((IN) :form->(form->bool)->bool)
                                     (l :form)) (B1 :form->bool)))
                                  ((~~ :form->form) (l :form))))))))))
                          ((qfree :form->bool) (p :form)))))) [73]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61,66,70,72;
                      ((((/\) :bool->bool->bool)
                        ((FINITE :(form->bool)->bool)
                         ((((UNION) :(form->bool)->(form->bool)->form->bool)
                           (A1 :form->bool))
                          ((GSPEC :(form->bool)->form->bool)
                           (\(v :form).
                            (((?) :(form->bool)->bool)
                             (\(l :form).
                              ((((SETSPEC :form->bool->form->bool)
                                 (v :form))
                                ((((IN) :form->(form->bool)->bool)
                                  (l :form)) (B1 :form->bool)))
                               ((~~ :form->form) (l :form))))))))))
                       ((((/\) :bool->bool->bool)
                         (((!) :(form->bool)->bool)
                          (\(p :form).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :form->(form->bool)->bool)
                               (p :form))
                              ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                (A1 :form->bool))
                               ((GSPEC :(form->bool)->form->bool)
                                (\(v :form).
                                 (((?) :(form->bool)->bool)
                                  (\(l :form).
                                   ((((SETSPEC :form->bool->form->bool)
                                      (v :form))
                                     ((((IN) :form->(form->bool)->bool)
                                       (l :form)) (B1 :form->bool)))
                                    ((~~ :form->form) (l :form))))))))))
                            ((qfree :form->bool) (p :form))))))
                        (((?) :((num->term)->bool)->bool)
                         (\(i :num->term).
                          (((Unifies :(num->term)->(form->bool)->bool)
                            (i :num->term))
                           ((((UNION) :(form->bool)->(form->bool)->form->bool)
                             (A1 :form->bool))
                            ((GSPEC :(form->bool)->form->bool)
                             (\(v :form).
                              (((?) :(form->bool)->bool)
                               (\(l :form).
                                ((((SETSPEC :form->bool->form->bool)
                                   (v :form))
                                  ((((IN) :form->(form->bool)->bool)
                                    (l :form)) (B1 :form->bool)))
                                 ((~~ :form->form) (l :form))))))))))))) [74]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_UNION]),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61,73;
                      (((ismgu :(form->bool)->(num->term)->bool)
                        ((((UNION) :(form->bool)->(form->bool)->form->bool)
                          (A1 :form->bool))
                         ((GSPEC :(form->bool)->form->bool)
                          (\(v :form).
                           (((?) :(form->bool)->bool)
                            (\(l :form).
                             ((((SETSPEC :form->bool->form->bool)
                                (v :form))
                               ((((IN) :form->(form->bool)->bool)
                                 (l :form)) (B1 :form->bool)))
                              ((~~ :form->form) (l :form)))))))))
                       ((mgu :(form->bool)->num->term)
                        ((((UNION) :(form->bool)->(form->bool)->form->bool)
                          (A1 :form->bool))
                         ((GSPEC :(form->bool)->form->bool)
                          (\(v :form).
                           (((?) :(form->bool)->bool)
                            (\(l :form).
                             ((((SETSPEC :form->bool->form->bool)
                                (v :form))
                               ((((IN) :form->(form->bool)->bool)
                                 (l :form)) (B1 :form->bool)))
                              ((~~ :form->form) (l :form)))))))))) [75]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ISMGU_MGU),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61,74;
                      ((((==>) :bool->bool->bool)
                        ((((instance_of) :(form->bool)->(form->bool)->bool)
                          ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                             (p :form)) (A' :form->bool))
                           (B' :form->bool)))
                         (((IMAGE :(form->form)->(form->bool)->form->bool)
                           ((formsubst :(num->term)->form->form)
                            ((mgu :(form->bool)->num->term)
                             ((((UNION) :(form->bool)->(form->bool)->form->bool)
                               (A1 :form->bool))
                              ((GSPEC :(form->bool)->form->bool)
                               (\(v :form).
                                (((?) :(form->bool)->bool)
                                 (\(l :form).
                                  ((((SETSPEC :form->bool->form->bool)
                                     (v :form))
                                    ((((IN) :form->(form->bool)->bool)
                                      (l :form)) (B1 :form->bool)))
                                   ((~~ :form->form) (l :form)))))))))))
                          ((((UNION) :(form->bool)->(form->bool)->form->bool)
                            ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                              (A :form->bool)) (A1 :form->bool)))
                           ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                             (C :form->bool)) (B1 :form->bool))))))
                       ((((/\) :bool->bool->bool)
                         (((resproof :((form->bool)->bool)->(form->bool)->bool)
                           (hyps :(form->bool)->bool))
                          (((IMAGE :(form->form)->(form->bool)->form->bool)
                            ((formsubst :(num->term)->form->form)
                             ((mgu :(form->bool)->num->term)
                              ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                (A1 :form->bool))
                               ((GSPEC :(form->bool)->form->bool)
                                (\(v :form).
                                 (((?) :(form->bool)->bool)
                                  (\(l :form).
                                   ((((SETSPEC :form->bool->form->bool)
                                      (v :form))
                                     ((((IN) :form->(form->bool)->bool)
                                       (l :form)) (B1 :form->bool)))
                                    ((~~ :form->form) (l :form)))))))))))
                           ((((UNION) :(form->bool)->(form->bool)->form->bool)
                             ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                               (A :form->bool)) (A1 :form->bool)))
                            ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                              (C :form->bool)) (B1 :form->bool))))))
                        ((((instance_of) :(form->bool)->(form->bool)->bool)
                          ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                             (p :form)) (A' :form->bool))
                           (B' :form->bool)))
                         (((IMAGE :(form->form)->(form->bool)->form->bool)
                           ((formsubst :(num->term)->form->form)
                            ((mgu :(form->bool)->num->term)
                             ((((UNION) :(form->bool)->(form->bool)->form->bool)
                               (A1 :form->bool))
                              ((GSPEC :(form->bool)->form->bool)
                               (\(v :form).
                                (((?) :(form->bool)->bool)
                                 (\(l :form).
                                  ((((SETSPEC :form->bool->form->bool)
                                     (v :form))
                                    ((((IN) :form->(form->bool)->bool)
                                      (l :form)) (B1 :form->bool)))
                                   ((~~ :form->form) (l :form)))))))))))
                          ((((UNION) :(form->bool)->(form->bool)->form->bool)
                            ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                              (A :form->bool)) (A1 :form->bool)))
                           ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                             (C :form->bool)) (B1 :form->bool))))))) [76]
                      proof
                        assume (resolve:form->(form->bool)->(form->bool)->form->bool)
                               (p:form)
                               (A':form->bool)
                               (B':form->bool) instance_of
                               (IMAGE:(form->form)->(form->bool)->form->bool)
                               ((formsubst:(num->term)->form->form)
                               ((mgu:(form->bool)->num->term)
                               ((A1:form->bool) UNION
                                {(~~ :form->form) (l:form) | (l:form) IN
                                                             (B1:form->bool)})))
                               ((A:form->bool) DIFF (A1:form->bool) UNION
                                (C:form->bool) DIFF (B1:form->bool)) [77];
                        ((((/\) :bool->bool->bool)
                          (((resproof :((form->bool)->bool)->(form->bool)->bool)
                            (hyps :(form->bool)->bool))
                           (A :form->bool)))
                         ((((/\) :bool->bool->bool)
                           (((resproof :((form->bool)->bool)->(form->bool)->bool)
                             (hyps :(form->bool)->bool))
                            (B :form->bool)))
                          ((((/\) :bool->bool->bool)
                            ((((=) :(form->bool)->(form->bool)->bool)
                              (((IMAGE :(form->form)->(form->bool)->form->bool)
                                ((formsubst :(num->term)->form->form)
                                 (((rename :(form->bool)->(num->bool)->num->term)
                                   (B :form->bool))
                                  ((FVS :(form->bool)->num->bool)
                                   (A :form->bool))))) (B :form->bool)))
                             (C :form->bool)))
                           ((((/\) :bool->bool->bool)
                             ((((SUBSET) :(form->bool)->(form->bool)->bool)
                               (A1 :form->bool)) (A :form->bool)))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                                (B1 :form->bool)) (C :form->bool)))
                             ((((/\) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :(form->bool)->(form->bool)->bool)
                                  (A1 :form->bool))
                                 (EMPTY :form->bool))))
                              ((((/\) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :(form->bool)->(form->bool)->bool)
                                   (B1 :form->bool))
                                  (EMPTY :form->bool))))
                               ((((/\) :bool->bool->bool)
                                 (((?) :((num->term)->bool)->bool)
                                  (\(i :num->term).
                                   (((Unifies :(num->term)->(form->bool)->bool)
                                     (i :num->term))
                                    ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                      (A1 :form->bool))
                                     ((GSPEC :(form->bool)->form->bool)
                                      (\(v :form).
                                       (((?) :(form->bool)->bool)
                                        (\(p :form).
                                         ((((SETSPEC :form->bool->form->bool)
                                            (v :form))
                                           ((((IN) :form->(form->bool)->bool)
                                             (p :form))
                                            (B1 :form->bool)))
                                          ((~~ :form->form) (p :form))))))))))))
                                ((((=) :(num->term)->(num->term)->bool)
                                  ((mgu :(form->bool)->num->term)
                                   ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                     (A1 :form->bool))
                                    ((GSPEC :(form->bool)->form->bool)
                                     (\(v :form).
                                      (((?) :(form->bool)->bool)
                                       (\(p :form).
                                        ((((SETSPEC :form->bool->form->bool)
                                           (v :form))
                                          ((((IN) :form->(form->bool)->bool)
                                            (p :form))
                                           (B1 :form->bool)))
                                         ((~~ :form->form) (p :form))))))))))
                                 ((mgu :(form->bool)->num->term)
                                  ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                    (A1 :form->bool))
                                   ((GSPEC :(form->bool)->form->bool)
                                    (\(v :form).
                                     (((?) :(form->bool)->bool)
                                      (\(l :form).
                                       ((((SETSPEC :form->bool->form->bool)
                                          (v :form))
                                         ((((IN) :form->(form->bool)->bool)
                                           (l :form)) (B1 :form->bool)))
                                        ((~~ :form->form) (l :form)))))))))))))))))) [78]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61,77;
                        (((?) :((form->bool)->bool)->bool)
                         (\(cl2 :form->bool).
                          ((((/\) :bool->bool->bool)
                            (((resproof :((form->bool)->bool)->(form->bool)->bool)
                              (hyps :(form->bool)->bool))
                             (A :form->bool)))
                           ((((/\) :bool->bool->bool)
                             (((resproof :((form->bool)->bool)->(form->bool)->bool)
                               (hyps :(form->bool)->bool))
                              (cl2 :form->bool)))
                            ((((/\) :bool->bool->bool)
                              ((((=) :(form->bool)->(form->bool)->bool)
                                (((IMAGE :(form->form)->(form->bool)->form->bool)
                                  ((formsubst :(num->term)->form->form)
                                   (((rename :(form->bool)->(num->bool)->num->term)
                                     (cl2 :form->bool))
                                    ((FVS :(form->bool)->num->bool)
                                     (A :form->bool)))))
                                 (cl2 :form->bool))) (C :form->bool)))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(form->bool)->(form->bool)->bool)
                                 (A1 :form->bool)) (A :form->bool)))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(form->bool)->(form->bool)->bool)
                                  (B1 :form->bool)) (C :form->bool)))
                               ((((/\) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :(form->bool)->(form->bool)->bool)
                                    (A1 :form->bool))
                                   (EMPTY :form->bool))))
                                ((((/\) :bool->bool->bool)
                                  (((~) :bool->bool)
                                   ((((=) :(form->bool)->(form->bool)->bool)
                                     (B1 :form->bool))
                                    (EMPTY :form->bool))))
                                 ((((/\) :bool->bool->bool)
                                   (((?) :((num->term)->bool)->bool)
                                    (\(i :num->term).
                                     (((Unifies :(num->term)->(form->bool)->bool)
                                       (i :num->term))
                                      ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                        (A1 :form->bool))
                                       ((GSPEC :(form->bool)->form->bool)
                                        (\(v :form).
                                         (((?) :(form->bool)->bool)
                                          (\(p :form).
                                           ((((SETSPEC :form->bool->form->bool)
                                              (v :form))
                                             ((((IN) :form->(form->bool)->bool)
                                               (p :form))
                                              (B1 :form->bool)))
                                            ((~~ :form->form)
                                             (p :form))))))))))))
                                  ((((=) :(num->term)->(num->term)->bool)
                                    ((mgu :(form->bool)->num->term)
                                     ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                       (A1 :form->bool))
                                      ((GSPEC :(form->bool)->form->bool)
                                       (\(v :form).
                                        (((?) :(form->bool)->bool)
                                         (\(p :form).
                                          ((((SETSPEC :form->bool->form->bool)
                                             (v :form))
                                            ((((IN) :form->(form->bool)->bool)
                                              (p :form))
                                             (B1 :form->bool)))
                                           ((~~ :form->form) (p :form))))))))))
                                   ((mgu :(form->bool)->num->term)
                                    ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                      (A1 :form->bool))
                                     ((GSPEC :(form->bool)->form->bool)
                                      (\(v :form).
                                       (((?) :(form->bool)->bool)
                                        (\(l :form).
                                         ((((SETSPEC :form->bool->form->bool)
                                            (v :form))
                                           ((((IN) :form->(form->bool)->bool)
                                             (l :form))
                                            (B1 :form->bool)))
                                          ((~~ :form->form) (l :form)))))))))))))))))))) [79]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "B:form->bool")),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61,77,78;
                        (resproof:((form->bool)->bool)->(form->bool)->bool)
                        (hyps:(form->bool)->bool)
                        ((IMAGE:(form->form)->(form->bool)->form->bool)
                         ((formsubst:(num->term)->form->form)
                         ((mgu:(form->bool)->num->term)
                         ((A1:form->bool) UNION
                          {(~~ :form->form) (l:form) | (l:form) IN
                                                       (B1:form->bool)})))
                        ((A:form->bool) DIFF (A1:form->bool) UNION
                         (C:form->bool) DIFF (B1:form->bool))) [80]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL resproof_RULES))),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61,77,79;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61,77,80;
                      (resolve:form->(form->bool)->(form->bool)->form->bool)
                      (p:form)
                      (A':form->bool)
                      (B':form->bool) instance_of
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((formsubst:(num->term)->form->form)
                      ((mgu:(form->bool)->num->term)
                      ((A1:form->bool) UNION
                       {(~~ :form->form) (l:form) | (l:form) IN
                                                    (B1:form->bool)})))
                      ((A:form->bool) DIFF (A1:form->bool) UNION
                       (C:form->bool) DIFF (B1:form->bool))
                      ==> (?(cl:form->bool).
                               (resproof:((form->bool)->bool)->(form->bool)->bool)
                               (hyps:(form->bool)->bool)
                               (cl:form->bool) /\
                               (resolve:form->(form->bool)->(form->bool)->form->bool)
                               (p:form)
                               (A':form->bool)
                               (B':form->bool) instance_of
                               (cl:form->bool)) [81]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (EXISTS_TAC (rand (concl th))))),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61,76;
                      ((((==>) :bool->bool->bool)
                        ((((==>) :bool->bool->bool)
                          (((ismgu :(form->bool)->(num->term)->bool)
                            ((((UNION) :(form->bool)->(form->bool)->form->bool)
                              (A1 :form->bool))
                             ((GSPEC :(form->bool)->form->bool)
                              (\(v :form).
                               (((?) :(form->bool)->bool)
                                (\(l :form).
                                 ((((SETSPEC :form->bool->form->bool)
                                    (v :form))
                                   ((((IN) :form->(form->bool)->bool)
                                     (l :form)) (B1 :form->bool)))
                                  ((~~ :form->form) (l :form)))))))))
                           ((mgu :(form->bool)->num->term)
                            ((((UNION) :(form->bool)->(form->bool)->form->bool)
                              (A1 :form->bool))
                             ((GSPEC :(form->bool)->form->bool)
                              (\(v :form).
                               (((?) :(form->bool)->bool)
                                (\(l :form).
                                 ((((SETSPEC :form->bool->form->bool)
                                    (v :form))
                                   ((((IN) :form->(form->bool)->bool)
                                     (l :form)) (B1 :form->bool)))
                                  ((~~ :form->form) (l :form)))))))))))
                         ((((instance_of) :(form->bool)->(form->bool)->bool)
                           ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                              (p :form)) (A' :form->bool))
                            (B' :form->bool)))
                          (((IMAGE :(form->form)->(form->bool)->form->bool)
                            ((formsubst :(num->term)->form->form)
                             ((mgu :(form->bool)->num->term)
                              ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                (A1 :form->bool))
                               ((GSPEC :(form->bool)->form->bool)
                                (\(v :form).
                                 (((?) :(form->bool)->bool)
                                  (\(l :form).
                                   ((((SETSPEC :form->bool->form->bool)
                                      (v :form))
                                     ((((IN) :form->(form->bool)->bool)
                                       (l :form)) (B1 :form->bool)))
                                    ((~~ :form->form) (l :form)))))))))))
                           ((((UNION) :(form->bool)->(form->bool)->form->bool)
                             ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                               (A :form->bool)) (A1 :form->bool)))
                            ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                              (C :form->bool)) (B1 :form->bool)))))))
                       (((?) :((form->bool)->bool)->bool)
                        (\(cl :form->bool).
                         ((((/\) :bool->bool->bool)
                           (((resproof :((form->bool)->bool)->(form->bool)->bool)
                             (hyps :(form->bool)->bool))
                            (cl :form->bool)))
                          ((((instance_of) :(form->bool)->(form->bool)->bool)
                            ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                               (p :form)) (A' :form->bool))
                             (B' :form->bool))) (cl :form->bool)))))) [82]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61,75,81;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "mgu (A1 UNION {~~ l | l IN B1})")))),4,3,8,24,23,29,28,27,26,31,34,36,65,64,63,62,61,82;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),4,3,8,24,23,29,28,27,26,31,34,36,60;
                  ((((==>) :bool->bool->bool)
                    (((?) :((form->bool)->bool)->bool)
                     (\(A1 :form->bool).
                      (((?) :((form->bool)->bool)->bool)
                       (\(B1 :form->bool).
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(form->bool)->(form->bool)->bool)
                            (A1 :form->bool)) (A :form->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((SUBSET) :(form->bool)->(form->bool)->bool)
                             (B1 :form->bool)) (C :form->bool)))
                          ((((/\) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :(form->bool)->(form->bool)->bool)
                               (A1 :form->bool)) (EMPTY :form->bool))))
                           ((((/\) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :(form->bool)->(form->bool)->bool)
                                (B1 :form->bool)) (EMPTY :form->bool))))
                            ((((/\) :bool->bool->bool)
                              (((?) :((num->term)->bool)->bool)
                               (\(i :num->term).
                                (((Unifies :(num->term)->(form->bool)->bool)
                                  (i :num->term))
                                 ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                   (A1 :form->bool))
                                  ((GSPEC :(form->bool)->form->bool)
                                   (\(v :form).
                                    (((?) :(form->bool)->bool)
                                     (\(l :form).
                                      ((((SETSPEC :form->bool->form->bool)
                                         (v :form))
                                        ((((IN) :form->(form->bool)->bool)
                                          (l :form)) (B1 :form->bool)))
                                       ((~~ :form->form) (l :form))))))))))))
                             (((!) :((num->term)->bool)->bool)
                              (\(j :num->term).
                               ((((==>) :bool->bool->bool)
                                 (((ismgu :(form->bool)->(num->term)->bool)
                                   ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                     (A1 :form->bool))
                                    ((GSPEC :(form->bool)->form->bool)
                                     (\(v :form).
                                      (((?) :(form->bool)->bool)
                                       (\(l :form).
                                        ((((SETSPEC :form->bool->form->bool)
                                           (v :form))
                                          ((((IN) :form->(form->bool)->bool)
                                            (l :form))
                                           (B1 :form->bool)))
                                         ((~~ :form->form) (l :form)))))))))
                                  (j :num->term)))
                                ((((instance_of) :(form->bool)->(form->bool)->bool)
                                  ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                     (p :form)) (A' :form->bool))
                                   (B' :form->bool)))
                                 (((IMAGE :(form->form)->(form->bool)->form->bool)
                                   ((formsubst :(num->term)->form->form)
                                    (j :num->term)))
                                  ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                    ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                      (A :form->bool))
                                     (A1 :form->bool)))
                                   ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                     (C :form->bool)) (B1 :form->bool))))))))))))))))))
                   (((?) :((form->bool)->bool)->bool)
                    (\(cl :form->bool).
                     ((((/\) :bool->bool->bool)
                       (((resproof :((form->bool)->bool)->(form->bool)->bool)
                         (hyps :(form->bool)->bool)) (cl :form->bool)))
                      ((((instance_of) :(form->bool)->(form->bool)->bool)
                        ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                           (p :form)) (A' :form->bool))
                         (B' :form->bool))) (cl :form->bool)))))) [83]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "A1:form->bool")
     (X_CHOOSE_THEN (parse_term "B1:form->bool") MP_TAC))),4,3,8,24,23,29,28,27,26,31,34,36,59;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,8,24,23,29,28,27,26,31,34,36,58,83;
                ((((==>) :bool->bool->bool)
                  (((?) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((/\) :bool->bool->bool)
                      (((!) :(term->bool)->bool)
                       (\(x :term).
                        ((((=) :term->term->bool)
                          (((termsubst :(num->term)->term->term)
                            (j :num->term))
                           (((termsubst :(num->term)->term->term)
                             (((rename :(form->bool)->(num->bool)->num->term)
                               (B :form->bool))
                              ((FVS :(form->bool)->num->bool)
                               (A :form->bool)))) (x :term))))
                         (x :term)))))
                     (((!) :(term->bool)->bool)
                      (\(x :term).
                       ((((=) :term->term->bool)
                         (((termsubst :(num->term)->term->term)
                           (((rename :(form->bool)->(num->bool)->num->term)
                             (B :form->bool))
                            ((FVS :(form->bool)->num->bool)
                             (A :form->bool))))
                          (((termsubst :(num->term)->term->term)
                            (j :num->term)) (x :term)))) (x :term))))))))
                 ((((==>) :bool->bool->bool)
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((clause :(form->bool)->bool) (A :form->bool)))
                      ((((/\) :bool->bool->bool)
                        ((clause :(form->bool)->bool) (C :form->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((=) :(num->bool)->(num->bool)->bool)
                           ((((INTER) :(num->bool)->(num->bool)->num->bool)
                             ((FVS :(form->bool)->num->bool)
                              (A :form->bool)))
                            ((FVS :(form->bool)->num->bool)
                             (C :form->bool)))) (EMPTY :num->bool)))
                        ((((instance_of) :(form->bool)->(form->bool)->bool)
                          (B' :form->bool)) (C :form->bool))))))
                    (((?) :((form->bool)->bool)->bool)
                     (\(A1 :form->bool).
                      (((?) :((form->bool)->bool)->bool)
                       (\(B1 :form->bool).
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(form->bool)->(form->bool)->bool)
                            (A1 :form->bool)) (A :form->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((SUBSET) :(form->bool)->(form->bool)->bool)
                             (B1 :form->bool)) (C :form->bool)))
                          ((((/\) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :(form->bool)->(form->bool)->bool)
                               (A1 :form->bool)) (EMPTY :form->bool))))
                           ((((/\) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :(form->bool)->(form->bool)->bool)
                                (B1 :form->bool)) (EMPTY :form->bool))))
                            ((((/\) :bool->bool->bool)
                              (((?) :((num->term)->bool)->bool)
                               (\(i :num->term).
                                (((Unifies :(num->term)->(form->bool)->bool)
                                  (i :num->term))
                                 ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                   (A1 :form->bool))
                                  ((GSPEC :(form->bool)->form->bool)
                                   (\(v :form).
                                    (((?) :(form->bool)->bool)
                                     (\(l :form).
                                      ((((SETSPEC :form->bool->form->bool)
                                         (v :form))
                                        ((((IN) :form->(form->bool)->bool)
                                          (l :form)) (B1 :form->bool)))
                                       ((~~ :form->form) (l :form))))))))))))
                             (((!) :((num->term)->bool)->bool)
                              (\(j :num->term).
                               ((((==>) :bool->bool->bool)
                                 (((ismgu :(form->bool)->(num->term)->bool)
                                   ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                     (A1 :form->bool))
                                    ((GSPEC :(form->bool)->form->bool)
                                     (\(v :form).
                                      (((?) :(form->bool)->bool)
                                       (\(l :form).
                                        ((((SETSPEC :form->bool->form->bool)
                                           (v :form))
                                          ((((IN) :form->(form->bool)->bool)
                                            (l :form))
                                           (B1 :form->bool)))
                                         ((~~ :form->form) (l :form)))))))))
                                  (j :num->term)))
                                ((((instance_of) :(form->bool)->(form->bool)->bool)
                                  ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                     (p :form)) (A' :form->bool))
                                   (B' :form->bool)))
                                 (((IMAGE :(form->form)->(form->bool)->form->bool)
                                   ((formsubst :(num->term)->form->form)
                                    (j :num->term)))
                                  ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                    ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                      (A :form->bool))
                                     (A1 :form->bool)))
                                   ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                     (C :form->bool)) (B1 :form->bool)))))))))))))))))))
                  (((?) :((form->bool)->bool)->bool)
                   (\(cl :form->bool).
                    ((((/\) :bool->bool->bool)
                      (((resproof :((form->bool)->bool)->(form->bool)->bool)
                        (hyps :(form->bool)->bool)) (cl :form->bool)))
                     ((((instance_of) :(form->bool)->(form->bool)->bool)
                       ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                          (p :form)) (A' :form->bool))
                        (B' :form->bool))) (cl :form->bool))))))) [84]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "j:num->term") ((o) ASSUME_TAC CONJUNCT1))),4,3,8,24,23,29,28,27,26,31,34,35;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
  [FUN_EQ_THM; o_THM; I_DEF; BETA_THM]),4,3,8,24,23,29,28,27,26,31,34,84;
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((?) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((/\) :bool->bool->bool)
                      ((((=) :(term->term)->(term->term)->bool)
                        ((((o) :(term->term)->(term->term)->term->term)
                          ((termsubst :(num->term)->term->term)
                           (j :num->term)))
                         ((termsubst :(num->term)->term->term)
                          (((rename :(form->bool)->(num->bool)->num->term)
                            (B :form->bool))
                           ((FVS :(form->bool)->num->bool)
                            (A :form->bool)))))) (I :term->term)))
                     ((((=) :(term->term)->(term->term)->bool)
                       ((((o) :(term->term)->(term->term)->term->term)
                         ((termsubst :(num->term)->term->term)
                          (((rename :(form->bool)->(num->bool)->num->term)
                            (B :form->bool))
                           ((FVS :(form->bool)->num->bool)
                            (A :form->bool)))))
                        ((termsubst :(num->term)->term->term)
                         (j :num->term)))) (I :term->term))))))
                 ((((=) :(num->bool)->(num->bool)->bool)
                   ((((INTER) :(num->bool)->(num->bool)->num->bool)
                     ((FVS :(form->bool)->num->bool) (C :form->bool)))
                    ((FVS :(form->bool)->num->bool) (A :form->bool))))
                  (EMPTY :num->bool))))
               ((((==>) :bool->bool->bool)
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((clause :(form->bool)->bool) (A :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((clause :(form->bool)->bool) (C :form->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((=) :(num->bool)->(num->bool)->bool)
                         ((((INTER) :(num->bool)->(num->bool)->num->bool)
                           ((FVS :(form->bool)->num->bool)
                            (A :form->bool)))
                          ((FVS :(form->bool)->num->bool)
                           (C :form->bool)))) (EMPTY :num->bool)))
                      ((((instance_of) :(form->bool)->(form->bool)->bool)
                        (B' :form->bool)) (C :form->bool))))))
                  (((?) :((form->bool)->bool)->bool)
                   (\(A1 :form->bool).
                    (((?) :((form->bool)->bool)->bool)
                     (\(B1 :form->bool).
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(form->bool)->(form->bool)->bool)
                          (A1 :form->bool)) (A :form->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(form->bool)->(form->bool)->bool)
                           (B1 :form->bool)) (C :form->bool)))
                        ((((/\) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :(form->bool)->(form->bool)->bool)
                             (A1 :form->bool)) (EMPTY :form->bool))))
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :(form->bool)->(form->bool)->bool)
                              (B1 :form->bool)) (EMPTY :form->bool))))
                          ((((/\) :bool->bool->bool)
                            (((?) :((num->term)->bool)->bool)
                             (\(i :num->term).
                              (((Unifies :(num->term)->(form->bool)->bool)
                                (i :num->term))
                               ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                 (A1 :form->bool))
                                ((GSPEC :(form->bool)->form->bool)
                                 (\(v :form).
                                  (((?) :(form->bool)->bool)
                                   (\(l :form).
                                    ((((SETSPEC :form->bool->form->bool)
                                       (v :form))
                                      ((((IN) :form->(form->bool)->bool)
                                        (l :form)) (B1 :form->bool)))
                                     ((~~ :form->form) (l :form))))))))))))
                           (((!) :((num->term)->bool)->bool)
                            (\(j :num->term).
                             ((((==>) :bool->bool->bool)
                               (((ismgu :(form->bool)->(num->term)->bool)
                                 ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                   (A1 :form->bool))
                                  ((GSPEC :(form->bool)->form->bool)
                                   (\(v :form).
                                    (((?) :(form->bool)->bool)
                                     (\(l :form).
                                      ((((SETSPEC :form->bool->form->bool)
                                         (v :form))
                                        ((((IN) :form->(form->bool)->bool)
                                          (l :form)) (B1 :form->bool)))
                                       ((~~ :form->form) (l :form)))))))))
                                (j :num->term)))
                              ((((instance_of) :(form->bool)->(form->bool)->bool)
                                ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                   (p :form)) (A' :form->bool))
                                 (B' :form->bool)))
                               (((IMAGE :(form->form)->(form->bool)->form->bool)
                                 ((formsubst :(num->term)->form->form)
                                  (j :num->term)))
                                ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                  ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                    (A :form->bool)) (A1 :form->bool)))
                                 ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                   (C :form->bool)) (B1 :form->bool)))))))))))))))))))
                (((?) :((form->bool)->bool)->bool)
                 (\(cl :form->bool).
                  ((((/\) :bool->bool->bool)
                    (((resproof :((form->bool)->bool)->(form->bool)->bool)
                      (hyps :(form->bool)->bool)) (cl :form->bool)))
                   ((((instance_of) :(form->bool)->(form->bool)->bool)
                     ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                        (p :form)) (A' :form->bool)) (B' :form->bool)))
                    (cl :form->bool))))))) [85]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),4,3,8,24,23,29,28,27,26,31,33;
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((renaming :(num->term)->bool)
                   (((rename :(form->bool)->(num->bool)->num->term)
                     (B :form->bool))
                    ((FVS :(form->bool)->num->bool) (A :form->bool)))))
                 ((((=) :(num->bool)->(num->bool)->bool)
                   ((((INTER) :(num->bool)->(num->bool)->num->bool)
                     ((FVS :(form->bool)->num->bool)
                      (((IMAGE :(form->form)->(form->bool)->form->bool)
                        ((formsubst :(num->term)->form->form)
                         (((rename :(form->bool)->(num->bool)->num->term)
                           (B :form->bool))
                          ((FVS :(form->bool)->num->bool)
                           (A :form->bool))))) (B :form->bool))))
                    ((FVS :(form->bool)->num->bool) (A :form->bool))))
                  (EMPTY :num->bool))))
               ((((==>) :bool->bool->bool)
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((clause :(form->bool)->bool) (A :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((clause :(form->bool)->bool) (C :form->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((=) :(num->bool)->(num->bool)->bool)
                         ((((INTER) :(num->bool)->(num->bool)->num->bool)
                           ((FVS :(form->bool)->num->bool)
                            (A :form->bool)))
                          ((FVS :(form->bool)->num->bool)
                           (C :form->bool)))) (EMPTY :num->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((instance_of) :(form->bool)->(form->bool)->bool)
                          (A' :form->bool)) (A :form->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((instance_of) :(form->bool)->(form->bool)->bool)
                           (B' :form->bool)) (C :form->bool)))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :form->(form->bool)->bool) (p :form))
                           (A' :form->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :form->(form->bool)->bool)
                             ((~~ :form->form) (p :form)))
                            (B' :form->bool)))
                          ((((=) :(form->bool)->(form->bool)->bool)
                            ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                               (p :form)) (A' :form->bool))
                             (B' :form->bool)))
                           ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                              (p :form)) (A' :form->bool))
                            (B' :form->bool)))))))))))
                  (((?) :((form->bool)->bool)->bool)
                   (\(A1 :form->bool).
                    (((?) :((form->bool)->bool)->bool)
                     (\(B1 :form->bool).
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(form->bool)->(form->bool)->bool)
                          (A1 :form->bool)) (A :form->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(form->bool)->(form->bool)->bool)
                           (B1 :form->bool)) (C :form->bool)))
                        ((((/\) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :(form->bool)->(form->bool)->bool)
                             (A1 :form->bool)) (EMPTY :form->bool))))
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :(form->bool)->(form->bool)->bool)
                              (B1 :form->bool)) (EMPTY :form->bool))))
                          ((((/\) :bool->bool->bool)
                            (((?) :((num->term)->bool)->bool)
                             (\(i :num->term).
                              (((Unifies :(num->term)->(form->bool)->bool)
                                (i :num->term))
                               ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                 (A1 :form->bool))
                                ((GSPEC :(form->bool)->form->bool)
                                 (\(v :form).
                                  (((?) :(form->bool)->bool)
                                   (\(l :form).
                                    ((((SETSPEC :form->bool->form->bool)
                                       (v :form))
                                      ((((IN) :form->(form->bool)->bool)
                                        (l :form)) (B1 :form->bool)))
                                     ((~~ :form->form) (l :form))))))))))))
                           (((!) :((num->term)->bool)->bool)
                            (\(j :num->term).
                             ((((==>) :bool->bool->bool)
                               (((ismgu :(form->bool)->(num->term)->bool)
                                 ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                   (A1 :form->bool))
                                  ((GSPEC :(form->bool)->form->bool)
                                   (\(v :form).
                                    (((?) :(form->bool)->bool)
                                     (\(l :form).
                                      ((((SETSPEC :form->bool->form->bool)
                                         (v :form))
                                        ((((IN) :form->(form->bool)->bool)
                                          (l :form)) (B1 :form->bool)))
                                       ((~~ :form->form) (l :form)))))))))
                                (j :num->term)))
                              ((((instance_of) :(form->bool)->(form->bool)->bool)
                                ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                   (p :form)) (A' :form->bool))
                                 (B' :form->bool)))
                               (((IMAGE :(form->form)->(form->bool)->form->bool)
                                 ((formsubst :(num->term)->form->form)
                                  (j :num->term)))
                                ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                  ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                    (A :form->bool)) (A1 :form->bool)))
                                 ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                   (C :form->bool)) (B1 :form->bool)))))))))))))))))))
                (((?) :((form->bool)->bool)->bool)
                 (\(cl :form->bool).
                  ((((/\) :bool->bool->bool)
                    (((resproof :((form->bool)->bool)->(form->bool)->bool)
                      (hyps :(form->bool)->bool)) (cl :form->bool)))
                   ((((instance_of) :(form->bool)->(form->bool)->bool)
                     ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                        (p :form)) (A' :form->bool)) (B' :form->bool)))
                    (cl :form->bool))))))) [86]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [renaming]),4,3,8,24,23,29,28,27,26,31,85;
              ((((==>) :bool->bool->bool)
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((FINITE :(num->bool)->bool)
                     ((FVS :(form->bool)->num->bool) (A :form->bool))))
                   ((clause :(form->bool)->bool) (B :form->bool))))
                 ((((/\) :bool->bool->bool)
                   ((renaming :(num->term)->bool)
                    (((rename :(form->bool)->(num->bool)->num->term)
                      (B :form->bool))
                     ((FVS :(form->bool)->num->bool) (A :form->bool)))))
                  ((((=) :(num->bool)->(num->bool)->bool)
                    ((((INTER) :(num->bool)->(num->bool)->num->bool)
                      ((FVS :(form->bool)->num->bool)
                       (((IMAGE :(form->form)->(form->bool)->form->bool)
                         ((formsubst :(num->term)->form->form)
                          (((rename :(form->bool)->(num->bool)->num->term)
                            (B :form->bool))
                           ((FVS :(form->bool)->num->bool)
                            (A :form->bool))))) (B :form->bool))))
                     ((FVS :(form->bool)->num->bool) (A :form->bool))))
                   (EMPTY :num->bool)))))
               ((((==>) :bool->bool->bool)
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((clause :(form->bool)->bool) (A :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((clause :(form->bool)->bool) (C :form->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((=) :(num->bool)->(num->bool)->bool)
                         ((((INTER) :(num->bool)->(num->bool)->num->bool)
                           ((FVS :(form->bool)->num->bool)
                            (A :form->bool)))
                          ((FVS :(form->bool)->num->bool)
                           (C :form->bool)))) (EMPTY :num->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((instance_of) :(form->bool)->(form->bool)->bool)
                          (A' :form->bool)) (A :form->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((instance_of) :(form->bool)->(form->bool)->bool)
                           (B' :form->bool)) (C :form->bool)))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :form->(form->bool)->bool) (p :form))
                           (A' :form->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :form->(form->bool)->bool)
                             ((~~ :form->form) (p :form)))
                            (B' :form->bool)))
                          ((((=) :(form->bool)->(form->bool)->bool)
                            ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                               (p :form)) (A' :form->bool))
                             (B' :form->bool)))
                           ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                              (p :form)) (A' :form->bool))
                            (B' :form->bool)))))))))))
                  (((?) :((form->bool)->bool)->bool)
                   (\(A1 :form->bool).
                    (((?) :((form->bool)->bool)->bool)
                     (\(B1 :form->bool).
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(form->bool)->(form->bool)->bool)
                          (A1 :form->bool)) (A :form->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(form->bool)->(form->bool)->bool)
                           (B1 :form->bool)) (C :form->bool)))
                        ((((/\) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :(form->bool)->(form->bool)->bool)
                             (A1 :form->bool)) (EMPTY :form->bool))))
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :(form->bool)->(form->bool)->bool)
                              (B1 :form->bool)) (EMPTY :form->bool))))
                          ((((/\) :bool->bool->bool)
                            (((?) :((num->term)->bool)->bool)
                             (\(i :num->term).
                              (((Unifies :(num->term)->(form->bool)->bool)
                                (i :num->term))
                               ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                 (A1 :form->bool))
                                ((GSPEC :(form->bool)->form->bool)
                                 (\(v :form).
                                  (((?) :(form->bool)->bool)
                                   (\(l :form).
                                    ((((SETSPEC :form->bool->form->bool)
                                       (v :form))
                                      ((((IN) :form->(form->bool)->bool)
                                        (l :form)) (B1 :form->bool)))
                                     ((~~ :form->form) (l :form))))))))))))
                           (((!) :((num->term)->bool)->bool)
                            (\(j :num->term).
                             ((((==>) :bool->bool->bool)
                               (((ismgu :(form->bool)->(num->term)->bool)
                                 ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                   (A1 :form->bool))
                                  ((GSPEC :(form->bool)->form->bool)
                                   (\(v :form).
                                    (((?) :(form->bool)->bool)
                                     (\(l :form).
                                      ((((SETSPEC :form->bool->form->bool)
                                         (v :form))
                                        ((((IN) :form->(form->bool)->bool)
                                          (l :form)) (B1 :form->bool)))
                                       ((~~ :form->form) (l :form)))))))))
                                (j :num->term)))
                              ((((instance_of) :(form->bool)->(form->bool)->bool)
                                ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                   (p :form)) (A' :form->bool))
                                 (B' :form->bool)))
                               (((IMAGE :(form->form)->(form->bool)->form->bool)
                                 ((formsubst :(num->term)->form->form)
                                  (j :num->term)))
                                ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                  ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                    (A :form->bool)) (A1 :form->bool)))
                                 ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                   (C :form->bool)) (B1 :form->bool)))))))))))))))))))
                (((?) :((form->bool)->bool)->bool)
                 (\(cl :form->bool).
                  ((((/\) :bool->bool->bool)
                    (((resproof :((form->bool)->bool)->(form->bool)->bool)
                      (hyps :(form->bool)->bool)) (cl :form->bool)))
                   ((((instance_of) :(form->bool)->(form->bool)->bool)
                     ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                        (p :form)) (A' :form->bool)) (B' :form->bool)))
                    (cl :form->bool))))))) [87]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,8,24,23,29,28,27,26,31,32,86;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "B:form->bool"; parse_term "FVS(A)"] rename)),4,3,8,24,23,29,28,27,26,31,87;
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((clause :(form->bool)->bool) (A :form->bool)))
                 ((((/\) :bool->bool->bool)
                   ((clause :(form->bool)->bool)
                    (((IMAGE :(form->form)->(form->bool)->form->bool)
                      ((formsubst :(num->term)->form->form)
                       (((rename :(form->bool)->(num->bool)->num->term)
                         (B :form->bool))
                        ((FVS :(form->bool)->num->bool)
                         (A :form->bool))))) (B :form->bool))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :(num->bool)->(num->bool)->bool)
                      ((((INTER) :(num->bool)->(num->bool)->num->bool)
                        ((FVS :(form->bool)->num->bool)
                         (A :form->bool)))
                       ((FVS :(form->bool)->num->bool)
                        (((IMAGE :(form->form)->(form->bool)->form->bool)
                          ((formsubst :(num->term)->form->form)
                           (((rename :(form->bool)->(num->bool)->num->term)
                             (B :form->bool))
                            ((FVS :(form->bool)->num->bool)
                             (A :form->bool))))) (B :form->bool)))))
                     (EMPTY :num->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((instance_of) :(form->bool)->(form->bool)->bool)
                       (A' :form->bool)) (A :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((instance_of) :(form->bool)->(form->bool)->bool)
                        (B' :form->bool))
                       (((IMAGE :(form->form)->(form->bool)->form->bool)
                         ((formsubst :(num->term)->form->form)
                          (((rename :(form->bool)->(num->bool)->num->term)
                            (B :form->bool))
                           ((FVS :(form->bool)->num->bool)
                            (A :form->bool))))) (B :form->bool))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (A' :form->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :form->(form->bool)->bool)
                          ((~~ :form->form) (p :form)))
                         (B' :form->bool)))
                       ((((=) :(form->bool)->(form->bool)->bool)
                         ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                            (p :form)) (A' :form->bool))
                          (B' :form->bool)))
                        ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                           (p :form)) (A' :form->bool))
                         (B' :form->bool)))))))))))
               (((?) :((form->bool)->bool)->bool)
                (\(A1 :form->bool).
                 (((?) :((form->bool)->bool)->bool)
                  (\(B1 :form->bool).
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(form->bool)->(form->bool)->bool)
                       (A1 :form->bool)) (A :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(form->bool)->(form->bool)->bool)
                        (B1 :form->bool))
                       (((IMAGE :(form->form)->(form->bool)->form->bool)
                         ((formsubst :(num->term)->form->form)
                          (((rename :(form->bool)->(num->bool)->num->term)
                            (B :form->bool))
                           ((FVS :(form->bool)->num->bool)
                            (A :form->bool))))) (B :form->bool))))
                     ((((/\) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :(form->bool)->(form->bool)->bool)
                          (A1 :form->bool)) (EMPTY :form->bool))))
                      ((((/\) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :(form->bool)->(form->bool)->bool)
                           (B1 :form->bool)) (EMPTY :form->bool))))
                       ((((/\) :bool->bool->bool)
                         (((?) :((num->term)->bool)->bool)
                          (\(i :num->term).
                           (((Unifies :(num->term)->(form->bool)->bool)
                             (i :num->term))
                            ((((UNION) :(form->bool)->(form->bool)->form->bool)
                              (A1 :form->bool))
                             ((GSPEC :(form->bool)->form->bool)
                              (\(v :form).
                               (((?) :(form->bool)->bool)
                                (\(l :form).
                                 ((((SETSPEC :form->bool->form->bool)
                                    (v :form))
                                   ((((IN) :form->(form->bool)->bool)
                                     (l :form)) (B1 :form->bool)))
                                  ((~~ :form->form) (l :form))))))))))))
                        (((!) :((num->term)->bool)->bool)
                         (\(j :num->term).
                          ((((==>) :bool->bool->bool)
                            (((ismgu :(form->bool)->(num->term)->bool)
                              ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                (A1 :form->bool))
                               ((GSPEC :(form->bool)->form->bool)
                                (\(v :form).
                                 (((?) :(form->bool)->bool)
                                  (\(l :form).
                                   ((((SETSPEC :form->bool->form->bool)
                                      (v :form))
                                     ((((IN) :form->(form->bool)->bool)
                                       (l :form)) (B1 :form->bool)))
                                    ((~~ :form->form) (l :form)))))))))
                             (j :num->term)))
                           ((((instance_of) :(form->bool)->(form->bool)->bool)
                             ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                                (p :form)) (A' :form->bool))
                              (B' :form->bool)))
                            (((IMAGE :(form->form)->(form->bool)->form->bool)
                              ((formsubst :(num->term)->form->form)
                               (j :num->term)))
                             ((((UNION) :(form->bool)->(form->bool)->form->bool)
                               ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                 (A :form->bool)) (A1 :form->bool)))
                              ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                (((IMAGE :(form->form)->(form->bool)->form->bool)
                                  ((formsubst :(num->term)->form->form)
                                   (((rename :(form->bool)->(num->bool)->num->term)
                                     (B :form->bool))
                                    ((FVS :(form->bool)->num->bool)
                                     (A :form->bool)))))
                                 (B :form->bool))) (B1 :form->bool)))))))))))))))))))
             (((?) :((form->bool)->bool)->bool)
              (\(cl :form->bool).
               ((((/\) :bool->bool->bool)
                 (((resproof :((form->bool)->bool)->(form->bool)->bool)
                   (hyps :(form->bool)->bool)) (cl :form->bool)))
                ((((instance_of) :(form->bool)->(form->bool)->bool)
                  ((((resolve :form->(form->bool)->(form->bool)->form->bool)
                     (p :form)) (A' :form->bool)) (B' :form->bool)))
                 (cl :form->bool)))))) [88]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "C = IMAGE (formsubst (rename B (FVS A))) B")),4,3,8,24,23,29,28,27,26,30;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "A:form->bool";
     parse_term "IMAGE (formsubst (rename B (FVS A))) B";
     parse_term "A':form->bool";
     parse_term "B':form->bool";
     parse_term "resolve p A' B'";
     parse_term "p:form"] LIFTING_LEMMA)),4,3,8,24,23,29,28,27,26,88;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (X_CHOOSE_THEN (parse_term "B:form->bool") STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC)),4,3,8,24,23,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (X_CHOOSE_THEN (parse_term "A:form->bool") STRIP_ASSUME_TAC) MP_TAC)),4,3,8,22;
      !(p:form) (cl1:form->bool) (cl2:form->bool).
          (?(cl:form->bool).
               (resproof:((form->bool)->bool)->(form->bool)->bool)
               (hyps:(form->bool)->bool)
               (cl:form->bool) /\
               (cl1:form->bool) instance_of (cl:form->bool)) /\
          (?(cl:form->bool).
               (resproof:((form->bool)->bool)->(form->bool)->bool)
               (hyps:(form->bool)->bool)
               (cl:form->bool) /\
               (cl2:form->bool) instance_of (cl:form->bool)) /\
          (p:form) IN (cl1:form->bool) /\
          (~~ :form->form) (p:form) IN (cl2:form->bool)
          ==> (?(cl:form->bool).
                   (resproof:((form->bool)->bool)->(form->bool)->bool)
                   (hyps:(form->bool)->bool)
                   (cl:form->bool) /\
                   (resolve:form->(form->bool)->(form->bool)->form->bool)
                   (p:form)
                   (cl1:form->bool)
                   (cl2:form->bool) instance_of
                   (cl:form->bool)) [89] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "p:form";
  parse_term "A':form->bool";
  parse_term "B':form->bool"]),4,3,8,21;
      (!(cl:form->bool).
           (cl:form->bool) IN
           {(IMAGE:(form->form)->(form->bool)->form->bool)
            ((formsubst:(num->term)->form->form) (v':num->term))
            (cl:form->bool) | (cl:form->bool),
           (v':num->term) | (cl:form->bool) IN
                            (hyps:(form->bool)->bool)}
           ==> (?(cl':form->bool).
                    (resproof:((form->bool)->bool)->(form->bool)->bool)
                    (hyps:(form->bool)->bool)
                    (cl':form->bool) /\
                    (cl:form->bool) instance_of (cl':form->bool))) /\
      (!(p:form) (cl1:form->bool) (cl2:form->bool).
           (?(cl:form->bool).
                (resproof:((form->bool)->bool)->(form->bool)->bool)
                (hyps:(form->bool)->bool)
                (cl:form->bool) /\
                (cl1:form->bool) instance_of (cl:form->bool)) /\
           (?(cl:form->bool).
                (resproof:((form->bool)->bool)->(form->bool)->bool)
                (hyps:(form->bool)->bool)
                (cl:form->bool) /\
                (cl2:form->bool) instance_of (cl:form->bool)) /\
           (p:form) IN (cl1:form->bool) /\
           (~~ :form->form) (p:form) IN (cl2:form->bool)
           ==> (?(cl:form->bool).
                    (resproof:((form->bool)->bool)->(form->bool)->bool)
                    (hyps:(form->bool)->bool)
                    (cl:form->bool) /\
                    (resolve:form->(form->bool)->(form->bool)->form->bool)
                    (p:form)
                    (cl1:form->bool)
                    (cl2:form->bool) instance_of
                    (cl:form->bool))) [90]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,8,20,89;
      !(cl0:form->bool).
          (presproof:((form->bool)->bool)->(form->bool)->bool)
          {(IMAGE:(form->form)->(form->bool)->form->bool)
           ((formsubst:(num->term)->form->form) (v':num->term))
           (cl:form->bool) | (cl:form->bool),
          (v':num->term) | (cl:form->bool) IN (hyps:(form->bool)->bool)}
          (cl0:form->bool)
          ==> (?(cl:form->bool).
                   (resproof:((form->bool)->bool)->(form->bool)->bool)
                   (hyps:(form->bool)->bool)
                   (cl:form->bool) /\
                   (cl0:form->bool) instance_of (cl:form->bool)) [91]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC presproof_INDUCT),4,3,8,90;
      (?(cl:form->bool).
           (resproof:((form->bool)->bool)->(form->bool)->bool)
           (hyps:(form->bool)->bool)
           (cl:form->bool) /\
           {} instance_of (cl:form->bool))
      ==> (resproof:((form->bool)->bool)->(form->bool)->bool)
          (hyps:(form->bool)->bool)
          {} [92]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [INSTANCE_OF_EMPTY]),4,3,8;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          (((presproof :((form->bool)->bool)->(form->bool)->bool)
            ((GSPEC :((form->bool)->bool)->(form->bool)->bool)
             (\(v :form->bool).
              (((?) :((form->bool)->bool)->bool)
               (\(cl :form->bool).
                (((?) :((num->term)->bool)->bool)
                 (\(v' :num->term).
                  ((((SETSPEC :(form->bool)->bool->(form->bool)->bool)
                     (v :form->bool))
                    ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                      (cl :form->bool)) (hyps :(form->bool)->bool)))
                   (((IMAGE :(form->form)->(form->bool)->form->bool)
                     ((formsubst :(num->term)->form->form)
                      (v' :num->term))) (cl :form->bool))))))))))
           (EMPTY :form->bool)))
         (((?) :((form->bool)->bool)->bool)
          (\(cl :form->bool).
           ((((/\) :bool->bool->bool)
             (((resproof :((form->bool)->bool)->(form->bool)->bool)
               (hyps :(form->bool)->bool)) (cl :form->bool)))
            ((((instance_of) :(form->bool)->(form->bool)->bool)
              (EMPTY :form->bool)) (cl :form->bool)))))))
       ((((==>) :bool->bool->bool)
         (((presproof :((form->bool)->bool)->(form->bool)->bool)
           ((GSPEC :((form->bool)->bool)->(form->bool)->bool)
            (\(v :form->bool).
             (((?) :((form->bool)->bool)->bool)
              (\(cl :form->bool).
               (((?) :((num->term)->bool)->bool)
                (\(v' :num->term).
                 ((((SETSPEC :(form->bool)->bool->(form->bool)->bool)
                    (v :form->bool))
                   ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                     (cl :form->bool)) (hyps :(form->bool)->bool)))
                  (((IMAGE :(form->form)->(form->bool)->form->bool)
                    ((formsubst :(num->term)->form->form)
                     (v' :num->term))) (cl :form->bool))))))))))
          (EMPTY :form->bool)))
        (((resproof :((form->bool)->bool)->(form->bool)->bool)
          (hyps :(form->bool)->bool)) (EMPTY :form->bool)))) [93]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> c) ==> (a ==> b) ==> (a ==> c)"))),4,3,8,92;
      ((((==>) :bool->bool->bool)
        (((!) :((form->bool)->bool)->bool)
         (\(cl0 :form->bool).
          ((((==>) :bool->bool->bool)
            (((presproof :((form->bool)->bool)->(form->bool)->bool)
              ((GSPEC :((form->bool)->bool)->(form->bool)->bool)
               (\(v :form->bool).
                (((?) :((form->bool)->bool)->bool)
                 (\(cl :form->bool).
                  (((?) :((num->term)->bool)->bool)
                   (\(v' :num->term).
                    ((((SETSPEC :(form->bool)->bool->(form->bool)->bool)
                       (v :form->bool))
                      ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                        (cl :form->bool)) (hyps :(form->bool)->bool)))
                     (((IMAGE :(form->form)->(form->bool)->form->bool)
                       ((formsubst :(num->term)->form->form)
                        (v' :num->term))) (cl :form->bool))))))))))
             (cl0 :form->bool)))
           (((?) :((form->bool)->bool)->bool)
            (\(cl :form->bool).
             ((((/\) :bool->bool->bool)
               (((resproof :((form->bool)->bool)->(form->bool)->bool)
                 (hyps :(form->bool)->bool)) (cl :form->bool)))
              ((((instance_of) :(form->bool)->(form->bool)->bool)
                (cl0 :form->bool)) (cl :form->bool)))))))))
       ((((==>) :bool->bool->bool)
         (((presproof :((form->bool)->bool)->(form->bool)->bool)
           ((GSPEC :((form->bool)->bool)->(form->bool)->bool)
            (\(v :form->bool).
             (((?) :((form->bool)->bool)->bool)
              (\(cl :form->bool).
               (((?) :((num->term)->bool)->bool)
                (\(v' :num->term).
                 ((((SETSPEC :(form->bool)->bool->(form->bool)->bool)
                    (v :form->bool))
                   ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                     (cl :form->bool)) (hyps :(form->bool)->bool)))
                  (((IMAGE :(form->form)->(form->bool)->form->bool)
                    ((formsubst :(num->term)->form->form)
                     (v' :num->term))) (cl :form->bool))))))))))
          (EMPTY :form->bool)))
        (((resproof :((form->bool)->bool)->(form->bool)->bool)
          (hyps :(form->bool)->bool)) (EMPTY :form->bool)))) [94]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "{}:form->bool")))),4,3,8,93;
      (presproof:((form->bool)->bool)->(form->bool)->bool)
      {(IMAGE:(form->form)->(form->bool)->form->bool)
       ((formsubst:(num->term)->form->form) (v':num->term))
       (cl:form->bool) | (cl:form->bool),
      (v':num->term) | (cl:form->bool) IN (hyps:(form->bool)->bool)}
      {}
      ==> (resproof:((form->bool)->bool)->(form->bool)->bool)
          (hyps:(form->bool)->bool)
          {} [95] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!cl0. presproof {IMAGE (formsubst v) cl | cl,v | cl IN hyps} cl0\n           ==> ?cl. resproof hyps cl /\\ cl0 instance_of cl")
  MP_TAC),4,3,8,91,94;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          (((!) :((form->bool)->bool)->bool)
           (\(cl :form->bool).
            ((((==>) :bool->bool->bool)
              ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                (cl :form->bool))
               ((GSPEC :((form->bool)->bool)->(form->bool)->bool)
                (\(v :form->bool).
                 (((?) :((form->bool)->bool)->bool)
                  (\(cl :form->bool).
                   (((?) :((num->term)->bool)->bool)
                    (\(v' :num->term).
                     ((((SETSPEC :(form->bool)->bool->(form->bool)->bool)
                        (v :form->bool))
                       ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                         (cl :form->bool)) (hyps :(form->bool)->bool)))
                      (((IMAGE :(form->form)->(form->bool)->form->bool)
                        ((formsubst :(num->term)->form->form)
                         (v' :num->term))) (cl :form->bool)))))))))))
             ((clause :(form->bool)->bool) (cl :form->bool))))))
         (((presproof :((form->bool)->bool)->(form->bool)->bool)
           ((GSPEC :((form->bool)->bool)->(form->bool)->bool)
            (\(v :form->bool).
             (((?) :((form->bool)->bool)->bool)
              (\(cl :form->bool).
               (((?) :((num->term)->bool)->bool)
                (\(v' :num->term).
                 ((((SETSPEC :(form->bool)->bool->(form->bool)->bool)
                    (v :form->bool))
                   ((((IN) :(form->bool)->((form->bool)->bool)->bool)
                     (cl :form->bool)) (hyps :(form->bool)->bool)))
                  (((IMAGE :(form->form)->(form->bool)->form->bool)
                    ((formsubst :(num->term)->form->form)
                     (v' :num->term))) (cl :form->bool))))))))))
          (EMPTY :form->bool))))
       (((resproof :((form->bool)->bool)->(form->bool)->bool)
         (hyps :(form->bool)->bool)) (EMPTY :form->bool))) [96]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),4,3,8,18,95;
      ~(psatisfiable:(form->bool)->bool)
       {(interp:(form->bool)->form) (cl:form->bool) | 
       (cl:form->bool) IN
       {(IMAGE:(form->form)->(form->bool)->form->bool)
        ((formsubst:(num->term)->form->form) (v':num->term))
        (cl:form->bool) | (cl:form->bool),
       (v':num->term) | (cl:form->bool) IN (hyps:(form->bool)->bool)}}
      ==> (resproof:((form->bool)->bool)->(form->bool)->bool)
          (hyps:(form->bool)->bool)
          {} [97]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] PRESPROOF_REFUTATION_COMPLETE)))),4,3,8,96;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~(psatisfiable\n        {interp cl |\n         cl IN {IMAGE(formsubst v) cl | cl,v | cl IN hyps}})")
  MP_TAC),4,3,8,16,97;
    ((!(p:form).
          (p:form) IN
          (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
          (interp:(form->bool)->form)
          (hyps:(form->bool)->bool)
          ==> (qfree:form->bool) (p:form))
     ==> ~(?(d:form->bool).
               (d:form->bool) psatisfies
               {(formsubst:(num->term)->form->form) (v':num->term)
                (p:form) | (!(x:num).
                                (v':num->term) (x:num) IN
                                (herbase:(num#num->bool)->term->bool)
                                ((functions:(form->bool)->num#num->bool)
                                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                 (interp:(form->bool)->form)
                                (hyps:(form->bool)->bool)))) /\
                           (p:form) IN
                           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                           (hyps:(form->bool)->bool)}))
    ==> (resproof:((form->bool)->bool)->(form->bool)->bool)
        (hyps:(form->bool)->bool)
        {} [98] by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),4,3,6,7;
    ((!(p:form).
          (p:form) IN
          (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
          (interp:(form->bool)->form)
          (hyps:(form->bool)->bool)
          ==> (qfree:form->bool) (p:form))
     ==> (?(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
              (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (hyps:(form->bool)->bool)))
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
              ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                {}) /\
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
              (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
              (hyps:(form->bool)->bool)) =
         (?(d:form->bool).
              (d:form->bool) psatisfies
              {(formsubst:(num->term)->form->form) (v':num->term)
               (p:form) | (!(x:num).
                               (v':num->term) (x:num) IN
                               (herbase:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (hyps:(form->bool)->bool)))) /\
                          (p:form) IN
                          (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                          (hyps:(form->bool)->bool)}))
    ==> (resproof:((form->bool)->bool)->(form->bool)->bool)
        (hyps:(form->bool)->bool)
        {} [99]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,98;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "IMAGE interp hyps") HERBRAND_THEOREM)),4,3,99;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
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
  ("@binding:Logic/resolution.ml:817:4:RESPROOF_RULES:0", {miz|!(hyps:(form->bool)->bool).
    (!(cl:form->bool).
         (cl:form->bool) IN (hyps:(form->bool)->bool)
         ==> (resproof:((form->bool)->bool)->(form->bool)->bool)
             (hyps:(form->bool)->bool)
             (cl:form->bool)) /\
    (!(cl1:form->bool) (cl2:form->bool) (cl:form->bool).
         (resproof:((form->bool)->bool)->(form->bool)->bool)
         (hyps:(form->bool)->bool)
         (cl1:form->bool) /\
         (resproof:((form->bool)->bool)->(form->bool)->bool)
         (hyps:(form->bool)->bool)
         (cl2:form->bool) /\
         (isaresolvent:(form->bool)->(form->bool)#(form->bool)->bool)
         (cl:form->bool)
         ((cl1:form->bool),(cl2:form->bool))
         ==> (resproof:((form->bool)->bool)->(form->bool)->bool)
             (hyps:(form->bool)->bool)
             (cl:form->bool)) [1]
proof
  (((!) :((num->term)->bool)->bool)
   (\(i :num->term).
    (((!) :((form->bool)->bool)->bool)
     (\(ps2 :form->bool).
      (((!) :((form->bool)->bool)->bool)
       (\(ps1 :form->bool).
        (((!) :((form->bool)->bool)->bool)
         (\(cl2 :form->bool).
          (((!) :((form->bool)->bool)->bool)
           (\(cl1 :form->bool).
            (((!) :((form->bool)->bool)->bool)
             (\(cl :form->bool).
              (((!) :(((form->bool)->bool)->bool)->bool)
               (\(hyps :(form->bool)->bool).
                ((((==>) :bool->bool->bool)
                  ((((=) :(form->bool)->(form->bool)->bool)
                    (cl :form->bool))
                   (((IMAGE :(form->form)->(form->bool)->form->bool)
                     ((formsubst :(num->term)->form->form)
                      ((mgu :(form->bool)->num->term)
                       ((((UNION) :(form->bool)->(form->bool)->form->bool)
                         (ps1 :form->bool))
                        ((GSPEC :(form->bool)->form->bool)
                         (\(v :form).
                          (((?) :(form->bool)->bool)
                           (\(p :form).
                            ((((SETSPEC :form->bool->form->bool)
                               (v :form))
                              ((((IN) :form->(form->bool)->bool)
                                (p :form)) (ps2 :form->bool)))
                             ((~~ :form->form) (p :form)))))))))))
                    ((((UNION) :(form->bool)->(form->bool)->form->bool)
                      ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                        (cl1 :form->bool)) (ps1 :form->bool)))
                     ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                       (((IMAGE :(form->form)->(form->bool)->form->bool)
                         ((formsubst :(num->term)->form->form)
                          (((rename :(form->bool)->(num->bool)->num->term)
                            (cl2 :form->bool))
                           ((FVS :(form->bool)->num->bool)
                            (cl1 :form->bool))))) (cl2 :form->bool)))
                      (ps2 :form->bool))))))
                 ((((==>) :bool->bool->bool)
                   (((Unifies :(num->term)->(form->bool)->bool)
                     (i :num->term))
                    ((((UNION) :(form->bool)->(form->bool)->form->bool)
                      (ps1 :form->bool))
                     ((GSPEC :(form->bool)->form->bool)
                      (\(v :form).
                       (((?) :(form->bool)->bool)
                        (\(p :form).
                         ((((SETSPEC :form->bool->form->bool)
                            (v :form))
                           ((((IN) :form->(form->bool)->bool)
                             (p :form)) (ps2 :form->bool)))
                          ((~~ :form->form) (p :form))))))))))
                  ((((==>) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((=) :(form->bool)->(form->bool)->bool)
                       (ps2 :form->bool)) (EMPTY :form->bool))))
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((=) :(form->bool)->(form->bool)->bool)
                        (ps1 :form->bool)) (EMPTY :form->bool))))
                    ((((==>) :bool->bool->bool)
                      ((((SUBSET) :(form->bool)->(form->bool)->bool)
                        (ps2 :form->bool))
                       (((IMAGE :(form->form)->(form->bool)->form->bool)
                         ((formsubst :(num->term)->form->form)
                          (((rename :(form->bool)->(num->bool)->num->term)
                            (cl2 :form->bool))
                           ((FVS :(form->bool)->num->bool)
                            (cl1 :form->bool))))) (cl2 :form->bool))))
                     ((((==>) :bool->bool->bool)
                       ((((SUBSET) :(form->bool)->(form->bool)->bool)
                         (ps1 :form->bool)) (cl1 :form->bool)))
                      ((((==>) :bool->bool->bool)
                        (((resproof :((form->bool)->bool)->(form->bool)->bool)
                          (hyps :(form->bool)->bool))
                         (cl2 :form->bool)))
                       ((((==>) :bool->bool->bool)
                         (((resproof :((form->bool)->bool)->(form->bool)->bool)
                           (hyps :(form->bool)->bool))
                          (cl1 :form->bool)))
                        (((resproof :((form->bool)->bool)->(form->bool)->bool)
                          (hyps :(form->bool)->bool)) (cl :form->bool)))))))))))))))))))))))) [2]
  proof
    let i be num->term;
    let ps2 ps1 cl2 cl1 cl be form->bool;
    let hyps be (form->bool)->bool;
    assume (cl:form->bool) =
           (IMAGE:(form->form)->(form->bool)->form->bool)
           ((formsubst:(num->term)->form->form)
           ((mgu:(form->bool)->num->term)
           ((ps1:form->bool) UNION
            {(~~ :form->form) (p:form) | (p:form) IN (ps2:form->bool)})))
           ((cl1:form->bool) DIFF (ps1:form->bool) UNION
            (IMAGE:(form->form)->(form->bool)->form->bool)
            ((formsubst:(num->term)->form->form)
            ((rename:(form->bool)->(num->bool)->num->term)
             (cl2:form->bool)
            ((FVS:(form->bool)->num->bool) (cl1:form->bool))))
            (cl2:form->bool) DIFF
            (ps2:form->bool)) [3];
    assume (Unifies:(num->term)->(form->bool)->bool) (i:num->term)
           ((ps1:form->bool) UNION
            {(~~ :form->form) (p:form) | (p:form) IN (ps2:form->bool)}) [4];
    assume ~((ps2:form->bool) = {}) [5];
    assume ~((ps1:form->bool) = {}) [6];
    assume (ps2:form->bool) SUBSET
           (IMAGE:(form->form)->(form->bool)->form->bool)
           ((formsubst:(num->term)->form->form)
           ((rename:(form->bool)->(num->bool)->num->term)
            (cl2:form->bool)
           ((FVS:(form->bool)->num->bool) (cl1:form->bool))))
           (cl2:form->bool) [7];
    assume (ps1:form->bool) SUBSET (cl1:form->bool) [8];
    assume (resproof:((form->bool)->bool)->(form->bool)->bool)
           (hyps:(form->bool)->bool)
           (cl2:form->bool) [9];
    assume (resproof:((form->bool)->bool)->(form->bool)->bool)
           (hyps:(form->bool)->bool)
           (cl1:form->bool) [10];
    (Unifies:(num->term)->(form->bool)->bool) (i:num->term)
    ((ps1:form->bool) UNION
     {(~~ :form->form) (p:form) | (p:form) IN (ps2:form->bool)}) [11]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,7,6,5,4,3;
    ?(i:num->term).
        (Unifies:(num->term)->(form->bool)->bool) (i:num->term)
        ((ps1:form->bool) UNION
         {(~~ :form->form) (p:form) | (p:form) IN (ps2:form->bool)}) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "i:num->term")),10,9,8,7,6,5,4,3,11;
    ((((/\) :bool->bool->bool)
    (((resproof :((form->bool)->bool)->(form->bool)->bool)
    (hyps :(form->bool)->bool)) (cl1 :form->bool)))
    ((((/\) :bool->bool->bool)
    (((resproof :((form->bool)->bool)->(form->bool)->bool)
     (hyps :(form->bool)->bool)) (cl2 :form->bool)))
    ((((/\) :bool->bool->bool)
    ((((=) :(form->bool)->(form->bool)->bool)
      (((IMAGE :(form->form)->(form->bool)->form->bool)
        ((formsubst :(num->term)->form->form)
         (((rename :(form->bool)->(num->bool)->num->term)
           (cl2 :form->bool))
          ((FVS :(form->bool)->num->bool) (cl1 :form->bool)))))
       (cl2 :form->bool)))
     (((IMAGE :(form->form)->(form->bool)->form->bool)
       ((formsubst :(num->term)->form->form)
        (((rename :(form->bool)->(num->bool)->num->term)
          (cl2 :form->bool))
         ((FVS :(form->bool)->num->bool) (cl1 :form->bool)))))
      (cl2 :form->bool))))
    ((((/\) :bool->bool->bool)
     ((((SUBSET) :(form->bool)->(form->bool)->bool) (ps1 :form->bool))
      (cl1 :form->bool)))
    ((((/\) :bool->bool->bool)
      ((((SUBSET) :(form->bool)->(form->bool)->bool) (ps2 :form->bool))
       (((IMAGE :(form->form)->(form->bool)->form->bool)
         ((formsubst :(num->term)->form->form)
          (((rename :(form->bool)->(num->bool)->num->term)
            (cl2 :form->bool))
           ((FVS :(form->bool)->num->bool) (cl1 :form->bool)))))
        (cl2 :form->bool))))
     ((((/\) :bool->bool->bool)
       (((~) :bool->bool)
        ((((=) :(form->bool)->(form->bool)->bool) (ps1 :form->bool))
         (EMPTY :form->bool))))
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(form->bool)->(form->bool)->bool) (ps2 :form->bool))
          (EMPTY :form->bool))))
       ((((/\) :bool->bool->bool)
         (((?) :((num->term)->bool)->bool)
          (\(i :num->term).
           (((Unifies :(num->term)->(form->bool)->bool) (i :num->term))
            ((((UNION) :(form->bool)->(form->bool)->form->bool)
              (ps1 :form->bool))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (ps2 :form->bool))) ((~~ :form->form) (p :form))))))))))))
        ((((=) :(num->term)->(num->term)->bool)
          ((mgu :(form->bool)->num->term)
           ((((UNION) :(form->bool)->(form->bool)->form->bool)
             (ps1 :form->bool))
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (ps2 :form->bool))) ((~~ :form->form) (p :form))))))))))
         ((mgu :(form->bool)->num->term)
          ((((UNION) :(form->bool)->(form->bool)->form->bool)
            (ps1 :form->bool))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (ps2 :form->bool))) ((~~ :form->form) (p :form)))))))))))))))))) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,7,6,5,4,3,12;
    (((?) :((form->bool)->bool)->bool)
     (\(cl2' :form->bool).
      ((((/\) :bool->bool->bool)
        (((resproof :((form->bool)->bool)->(form->bool)->bool)
          (hyps :(form->bool)->bool)) (cl1 :form->bool)))
       ((((/\) :bool->bool->bool)
         (((resproof :((form->bool)->bool)->(form->bool)->bool)
           (hyps :(form->bool)->bool)) (cl2' :form->bool)))
        ((((/\) :bool->bool->bool)
          ((((=) :(form->bool)->(form->bool)->bool)
            (((IMAGE :(form->form)->(form->bool)->form->bool)
              ((formsubst :(num->term)->form->form)
               (((rename :(form->bool)->(num->bool)->num->term)
                 (cl2' :form->bool))
                ((FVS :(form->bool)->num->bool) (cl1 :form->bool)))))
             (cl2' :form->bool)))
           (((IMAGE :(form->form)->(form->bool)->form->bool)
             ((formsubst :(num->term)->form->form)
              (((rename :(form->bool)->(num->bool)->num->term)
                (cl2 :form->bool))
               ((FVS :(form->bool)->num->bool) (cl1 :form->bool)))))
            (cl2 :form->bool))))
         ((((/\) :bool->bool->bool)
           ((((SUBSET) :(form->bool)->(form->bool)->bool)
             (ps1 :form->bool)) (cl1 :form->bool)))
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(form->bool)->(form->bool)->bool)
              (ps2 :form->bool))
             (((IMAGE :(form->form)->(form->bool)->form->bool)
               ((formsubst :(num->term)->form->form)
                (((rename :(form->bool)->(num->bool)->num->term)
                  (cl2 :form->bool))
                 ((FVS :(form->bool)->num->bool) (cl1 :form->bool)))))
              (cl2 :form->bool))))
           ((((/\) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :(form->bool)->(form->bool)->bool)
                (ps1 :form->bool)) (EMPTY :form->bool))))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :(form->bool)->(form->bool)->bool)
                 (ps2 :form->bool)) (EMPTY :form->bool))))
             ((((/\) :bool->bool->bool)
               (((?) :((num->term)->bool)->bool)
                (\(i :num->term).
                 (((Unifies :(num->term)->(form->bool)->bool)
                   (i :num->term))
                  ((((UNION) :(form->bool)->(form->bool)->form->bool)
                    (ps1 :form->bool))
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :(form->bool)->bool)
                      (\(p :form).
                       ((((SETSPEC :form->bool->form->bool) (v :form))
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          (ps2 :form->bool)))
                        ((~~ :form->form) (p :form))))))))))))
              ((((=) :(num->term)->(num->term)->bool)
                ((mgu :(form->bool)->num->term)
                 ((((UNION) :(form->bool)->(form->bool)->form->bool)
                   (ps1 :form->bool))
                  ((GSPEC :(form->bool)->form->bool)
                   (\(v :form).
                    (((?) :(form->bool)->bool)
                     (\(p :form).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (ps2 :form->bool)))
                       ((~~ :form->form) (p :form))))))))))
               ((mgu :(form->bool)->num->term)
                ((((UNION) :(form->bool)->(form->bool)->form->bool)
                  (ps1 :form->bool))
                 ((GSPEC :(form->bool)->form->bool)
                  (\(v :form).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (ps2 :form->bool)))
                      ((~~ :form->form) (p :form)))))))))))))))))))) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "cl2:form->bool")),10,9,8,7,6,5,4,3,13;
    (resproof:((form->bool)->bool)->(form->bool)->bool)
    (hyps:(form->bool)->bool)
    ((IMAGE:(form->form)->(form->bool)->form->bool)
     ((formsubst:(num->term)->form->form)
     ((mgu:(form->bool)->num->term)
     ((ps1:form->bool) UNION
      {(~~ :form->form) (p:form) | (p:form) IN (ps2:form->bool)})))
    ((cl1:form->bool) DIFF (ps1:form->bool) UNION
     (IMAGE:(form->form)->(form->bool)->form->bool)
     ((formsubst:(num->term)->form->form)
     ((rename:(form->bool)->(num->bool)->num->term) (cl2:form->bool)
     ((FVS:(form->bool)->num->bool) (cl1:form->bool))))
     (cl2:form->bool) DIFF
     (ps2:form->bool))) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL resproof_RULES))),10,9,8,7,6,5,4,3,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,7,6,5,4,3,15;
  (((!) :(((form->bool)->bool)->bool)->bool)
   (\(hyps :(form->bool)->bool).
    (((!) :((form->bool)->bool)->bool)
     (\(cl1 :form->bool).
      (((!) :((form->bool)->bool)->bool)
       (\(cl2 :form->bool).
        (((!) :((form->bool)->bool)->bool)
         (\(cl :form->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((resproof :((form->bool)->bool)->(form->bool)->bool)
                (hyps :(form->bool)->bool)) (cl1 :form->bool)))
             ((((/\) :bool->bool->bool)
               (((resproof :((form->bool)->bool)->(form->bool)->bool)
                 (hyps :(form->bool)->bool)) (cl2 :form->bool)))
              (((?) :((form->bool)->bool)->bool)
               (\(ps1 :form->bool).
                (((?) :((form->bool)->bool)->bool)
                 (\(ps2 :form->bool).
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(form->bool)->(form->bool)->bool)
                      (ps1 :form->bool)) (cl1 :form->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(form->bool)->(form->bool)->bool)
                       (ps2 :form->bool))
                      (((IMAGE :(form->form)->(form->bool)->form->bool)
                        ((formsubst :(num->term)->form->form)
                         (((rename :(form->bool)->(num->bool)->num->term)
                           (cl2 :form->bool))
                          ((FVS :(form->bool)->num->bool)
                           (cl1 :form->bool))))) (cl2 :form->bool))))
                    ((((/\) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((=) :(form->bool)->(form->bool)->bool)
                         (ps1 :form->bool)) (EMPTY :form->bool))))
                     ((((/\) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :(form->bool)->(form->bool)->bool)
                          (ps2 :form->bool)) (EMPTY :form->bool))))
                      ((((/\) :bool->bool->bool)
                        (((?) :((num->term)->bool)->bool)
                         (\(i :num->term).
                          (((Unifies :(num->term)->(form->bool)->bool)
                            (i :num->term))
                           ((((UNION) :(form->bool)->(form->bool)->form->bool)
                             (ps1 :form->bool))
                            ((GSPEC :(form->bool)->form->bool)
                             (\(v :form).
                              (((?) :(form->bool)->bool)
                               (\(p :form).
                                ((((SETSPEC :form->bool->form->bool)
                                   (v :form))
                                  ((((IN) :form->(form->bool)->bool)
                                    (p :form)) (ps2 :form->bool)))
                                 ((~~ :form->form) (p :form))))))))))))
                       ((((=) :(form->bool)->(form->bool)->bool)
                         (cl :form->bool))
                        (((IMAGE :(form->form)->(form->bool)->form->bool)
                          ((formsubst :(num->term)->form->form)
                           ((mgu :(form->bool)->num->term)
                            ((((UNION) :(form->bool)->(form->bool)->form->bool)
                              (ps1 :form->bool))
                             ((GSPEC :(form->bool)->form->bool)
                              (\(v :form).
                               (((?) :(form->bool)->bool)
                                (\(p :form).
                                 ((((SETSPEC :form->bool->form->bool)
                                    (v :form))
                                   ((((IN) :form->(form->bool)->bool)
                                     (p :form)) (ps2 :form->bool)))
                                  ((~~ :form->form) (p :form)))))))))))
                         ((((UNION) :(form->bool)->(form->bool)->form->bool)
                           ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                             (cl1 :form->bool)) (ps1 :form->bool)))
                          ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                            (((IMAGE :(form->form)->(form->bool)->form->bool)
                              ((formsubst :(num->term)->form->form)
                               (((rename :(form->bool)->(num->bool)->num->term)
                                 (cl2 :form->bool))
                                ((FVS :(form->bool)->num->bool)
                                 (cl1 :form->bool)))))
                             (cl2 :form->bool))) (ps2 :form->bool)))))))))))))))))
           (((resproof :((form->bool)->bool)->(form->bool)->bool)
             (hyps :(form->bool)->bool)) (cl :form->bool))))))))))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (((!) :(((form->bool)->bool)->bool)->bool)
   (\(hyps :(form->bool)->bool).
    ((((/\) :bool->bool->bool)
      (((!) :((form->bool)->bool)->bool)
       (\(cl :form->bool).
        ((((==>) :bool->bool->bool)
          ((((IN) :(form->bool)->((form->bool)->bool)->bool)
            (cl :form->bool)) (hyps :(form->bool)->bool)))
         (((resproof :((form->bool)->bool)->(form->bool)->bool)
           (hyps :(form->bool)->bool)) (cl :form->bool))))))
     (((!) :((form->bool)->bool)->bool)
      (\(cl1 :form->bool).
       (((!) :((form->bool)->bool)->bool)
        (\(cl2 :form->bool).
         (((!) :((form->bool)->bool)->bool)
          (\(cl :form->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((resproof :((form->bool)->bool)->(form->bool)->bool)
                 (hyps :(form->bool)->bool)) (cl1 :form->bool)))
              ((((/\) :bool->bool->bool)
                (((resproof :((form->bool)->bool)->(form->bool)->bool)
                  (hyps :(form->bool)->bool)) (cl2 :form->bool)))
               (((?) :((form->bool)->bool)->bool)
                (\(ps1 :form->bool).
                 (((?) :((form->bool)->bool)->bool)
                  (\(ps2 :form->bool).
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(form->bool)->(form->bool)->bool)
                       (ps1 :form->bool)) (cl1 :form->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(form->bool)->(form->bool)->bool)
                        (ps2 :form->bool))
                       (((IMAGE :(form->form)->(form->bool)->form->bool)
                         ((formsubst :(num->term)->form->form)
                          (((rename :(form->bool)->(num->bool)->num->term)
                            (cl2 :form->bool))
                           ((FVS :(form->bool)->num->bool)
                            (cl1 :form->bool))))) (cl2 :form->bool))))
                     ((((/\) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :(form->bool)->(form->bool)->bool)
                          (ps1 :form->bool)) (EMPTY :form->bool))))
                      ((((/\) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :(form->bool)->(form->bool)->bool)
                           (ps2 :form->bool)) (EMPTY :form->bool))))
                       ((((/\) :bool->bool->bool)
                         (((?) :((num->term)->bool)->bool)
                          (\(i :num->term).
                           (((Unifies :(num->term)->(form->bool)->bool)
                             (i :num->term))
                            ((((UNION) :(form->bool)->(form->bool)->form->bool)
                              (ps1 :form->bool))
                             ((GSPEC :(form->bool)->form->bool)
                              (\(v :form).
                               (((?) :(form->bool)->bool)
                                (\(p :form).
                                 ((((SETSPEC :form->bool->form->bool)
                                    (v :form))
                                   ((((IN) :form->(form->bool)->bool)
                                     (p :form)) (ps2 :form->bool)))
                                  ((~~ :form->form) (p :form))))))))))))
                        ((((=) :(form->bool)->(form->bool)->bool)
                          (cl :form->bool))
                         (((IMAGE :(form->form)->(form->bool)->form->bool)
                           ((formsubst :(num->term)->form->form)
                            ((mgu :(form->bool)->num->term)
                             ((((UNION) :(form->bool)->(form->bool)->form->bool)
                               (ps1 :form->bool))
                              ((GSPEC :(form->bool)->form->bool)
                               (\(v :form).
                                (((?) :(form->bool)->bool)
                                 (\(p :form).
                                  ((((SETSPEC :form->bool->form->bool)
                                     (v :form))
                                    ((((IN) :form->(form->bool)->bool)
                                      (p :form)) (ps2 :form->bool)))
                                   ((~~ :form->form) (p :form)))))))))))
                          ((((UNION) :(form->bool)->(form->bool)->form->bool)
                            ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                              (cl1 :form->bool)) (ps1 :form->bool)))
                           ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                             (((IMAGE :(form->form)->(form->bool)->form->bool)
                               ((formsubst :(num->term)->form->form)
                                (((rename :(form->bool)->(num->bool)->num->term)
                                  (cl2 :form->bool))
                                 ((FVS :(form->bool)->num->bool)
                                  (cl1 :form->bool)))))
                              (cl2 :form->bool))) (ps2 :form->bool)))))))))))))))))
            (((resproof :((form->bool)->bool)->(form->bool)->bool)
              (hyps :(form->bool)->bool)) (cl :form->bool)))))))))))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [resproof_RULES]),16;
  (((!) :(((form->bool)->bool)->bool)->bool)
   (\(hyps :(form->bool)->bool).
    ((((/\) :bool->bool->bool)
      (((!) :((form->bool)->bool)->bool)
       (\(cl :form->bool).
        ((((==>) :bool->bool->bool)
          ((((IN) :(form->bool)->((form->bool)->bool)->bool)
            (cl :form->bool)) (hyps :(form->bool)->bool)))
         (((resproof :((form->bool)->bool)->(form->bool)->bool)
           (hyps :(form->bool)->bool)) (cl :form->bool))))))
     (((!) :((form->bool)->bool)->bool)
      (\(cl1 :form->bool).
       (((!) :((form->bool)->bool)->bool)
        (\(cl2 :form->bool).
         (((!) :((form->bool)->bool)->bool)
          (\(cl :form->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((resproof :((form->bool)->bool)->(form->bool)->bool)
                 (hyps :(form->bool)->bool)) (cl1 :form->bool)))
              ((((/\) :bool->bool->bool)
                (((resproof :((form->bool)->bool)->(form->bool)->bool)
                  (hyps :(form->bool)->bool)) (cl2 :form->bool)))
               (((LET :((form->bool)->bool)->(form->bool)->bool)
                 (\(cl2' :form->bool).
                  ((LET_END :bool->bool)
                   (((?) :((form->bool)->bool)->bool)
                    (\(ps1 :form->bool).
                     (((?) :((form->bool)->bool)->bool)
                      (\(ps2 :form->bool).
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(form->bool)->(form->bool)->bool)
                           (ps1 :form->bool)) (cl1 :form->bool)))
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(form->bool)->(form->bool)->bool)
                            (ps2 :form->bool)) (cl2' :form->bool)))
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :(form->bool)->(form->bool)->bool)
                              (ps1 :form->bool)) (EMPTY :form->bool))))
                          ((((/\) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :(form->bool)->(form->bool)->bool)
                               (ps2 :form->bool)) (EMPTY :form->bool))))
                           ((((/\) :bool->bool->bool)
                             (((?) :((num->term)->bool)->bool)
                              (\(i :num->term).
                               (((Unifies :(num->term)->(form->bool)->bool)
                                 (i :num->term))
                                ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                  (ps1 :form->bool))
                                 ((GSPEC :(form->bool)->form->bool)
                                  (\(v :form).
                                   (((?) :(form->bool)->bool)
                                    (\(p :form).
                                     ((((SETSPEC :form->bool->form->bool)
                                        (v :form))
                                       ((((IN) :form->(form->bool)->bool)
                                         (p :form)) (ps2 :form->bool)))
                                      ((~~ :form->form) (p :form))))))))))))
                            (((LET :((num->term)->bool)->(num->term)->bool)
                              (\(i :num->term).
                               ((LET_END :bool->bool)
                                ((((=) :(form->bool)->(form->bool)->bool)
                                  (cl :form->bool))
                                 (((IMAGE :(form->form)->(form->bool)->form->bool)
                                   ((formsubst :(num->term)->form->form)
                                    (i :num->term)))
                                  ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                    ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                      (cl1 :form->bool))
                                     (ps1 :form->bool)))
                                   ((((DIFF) :(form->bool)->(form->bool)->form->bool)
                                     (cl2' :form->bool))
                                    (ps2 :form->bool))))))))
                             ((mgu :(form->bool)->num->term)
                              ((((UNION) :(form->bool)->(form->bool)->form->bool)
                                (ps1 :form->bool))
                               ((GSPEC :(form->bool)->form->bool)
                                (\(v :form).
                                 (((?) :(form->bool)->bool)
                                  (\(p :form).
                                   ((((SETSPEC :form->bool->form->bool)
                                      (v :form))
                                     ((((IN) :form->(form->bool)->bool)
                                       (p :form)) (ps2 :form->bool)))
                                    ((~~ :form->form) (p :form))))))))))))))))))))))
                (((IMAGE :(form->form)->(form->bool)->form->bool)
                  ((formsubst :(num->term)->form->form)
                   (((rename :(form->bool)->(num->bool)->num->term)
                     (cl2 :form->bool))
                    ((FVS :(form->bool)->num->bool) (cl1 :form->bool)))))
                 (cl2 :form->bool))))))
            (((resproof :((form->bool)->bool)->(form->bool)->bool)
              (hyps :(form->bool)->bool)) (cl :form->bool)))))))))))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (TOP_DEPTH_CONV let_CONV)),17;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [isaresolvent]),18;
|miz}));;

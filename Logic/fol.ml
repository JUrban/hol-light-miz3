(* ========================================================================= *)
(* Formalization of semantics and basic model theory of first order logic.   *)
(* ========================================================================= *)

let EXPAND_TAC s = FIRST_ASSUM(SUBST1_TAC o SYM o
  check((=) s o fst o dest_var o rhs o concl)) THEN BETA_TAC;;

let LIST_UNION = new_recursive_definition list_RECURSION
  `(LIST_UNION [] = {}) /\
   (LIST_UNION (CONS h t) = h UNION (LIST_UNION t))`;;

let LIST_UNION_FINITE = Miz3_inline.prove
 (`!l. ALL FINITE l ==> FINITE(LIST_UNION l)`,
  ("@binding:Logic/fol.ml:12:4:LIST_UNION_FINITE:0", {miz|!(l:(?185239->bool)list). (ALL FINITE l ==> FINITE (LIST_UNION l))
proof
  set P = (\l:(?185239->bool)list. ALL FINITE l ==> FINITE (LIST_UNION l));
  (P []) [empty] by SIMP_TAC, FINITE_RULES, LIST_UNION;
  now [step]
    let h be ?185239->bool;
    let t be (?185239->bool)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, FINITE_UNION, LIST_UNION, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let IN_LIST_UNION = Miz3_inline.prove
 (`!x l. x IN (LIST_UNION l) <=> EX (\s. x IN s) l`,
  ("@binding:Logic/fol.ml:17:4:IN_LIST_UNION:0", {miz|!(x:?185262) l. (x IN LIST_UNION l <=> EX (\s. x IN s) l)
proof
  let x be ?185262;
  set P = (\l:(?185262->bool)list. x IN LIST_UNION l <=> EX (\s. x IN s) l);
  (P []) [empty] by SIMP_TAC, EX, LIST_UNION, NOT_IN_EMPTY;
  now [step]
    let h be ?185262->bool;
    let t be (?185262->bool)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, EX, IN_UNION, LIST_UNION, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let LIST_UNION_APPEND = Miz3_inline.prove
 (`!l1 l2. LIST_UNION(APPEND l1 l2) = (LIST_UNION l1) UNION (LIST_UNION l2)`,
  ("@binding:Logic/fol.ml:22:4:LIST_UNION_APPEND:0", {miz|!(l1:(?185287->bool)list) l2. (LIST_UNION (APPEND l1 l2) = LIST_UNION l1 UNION LIST_UNION l2)
proof
  (!(l2 :(?185287->bool)list).
   LIST_UNION (APPEND [] l2) = LIST_UNION [] UNION LIST_UNION l2) [base] by ASM_REWRITE_TAC [LIST_UNION; APPEND; UNION_EMPTY; GSYM UNION_ASSOC];
  now [step]
    let h be ?185287->bool;
    let t be (?185287->bool)list;
    assume forall l2. LIST_UNION (APPEND t l2) = LIST_UNION t UNION LIST_UNION l2 [hyp];
    thus forall l2.
        LIST_UNION (APPEND (CONS h t) l2) =
        LIST_UNION (CONS h t) UNION LIST_UNION l2 by ASM_REWRITE_TAC [LIST_UNION; APPEND; UNION_EMPTY; GSYM UNION_ASSOC], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Nested type of terms.                                                     *)
(* ------------------------------------------------------------------------- *)

let term_raw_INDUCT,term_raw_RECURSION = define_type
  "term = V num | Fn num (term list)";;

(* ------------------------------------------------------------------------- *)
(* Manually extract "nested" version of induction and recursion.             *)
(* One day, this will be automated; it's really pretty trivial.              *)
(* ------------------------------------------------------------------------- *)

let term_INDUCT = Miz3_inline.prove
 (`!P. (!v. P(V v)) /\ (!s l. ALL P l ==> P(Fn s l)) ==> !t. P t`,
  ("@binding:Logic/fol.ml:39:4:term_INDUCT:0", {miz|forall P.
    (forall v. P (V v)) /\ (forall s l. ALL P l ==> P (Fn s l))
    ==> (forall t. P t)
proof
  let P be term->bool;
  assume (forall v. P (V v)) /\ (forall s l. ALL P l ==> P (Fn s l)) [hyp];
  let t be term;
qed by (MP_TAC
  (SPECL [`P:term->bool`; `ALL(P:term->bool)`]
     term_raw_INDUCT) THEN ASM_SIMP_TAC [ALL]), hyp;
|miz}));;

let term_RECURSION = Miz3_inline.prove
 (`!f h. ?fn:term->Z.
        (!v. fn(V v) = f v) /\
        (!s l. fn(Fn s l) = h s l (MAP fn l))`,
  ("@binding:Logic/fol.ml:45:4:term_RECURSION:0", {miz|!(f:num->Z) h. (exists fn.
    (forall v. fn (V v) = f v) /\
    (forall s l. fn (Fn s l) = h s l (MAP fn l)))
proof
  let f be num->Z;
  let h be num->(term)list->(Z)list->Z;
  now [sufficient3]
    let mf be (term)list->(Z)list;
    let fn be term->Z;
    assume forall a. fn (V a) = f a [hyp];
    assume forall a0 a1. fn (Fn a0 a1) = h a0 a1 (mf a1) [hyp2];
    assume (mf [] = []) [hyp3];
    assume forall a0 a1. mf (CONS a0 a1) = CONS (fn a0) (mf a1) [hyp4];
    thus exists fn.
        (forall v. fn (V v) = f v) /\
        (forall s l. fn (Fn s l) = h s l (MAP fn l))
    proof
      forall s l. h s l (mf l) = h s l (MAP fn l) [sufficient5]
      proof
        let s be num;
        let l be (term)list;
        (mf [] = MAP fn []) [base] by ASM_REWRITE_TAC [MAP], hyp3;
        now [step]
          let h' be term;
          let t be (term)list;
          assume mf t = MAP fn t [hyp5];
          thus mf (CONS h' t) = MAP fn (CONS h' t) by ASM_REWRITE_TAC [MAP], hyp4, hyp5;
        end;
        forall l. mf l = MAP fn l [sufficient7] by LIST_INDUCT_TAC, base, step;
        mf l = MAP fn l [sufficient6] by SPEC_TAC (`l:term list`, `l:term list`), hyp, hyp2, hyp3, hyp4, sufficient7;
      qed by AP_TERM_TAC, sufficient6;
      (forall v. fn (V v) = f v) /\
      (forall s l. fn (Fn s l) = h s l (MAP fn l)) [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient5;
    qed by EXISTS_TAC `fn:term ->Z`, hyp, hyp2, hyp3, hyp4, sufficient4;
  end;
  (exists fn0 fn1.
       (forall a. fn1 (V a) = f a) /\
       (forall a0 a1. fn1 (Fn a0 a1) = h a0 a1 (fn0 a1)) /\
       fn0 [] = [] /\
       (forall a0 a1. fn0 (CONS a0 a1) = CONS (fn1 a0) (fn0 a1)))
  ==> (exists fn.
           (forall v. fn (V v) = f v) /\
           (forall s l. fn (Fn s l) = h s l (MAP fn l))) [sufficient2] by DISCH_THEN
    (X_CHOOSE_THEN `mf:(term)list->(Z)list`
       (X_CHOOSE_THEN `fn:term ->Z` STRIP_ASSUME_TAC)), sufficient3;
  (exists fn0 fn1.
       (forall a. fn1 (V a) = f a) /\
       (forall a0 a1. fn1 (Fn a0 a1) = h a0 a1 (fn0 a1)) /\
       fn0 [] = [] /\
       (forall a0 a1.
            fn0 (CONS a0 a1) =
            (\x y z w. CONS z w) a0 a1 (fn1 a0) (fn0 a1)))
  ==> (exists fn.
           (forall v. fn (V v) = f v) /\
           (forall s l. fn (Fn s l) = h s l (MAP fn l))) [sufficient] by REWRITE_TAC [], sufficient2;
qed by MP_TAC
  (ISPECL
     [`f:num->Z`;
     `h:num->(term)list->(Z)list->Z`;
     `[]:(Z)list`;
     `\(x:term) (y:term list) (z:Z) (w:Z list).
                                CONS z w`]
     term_raw_RECURSION), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General Skolemizing hack to allow fixed initial parameters in nested      *)
(* recursive defs. Note that (prima facie) variable ones aren't justified.   *)
(* ------------------------------------------------------------------------- *)

let new_nested_recursive_definition ax tm =
  let expat = lhand(snd(strip_forall(hd(conjuncts tm)))) in
  let ev,allargs = strip_comb expat in
  let pargs = butlast allargs in
  let tm' = mk_exists(ev,list_mk_forall(pargs,tm)) in
  let rawprover = prove_recursive_functions_exist ax in
  let eth = prove(tm',
                  REWRITE_TAC[GSYM SKOLEM_THM] THEN
                  REPEAT GEN_TAC THEN
                  W(ACCEPT_TAC o rawprover o snd o dest_exists o snd)) in
  SPECL pargs (new_specification [fst(dest_var ev)] eth);;

(* ------------------------------------------------------------------------- *)
(* Standard consequences.                                                    *)
(* ------------------------------------------------------------------------- *)

let term_INJ = (Miz3_inline.theorem "@binding:Logic/fol.ml:82:4:term_INJ:0" {miz|(!v v'. (V v = V v') = v = v') /\
(!s l s' l'. (Fn s l = Fn s' l') = (s = s' /\ l = l')) [1] by ACCEPT_TAC (prove_constructors_injective term_RECURSION);
|miz});;

let term_DISTINCT = (Miz3_inline.theorem "@binding:Logic/fol.ml:84:4:term_DISTINCT:0" {miz|!v s' l'. ~(V v = Fn s' l') [1] by ACCEPT_TAC (prove_constructors_distinct term_RECURSION);
|miz});;

let term_CASES = (Miz3_inline.theorem "@binding:Logic/fol.ml:86:4:term_CASES:0" {miz|!t. (?v. t = V v) \/ (?s l. t = Fn s l) [1] by ACCEPT_TAC (prove_cases_thm term_INDUCT);
|miz});;

(* ------------------------------------------------------------------------- *)
(* Definition of formulas.                                                   *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("-->",(13,"right"));;

let form_INDUCTION,form_RECURSION =
  define_type "form = False
                    | Atom num (term list)
                    | --> form form
                    | !! num form";;

let form_INJ = (Miz3_inline.theorem "@binding:Logic/fol.ml:100:4:form_INJ:0" {miz|(!a0 a1 a0' a1'. (Atom a0 a1 = Atom a0' a1') = (a0 = a0' /\ a1 = a1')) /\
(!a0 a1 a0' a1'. (a0 --> a1 = a0' --> a1') = (a0 = a0' /\ a1 = a1')) /\
(!a0 a1 a0' a1'. (!! a0 a1 = !! a0' a1') = (a0 = a0' /\ a1 = a1')) [1] by ACCEPT_TAC (prove_constructors_injective form_RECURSION);
|miz});;

let form_DISTINCT = (Miz3_inline.theorem "@binding:Logic/fol.ml:102:4:form_DISTINCT:0" {miz|(!a0' a1'. ~(False = Atom a0' a1')) /\
(!a0' a1'. ~(False = a0' --> a1')) /\
(!a0' a1'. ~(False = !! a0' a1')) /\
(!a0 a1 a0' a1'. ~(Atom a0 a1 = a0' --> a1')) /\
(!a0 a1 a0' a1'. ~(Atom a0 a1 = !! a0' a1')) /\
(!a0 a1 a0' a1'. ~(a0 --> a1 = !! a0' a1')) [1] by ACCEPT_TAC (prove_constructors_distinct form_RECURSION);
|miz});;

let form_CASES = (Miz3_inline.theorem "@binding:Logic/fol.ml:104:4:form_CASES:0" {miz|!x.
    x = False \/
    (?a0 a1. x = Atom a0 a1) \/
    (?a0 a1. x = a0 --> a1) \/
    (?a0 a1. x = !! a0 a1) [1] by ACCEPT_TAC (prove_cases_thm form_INDUCTION);
|miz});;

(* ------------------------------------------------------------------------- *)
(* Definitions of other connectives.                                         *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("&&",(16,"right"));;
parse_as_infix("||",(14,"right"));;
parse_as_infix("<->",(12,"right"));;

let Not_DEF = new_definition
  `Not p = p --> False`;;

let True_DEF = new_definition
  `True = Not False`;;

let Or_DEF = new_definition
  `p || q = (p --> q) --> q`;;

let And_DEF = new_definition
  `p && q = Not (Not p || Not q)`;;

let Iff_DEF = new_definition
  `(p <-> q) = (p --> q) && (q --> p)`;;

let Exists_DEF = new_definition
  `?? x p = Not(!!x (Not p))`;;

(* ------------------------------------------------------------------------- *)
(* The language of a term, formula and set of formulas.                      *)
(* ------------------------------------------------------------------------- *)

let functions_term = new_recursive_definition term_RECURSION
  `(!v. functions_term (V v) = {}) /\
   (!f l. functions_term (Fn f l) =
        (f,LENGTH l) INSERT (LIST_UNION (MAP functions_term l)))`;;

let functions_form = new_recursive_definition form_RECURSION
  `(functions_form False = {}) /\
   (functions_form (Atom a l) = LIST_UNION (MAP functions_term l)) /\
   (functions_form (p --> q) = (functions_form p) UNION (functions_form q)) /\
   (functions_form (!! x p) = functions_form p)`;;

let predicates_form = new_recursive_definition form_RECURSION
  `(predicates_form False = {}) /\
   (predicates_form (Atom a l) = {(a,LENGTH l)}) /\
   (predicates_form (p --> q) =
        (predicates_form p) UNION (predicates_form q)) /\
   (predicates_form (!! x p) = predicates_form p)`;;

let functions = new_definition
  `functions fms = UNIONS {functions_form f | f IN fms}`;;

let predicates = new_definition
  `predicates fms = UNIONS {predicates_form f | f IN fms}`;;

let language = new_definition
  `language fms = functions fms, predicates fms`;;

let FUNCTIONS_SING = Miz3_inline.prove
 (`functions {p} = functions_form p`,
  ("@binding:Logic/fol.ml:163:4:FUNCTIONS_SING:0", {miz|parameter p be form;
(functions:(form->bool)->num#num->bool) {(p:form)} =
(functions_form:form->num#num->bool) (p:form) [1]
proof
  !(x:num#num).
      (?(t:num#num->bool).
           (?(f:form).
                (f:form) = (p:form) /\
                (!(x:num#num).
                     ((x:num#num) IN (t:num#num->bool)) =
                     ((x:num#num) IN
                      (functions_form:form->num#num->bool) (f:form)))) /\
           (x:num#num) IN (t:num#num->bool)) =
      ((x:num#num) IN (functions_form:form->num#num->bool) (p:form)) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [EXTENSION; IN_INSERT; NOT_IN_EMPTY; functions; IN_ELIM_THM; IN_UNIONS]),2;
|miz}));;

let LANGUAGE_1 = Miz3_inline.prove
 (`language {p} = functions_form p,predicates_form p`,
  ("@binding:Logic/fol.ml:169:4:LANGUAGE_1:0", {miz|parameter p be form;
language {p} = functions_form p,predicates_form p
proof
  UNIONS {functions_form f | f IN {p}} = functions_form p /\
  UNIONS {predicates_form f | f IN {p}} = predicates_form p [sufficient]
  proof
    thus UNIONS {functions_form f | f IN {p}} = functions_form p
    proof
      forall x.
          x IN UNIONS {functions_form f | f IN {p}} <=> x IN functions_form p [sufficient3] by (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC []);
    qed by ONCE_REWRITE_TAC [EXTENSION], sufficient3;
    thus UNIONS {predicates_form f | f IN {p}} = predicates_form p
    proof
      forall x.
          x IN UNIONS {predicates_form f | f IN {p}} <=>
          x IN predicates_form p [sufficient2] by (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC []);
    qed by ONCE_REWRITE_TAC [EXTENSION], sufficient2;
  end;
qed by REWRITE_TAC [language; functions; predicates; PAIR_EQ], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Selecting the bits of an interpretation: domain, functions and relations. *)
(* ------------------------------------------------------------------------- *)

let Dom_DEF = new_definition
  `Dom (D:A->bool,Funs:num->(A list)->A,Preds:num->(A list)->bool) = D`;;

let Fun_DEF = new_definition
  `Fun (D:A->bool,Funs:num->(A list)->A,Preds:num->(A list)->bool) = Funs`;;

let Pred_DEF = new_definition
  `Pred (D:A->bool,Funs:num->(A list)->A,Preds:num->(A list)->bool) = Preds`;;

let MODEL_EQ = Miz3_inline.prove
 (`(M = M') <=> (Dom M = Dom M') /\ (Fun M = Fun M') /\ (Pred M = Pred M')`,
  ("@binding:Logic/fol.ml:189:4:MODEL_EQ:0", {miz|parameter M M' be (?185759->bool)#(num->(?185759)list->?185759)#(num->(?185759)list->bool);
M = M' <=> Dom M = Dom M' /\ Fun M = Fun M' /\ Pred M = Pred M'
proof
  FST M,FST (SND M),SND (SND M) = FST M',FST (SND M'),SND (SND M') <=>
  Dom (FST M,FST (SND M),SND (SND M)) =
  Dom (FST M',FST (SND M'),SND (SND M')) /\
  Fun (FST M,FST (SND M),SND (SND M)) =
  Fun (FST M',FST (SND M'),SND (SND M')) /\
  Pred (FST M,FST (SND M),SND (SND M)) =
  Pred (FST M',FST (SND M'),SND (SND M')) [sufficient] by (PURE_REWRITE_TAC [PAIR_EQ; Dom_DEF; Fun_DEF; Pred_DEF] THEN REWRITE_TAC []);
qed by exec_tactic "let detrip =\n  prove ((parse_term \"p = FST(p),FST(SND p),SND(SND p)\"), (REWRITE_TAC [])) in\nONCE_REWRITE_TAC [detrip]", sufficient;
|miz}));;

let MODEL_DECOMP = Miz3_inline.prove
 (`M = Dom M,Fun M,Pred M`,
  ("@binding:Logic/fol.ml:195:4:MODEL_DECOMP:0", {miz|parameter M be (?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool);
(M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)) =
(Dom:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->?185777->bool)
(M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)),
(Fun:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->num->(?185777)list->?185777)
(M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)),
(Pred:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->num->(?185777)list->bool)
(M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)) [1]
proof
  (Dom:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->?185777->bool)
  (M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)) =
  (Dom:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->?185777->bool)
  ((Dom:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->?185777->bool)
   (M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)),
   (Fun:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->num->(?185777)list->?185777)
   (M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)),
   (Pred:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->num->(?185777)list->bool)
   (M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool))) /\
  (Fun:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->num->(?185777)list->?185777)
  (M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)) =
  (Fun:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->num->(?185777)list->?185777)
  ((Dom:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->?185777->bool)
   (M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)),
   (Fun:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->num->(?185777)list->?185777)
   (M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)),
   (Pred:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->num->(?185777)list->bool)
   (M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool))) /\
  (Pred:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->num->(?185777)list->bool)
  (M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)) =
  (Pred:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->num->(?185777)list->bool)
  ((Dom:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->?185777->bool)
   (M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)),
   (Fun:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->num->(?185777)list->?185777)
   (M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)),
   (Pred:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool)->num->(?185777)list->bool)
   (M:(?185777->bool)#(num->(?185777)list->?185777)#(num->(?185777)list->bool))) [2]
    by REWRITE_TAC [Dom_DEF; Fun_DEF; Pred_DEF];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MODEL_EQ]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Free variables and bound variables.                                       *)
(* ------------------------------------------------------------------------- *)

let FVT = new_recursive_definition term_RECURSION
  `(!x. FVT (V x) = {x}) /\
   (!f l. FVT (Fn f l) = LIST_UNION (MAP FVT l))`;;

let FV = new_recursive_definition form_RECURSION
  `(FV False = {}) /\
   (!a l. FV (Atom a l) = LIST_UNION (MAP FVT l)) /\
   (!p q. FV (p --> q) = FV p UNION FV q) /\
   (!x p. FV (!! x p) = FV p DELETE x)`;;

let BV = new_recursive_definition form_RECURSION
  `(BV False = {}) /\
   (!a l. BV (Atom a l) = {}) /\
   (!p q. BV (p --> q) = BV p UNION BV q) /\
   (!x p. BV (!! x p) = x INSERT BV p)`;;

let FVT_FINITE = Miz3_inline.prove
 (`!t. FINITE(FVT t)`,
  ("@binding:Logic/fol.ml:219:4:FVT_FINITE:0", {miz|forall t. FINITE (FVT t)
proof
  forall l.
      ALL (\t. FINITE (FVT t)) l ==> FINITE (LIST_UNION (MAP FVT l)) [sufficient2]
  proof
    let l be (term)list;
    assume ALL (\t. FINITE (FVT t)) l [hyp];
    ALL FINITE (MAP FVT l) [sufficient3] by ASM_REWRITE_TAC [ALL_MAP; o_DEF], hyp;
  qed by MATCH_MP_TAC LIST_UNION_FINITE, sufficient3;
  (forall v. FINITE (FVT (V v))) /\
  (forall s l. ALL (\t. FINITE (FVT t)) l ==> FINITE (FVT (Fn s l))) [sufficient] by REWRITE_TAC [FVT; FINITE_RULES; FINITE_INSERT], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let FV_FINITE = Miz3_inline.prove
 (`!p. FINITE(FV p)`,
  ("@binding:Logic/fol.ml:226:4:FV_FINITE:0", {miz|forall p. FINITE (FV p)
proof
  forall a1. FINITE (LIST_UNION (MAP FVT a1)) [sufficient2]
  proof
    let a1 be (term)list;
    ALL FINITE (MAP FVT a1) [sufficient3] by REWRITE_TAC [ALL_MAP; FVT_FINITE; o_DEF; ALL_T];
  qed by MATCH_MP_TAC LIST_UNION_FINITE, sufficient3;
  FINITE (FV False) /\
  (forall a0 a1. FINITE (FV (Atom a0 a1))) /\
  (forall a0 a1.
       FINITE (FV a0) /\ FINITE (FV a1) ==> FINITE (FV (a0 --> a1))) /\
  (forall a0 a1. FINITE (FV a1) ==> FINITE (FV (!! a0 a1))) [sufficient] by ASM_REWRITE_TAC [FV; FINITE_RULES; FINITE_UNION; FINITE_DELETE], sufficient2;
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let BV_FINITE = Miz3_inline.prove
 (`!p. FINITE(BV p)`,
  ("@binding:Logic/fol.ml:233:4:BV_FINITE:0", {miz|forall p. FINITE (BV p)
proof
  FINITE (BV False) /\
  (forall a0 a1. FINITE (BV (Atom a0 a1))) /\
  (forall a0 a1.
       FINITE (BV a0) /\ FINITE (BV a1) ==> FINITE (BV (a0 --> a1))) /\
  (forall a0 a1. FINITE (BV a1) ==> FINITE (BV (!! a0 a1))) [sufficient] by ASM_REWRITE_TAC [BV; FINITE_RULES; FINITE_UNION; FINITE_INSERT];
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let FV_EXISTS = Miz3_inline.prove
 (`FV(??x p) = FV(p) DELETE x`,
  ("@binding:Logic/fol.ml:238:4:FV_EXISTS:0", {miz|parameter p be form;
parameter x be num;
(FV:form->num->bool) ((?? :num->form->form) (x:num) (p:form)) =
(FV:form->num->bool) (p:form) DELETE (x:num) [1]
proof
  ((FV:form->num->bool) (p:form) UNION {}) DELETE (x:num) UNION {} =
  (FV:form->num->bool) (p:form) DELETE (x:num) [2] by SET_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Exists_DEF; Not_DEF; FV]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Modifier for a valuation.                                                 *)
(* ------------------------------------------------------------------------- *)

let valmod = new_definition
  `valmod (x,a) v = \y. if y = x then a else v y`;;

let VALMOD_CLAUSES = Miz3_inline.prove
 (`(!v a k. valmod (k,a) v k = a) /\
   (!v a k x. ~(x = k) ==> (valmod (k,a) v x = v x))`,
  ("@binding:Logic/fol.ml:249:4:VALMOD_CLAUSES:0", {miz|(!v (a :?186025) (k :?186026).
     valmod ((k :?186026),(a :?186025)) v (k :?186026) = (a :?186025)) /\
(!v (a :?186059) k (x :?186063).
     ~((x :?186063) = k)
     ==> valmod (k,(a :?186059)) v (x :?186063) = v (x :?186063)) [1]
proof
  !k (x :?186063) (a :?186059) v.
      ~((x :?186063) = k)
      ==> (if (x :?186063) = k then (a :?186059) else v (x :?186063)) =
          v (x :?186063) [2]
  proof
    let k x be ?186063;
    let a be ?186059;
    let v be ?186063->?186059;
    x = k ==> ~T ==> a = v x [3]
    proof
      assume x = k [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
    ~(x = k) ==> ~F ==> v x = v x [5]
    proof
      assume ~(x = k) [6];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  !v (a :?186059) k (x :?186063).
      ~((x :?186063) = k)
      ==> (if (x :?186063) = k then (a :?186059) else v (x :?186063)) =
          v (x :?186063) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valmod]),7;
|miz}));;

let VALMOD_TRIV = Miz3_inline.prove
 (`!v x. valmod (x,v x) v = v`,
  ("@binding:Logic/fol.ml:255:4:VALMOD_TRIV:0", {miz|(!(v :?186084->?186080). !x. valmod (x,v x) v = v) [1]
proof
  !x x' (v :?186084->?186080).
      (if x' = x
       then (v :?186084->?186080) x
       else (v :?186084->?186080) x') =
      (v :?186084->?186080) x' [2]
  proof
    let x x' be ?186084;
    let v be ?186084->?186080;
    x' = x ==> v x = v x' [3]
    proof
      assume x' = x [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ~(x' = x) ==> v x' = v x' [5]
    proof
      assume ~(x' = x) [6];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  (!(v :?186084->?186080).
   !x x'. (if x' = x then v x else v x') = v x') [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valmod; FUN_EQ_THM]),7;
|miz}));;

let VALMOD_VALMOD = Miz3_inline.prove
 (`!v a x b. valmod (x,a) (valmod (x,b) v) = valmod (x,a) v`,
  ("@binding:Logic/fol.ml:261:4:VALMOD_VALMOD:0", {miz|!(v:?186126->?186125) a x b. (valmod (x,a) (valmod (x,b) v) = valmod (x,a) v)
proof
  let v be ?186126->?186125;
  let a be ?186125;
  let x be ?186126;
  let b be ?186125;
  forall x'.
      (if x' = x then a else if x' = x then b else v x') =
      (if x' = x then a else v x') [sufficient2]
  proof
    let x' be ?186126;
  qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []));
  (\y. if y = x then a else if y = x then b else v y) =
  (\y. if y = x then a else v y) [sufficient] by REWRITE_TAC [FUN_EQ_THM], sufficient2;
qed by REWRITE_TAC [valmod], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Acceptability of a valuation.                                             *)
(* ------------------------------------------------------------------------- *)

let valuation = new_definition
  `valuation(M) v <=> !x:num. v(x) IN Dom(M)`;;

let VALUATION_VALMOD = Miz3_inline.prove
 (`!M a v. valuation(M) v /\ a IN Dom(M) ==> valuation(M) (valmod (x,a) v)`,
  ("@binding:Logic/fol.ml:275:4:VALUATION_VALMOD:0", {miz|parameter x be num;
(!(M :(?186176->bool)#(num->(?186176)list->?186176)#(num->(?186176)list->bool)).
 !a v. valuation M v /\ a IN Dom M ==> valuation M (valmod (x,a) v)) [1]
proof
  let M be (?186176->bool)#(num->(?186176)list->?186176)#(num->(?186176)list->bool);
  let a be ?186176;
  let v be num->?186176;
  !x'.
      a IN Dom M
      ==> (!x. v x IN Dom M)
      ==> (if x' = x then a else v x') IN Dom M [2]
  proof
    let x' be num;
    assume a IN Dom M [3];
    assume !x. v x IN Dom M [4];
    x' = x ==> a IN Dom M [5]
    proof
      assume x' = x [6];
    qed by ACCEPT_TAC,3;
    ~(x' = x) ==> v x' IN Dom M [7]
    proof
      assume ~(x' = x) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,8;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,3,5,7;
  (!x. v x IN Dom M) /\ a IN Dom M
  ==> (!x'. (if x' = x then a else v x') IN Dom M) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valuation; valmod]),9;
|miz}));;

let VALUATION_IS_VALMOD = Miz3_inline.prove
 (`!v x. valmod(x,v x) v = v`,
  ("@binding:Logic/fol.ml:280:4:VALUATION_IS_VALMOD:0", {miz|(!(v :?186200->?186196). !x. valmod (x,v x) v = v) [1]
proof
  !x x' (v :?186200->?186196).
      (if x' = x
       then (v :?186200->?186196) x
       else (v :?186200->?186196) x') =
      (v :?186200->?186196) x' [2]
  proof
    let x x' be ?186200;
    let v be ?186200->?186196;
    x' = x ==> v x = v x' [3]
    proof
      assume x' = x [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ~(x' = x) ==> v x' = v x' [5]
    proof
      assume ~(x' = x) [6];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  (!(v :?186200->?186196).
   !x x'. (if x' = x then v x else v x') = v x') [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valmod; FUN_EQ_THM]),7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Interpretation of terms and formulas w.r.t. interpretation and valuation. *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("satisfies",(10,"right"));;

let termval = new_nested_recursive_definition term_RECURSION
  `(!x. termval M v (V x) = v(x)) /\
   (!f l. termval M v (Fn f l) = Fun(M) f (MAP (termval M v) l))`;;

let holds = new_recursive_definition form_RECURSION
  `(holds M v False <=> F) /\
   (!a l. holds M v (Atom a l) <=> Pred(M) a (MAP (termval M v) l)) /\
   (!p q. holds M v (p --> q) <=> holds M v p ==> holds M v q) /\
   (!x p. holds M v (!! x p) <=>
                !a. a IN Dom(M) ==> holds M (valmod (x,a) v) p)`;;

let hold = new_definition
  `hold M v fms <=> !p. p IN fms ==> holds M v p`;;

let satisfies = new_definition
  `M satisfies fms <=> !v p. valuation(M) v /\ p IN fms ==> holds M v p`;;

let SATISFIES_1 = Miz3_inline.prove
 (`M satisfies {p} <=> !v. valuation(M) v ==> holds M v p`,
  ("@binding:Logic/fol.ml:308:4:SATISFIES_1:0", {miz|parameter M be (?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool);
parameter p be form;
((M:(?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool)) satisfies
 {(p:form)}) =
(!(v:num->?186391).
     (valuation:(?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool)->(num->?186391)->bool)
     (M:(?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool))
     (v:num->?186391)
     ==> (holds:(?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool)->(num->?186391)->form->bool)
         (M:(?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool))
         (v:num->?186391)
         (p:form)) [1]
proof
  (!(v:num->?186391) (p':form).
       (valuation:(?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool)->(num->?186391)->bool)
       (M:(?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool))
       (v:num->?186391) /\
       (p':form) = (p:form)
       ==> (holds:(?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool)->(num->?186391)->form->bool)
           (M:(?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool))
           (v:num->?186391)
           (p':form)) =
  (!(v:num->?186391).
       (valuation:(?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool)->(num->?186391)->bool)
       (M:(?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool))
       (v:num->?186391)
       ==> (holds:(?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool)->(num->?186391)->form->bool)
           (M:(?186391->bool)#(num->(?186391)list->?186391)#(num->(?186391)list->bool))
           (v:num->?186391)
           (p:form)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Clauses for derived constructs.                                           *)
(* ------------------------------------------------------------------------- *)

let HOLDS = Miz3_inline.prove
 (`(holds M v False <=> F) /\
   (holds M v True <=> T) /\
   (!a l. holds M v (Atom a l) <=> Pred(M) a (MAP (termval M v) l)) /\
   (!p. holds M v (Not p) <=> ~(holds M v p)) /\
   (!p q. holds M v (p || q) <=> holds M v p \/ holds M v q) /\
   (!p q. holds M v (p && q) <=> holds M v p /\ holds M v q) /\
   (!p q. holds M v (p --> q) <=> holds M v p ==> holds M v q) /\
   (!p q. holds M v (p <-> q) <=> (holds M v p = holds M v q)) /\
   (!x p. holds M v (!! x p) <=>
                !a. a IN Dom(M) ==> holds M (valmod (x,a) v) p) /\
   (!x p. holds M v (?? x p) <=>
                ?a. a IN Dom(M) /\ holds M (valmod (x,a) v) p)`,
  ("@binding:Logic/fol.ml:316:4:HOLDS:0", {miz|parameter M be (?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool);
parameter v be num->?186662;
(holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
(M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
(v:num->?186662)
(False:form) =
(F:bool) /\
(holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
(M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
(v:num->?186662)
(True:form) =
(T:bool) /\
(!(a:num) (l:(term)list).
     (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
     (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
     (v:num->?186662)
     ((Atom:num->(term)list->form) (a:num) (l:(term)list)) =
     (Pred:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->num->(?186662)list->bool)
     (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
     (a:num)
     ((MAP:(term->?186662)->(term)list->(?186662)list)
      ((termval:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->term->?186662)
       (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
      (v:num->?186662))
     (l:(term)list))) /\
(!(p:form).
     (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
     (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
     (v:num->?186662)
     ((Not:form->form) (p:form)) =
     ~(holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
      (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
      (v:num->?186662)
      (p:form)) /\
(!(p:form) (q:form).
     (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
     (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
     (v:num->?186662)
     ((p:form) || (q:form)) =
     ((holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
      (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
      (v:num->?186662)
      (p:form) \/
      (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
      (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
      (v:num->?186662)
      (q:form))) /\
(!(p:form) (q:form).
     (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
     (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
     (v:num->?186662)
     ((p:form) && (q:form)) =
     ((holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
      (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
      (v:num->?186662)
      (p:form) /\
      (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
      (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
      (v:num->?186662)
      (q:form))) /\
(!(p:form) (q:form).
     (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
     (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
     (v:num->?186662)
     ((p:form) --> (q:form)) =
     ((holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
      (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
      (v:num->?186662)
      (p:form)
      ==> (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
          (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
          (v:num->?186662)
          (q:form))) /\
(!(p:form) (q:form).
     (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
     (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
     (v:num->?186662)
     ((p:form) <-> (q:form)) =
     (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
     (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
     (v:num->?186662)
     (p:form) =
     (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
     (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
     (v:num->?186662)
     (q:form)) /\
(!(x:num) (p:form).
     (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
     (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
     (v:num->?186662)
     ((!! :num->form->form) (x:num) (p:form)) =
     (!(a:?186662).
          (a:?186662) IN
          (Dom:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->?186662->bool)
          (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
          ==> (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
              (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
              ((valmod:num#?186662->(num->?186662)->num->?186662)
               ((x:num),(a:?186662))
              (v:num->?186662))
              (p:form))) /\
(!(x:num) (p:form).
     (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
     (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
     (v:num->?186662)
     ((?? :num->form->form) (x:num) (p:form)) =
     (?(a:?186662).
          (a:?186662) IN
          (Dom:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->?186662->bool)
          (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)) /\
          (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
          (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
          ((valmod:num#?186662->(num->?186662)->num->?186662)
           ((x:num),(a:?186662))
          (v:num->?186662))
          (p:form))) [1]
proof
  (!(p:form) (q:form).
       (((holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
         (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
         (v:num->?186662)
         (p:form)
         ==> (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
             (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
             (v:num->?186662)
             (q:form))
        ==> (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
            (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
            (v:num->?186662)
            (q:form)) =
       ((holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
        (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
        (v:num->?186662)
        (p:form) \/
        (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
        (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
        (v:num->?186662)
        (q:form))) /\
  (!(p:form) (q:form).
       ~((~(holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
           (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
           (v:num->?186662)
           (p:form)
          ==> ~(holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
               (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
               (v:num->?186662)
               (q:form))
         ==> ~(holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
              (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
              (v:num->?186662)
              (q:form)) =
       ((holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
        (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
        (v:num->?186662)
        (p:form) /\
        (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
        (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
        (v:num->?186662)
        (q:form))) /\
  (!(p:form) (q:form).
       ~((~((holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
            (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
            (v:num->?186662)
            (p:form)
            ==> (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
                (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
                (v:num->?186662)
                (q:form))
          ==> ~((holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
                (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
                (v:num->?186662)
                (q:form)
                ==> (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
                    (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
                    (v:num->?186662)
                    (p:form)))
         ==> ~((holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
               (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
               (v:num->?186662)
               (q:form)
               ==> (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
                   (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
                   (v:num->?186662)
                   (p:form))) =
       (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
       (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
       (v:num->?186662)
       (p:form) =
       (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
       (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
       (v:num->?186662)
       (q:form)) /\
  (!(x:num) (p:form).
       ~(!(a:?186662).
             (a:?186662) IN
             (Dom:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->?186662->bool)
             (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
             ==> ~(holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
                  (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
                  ((valmod:num#?186662->(num->?186662)->num->?186662)
                   ((x:num),(a:?186662))
                  (v:num->?186662))
                  (p:form)) =
       (?(a:?186662).
            (a:?186662) IN
            (Dom:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->?186662->bool)
            (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)) /\
            (holds:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool)->(num->?186662)->form->bool)
            (M:(?186662->bool)#(num->(?186662)list->?186662)#(num->(?186662)list->bool))
            ((valmod:num#?186662->(num->?186662)->num->?186662)
             ((x:num),(a:?186662))
            (v:num->?186662))
            (p:form))) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Not_DEF; True_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF; holds]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Prove that only values given to free variables by the valuation matter.   *)
(* ------------------------------------------------------------------------- *)

let TERMVAL_VALUATION = Miz3_inline.prove
 (`!M t (v:num->A) v'.
        (!x. x IN (FVT t) ==> (v'(x) = v(x)))
             ==> (termval M v' t = termval M v t)`,
  ("@binding:Logic/fol.ml:335:4:TERMVAL_VALUATION:0", {miz|forall M t v (v' :num->A).
    (forall x. x IN FVT t ==> (v' :num->A) x = v x)
    ==> termval M (v' :num->A) t = termval M v t
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  (forall v v' (v'' :num->A).
       (forall x. x IN {v} ==> (v'' :num->A) x = v' x)
       ==> (v'' :num->A) v = v' v) /\
  (forall s l.
       ALL
       (\t.
            forall v v'.
                (forall x. x IN FVT t ==> v' x = v x)
                ==> termval M v' t = termval M v t)
       l
       ==> (forall v v'.
                (forall x. x IN LIST_UNION (MAP FVT l) ==> v' x = v x)
                ==> Fun M s (MAP (termval M v') l) =
                    Fun M s (MAP (termval M v) l))) [sufficient2]
  proof
    thus forall v v' (v'' :num->A).
        (forall x. x IN {v} ==> (v'' :num->A) x = v' x)
        ==> (v'' :num->A) v = v' v by (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC []);
    thus forall s l.
        ALL
        (\t.
             forall v v'.
                 (forall x. x IN FVT t ==> v' x = v x)
                 ==> termval M v' t = termval M v t)
        l
        ==> (forall v v'.
                 (forall x. x IN LIST_UNION (MAP FVT l) ==> v' x = v x)
                 ==> Fun M s (MAP (termval M v') l) =
                     Fun M s (MAP (termval M v) l))
    proof
      let s be num;
      ALL
      (\t.
           forall v v'.
               (forall x. x IN FVT t ==> v' x = v x)
               ==> termval M v' t = termval M v t)
      []
      ==> (forall v v'.
               (forall x. x IN LIST_UNION (MAP FVT []) ==> v' x = v x)
               ==> Fun M s (MAP (termval M v') []) =
                   Fun M s (MAP (termval M v) [])) [base] by REWRITE_TAC [ALL; LIST_UNION; MAP; IN_UNION];
      now [step]
        let h be term;
        let t be (term)list;
        assume ALL
        (\t.
             forall v v'.
                 (forall x. x IN FVT t ==> v' x = v x)
                 ==> termval M v' t = termval M v t)
        t
        ==> (forall v v'.
                 (forall x. x IN LIST_UNION (MAP FVT t) ==> v' x = v x)
                 ==> Fun M s (MAP (termval M v') t) =
                     Fun M s (MAP (termval M v) t)) [hyp];
        thus ALL
        (\t.
             forall v v'.
                 (forall x. x IN FVT t ==> v' x = v x)
                 ==> termval M v' t = termval M v t)
        (CONS h t)
        ==> (forall v v'.
                 (forall x.
                      x IN LIST_UNION (MAP FVT (CONS h t)) ==> v' x = v x)
                 ==> Fun M s (MAP (termval M v') (CONS h t)) =
                     Fun M s (MAP (termval M v) (CONS h t)))
        proof
          (forall v v'.
               (forall x. x IN FVT h ==> v' x = v x)
               ==> termval M v' h = termval M v h) /\
          ALL
          (\t.
               forall v v'.
                   (forall x. x IN FVT t ==> v' x = v x)
                   ==> termval M v' t = termval M v t)
          t
          ==> (forall v v'.
                   (forall x.
                        x IN FVT h \/ x IN LIST_UNION (MAP FVT t) ==> v' x = v x)
                   ==> Fun M s (CONS (termval M v' h) (MAP (termval M v') t)) =
                       Fun M s (CONS (termval M v h) (MAP (termval M v) t))) [sufficient3]
          proof
            assume (forall v v'.
                 (forall x. x IN FVT h ==> v' x = v x)
                 ==> termval M v' h = termval M v h) /\
            ALL
            (\t.
                 forall v v'.
                     (forall x. x IN FVT t ==> v' x = v x)
                     ==> termval M v' t = termval M v t)
            t [hyp2];
            forall v v'.
                (forall x. x IN FVT h ==> v' x = v x)
                ==> termval M v' h = termval M v h [part] by MESON_TAC, hyp2;
            ALL
            (\t.
                 forall v v'.
                     (forall x. x IN FVT t ==> v' x = v x)
                     ==> termval M v' t = termval M v t)
            t [part2] by MESON_TAC, hyp2;
            let v v' be num->A;
            assume forall x. x IN FVT h \/ x IN LIST_UNION (MAP FVT t) ==> v' x = v x [hyp3];
            termval M v' h = termval M v h /\
            MAP (termval M v') t = MAP (termval M v) t [sufficient5]
            proof
              thus termval M v' h = termval M v h
              proof
                forall x. x IN FVT h ==> v' x = v x [sufficient9]
                proof
                  let x be num;
                  assume x IN FVT h [hyp4];
                qed by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp, part, part2, hyp3, hyp4;
              qed by FIRST_ASSUM MATCH_MP_TAC, hyp, part, part2, hyp3, sufficient9;
              thus MAP (termval M v') t = MAP (termval M v) t
              proof
                exists P.
                    (forall x.
                         MEM x t /\ P x ==> (\x. termval M v' x = termval M v x) x) /\
                    ALL P t [sufficient7]
                proof
                  take \t.
                      forall v v'.
                          (forall x. x IN FVT t ==> v' x = v x)
                          ==> termval M v' t = termval M v t;
                  forall x.
                      MEM x t /\
                      (forall v v'.
                           (forall x'. x' IN FVT x ==> v' x' = v x')
                           ==> termval M v' x = termval M v x)
                      ==> termval M v' x = termval M v x [sufficient8] by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!l t x. x IN FVT t /\\\\ MEM t l\\n             ==>  x IN LIST_UNION (MAP FVT l)\"),\n      (then_\n         (then_ LIST_INDUCT_TAC\n            (REWRITE_TAC [MAP; LIST_UNION; IN_UNION; MEM]))\n         (ASM_MESON_TAC []))) in\nASM_MESON_TAC [lemma]", hyp, part, part2, hyp3;
                qed by ASM_REWRITE_TAC [], hyp, part, part2, hyp3, sufficient8;
                ALL (\x. termval M v' x = termval M v x) t [sufficient6] by MATCH_MP_TAC ALL_IMP, sufficient7;
              qed by MATCH_MP_TAC MAP_EQ, sufficient6;
            end;
            CONS (termval M v' h) (MAP (termval M v') t) =
            CONS (termval M v h) (MAP (termval M v) t) [sufficient4] by REWRITE_TAC [CONS_11], sufficient5;
          qed by AP_TERM_TAC, sufficient4;
        qed by REWRITE_TAC [ALL; LIST_UNION; MAP; IN_UNION], sufficient3;
      end;
    qed by LIST_INDUCT_TAC, base, step;
  end;
  (forall v v' v''.
       (forall x. x IN FVT (V v) ==> v'' x = v' x)
       ==> termval M v'' (V v) = termval M v' (V v)) /\
  (forall s l.
       ALL
       (\t.
            forall v v'.
                (forall x. x IN FVT t ==> v' x = v x)
                ==> termval M v' t = termval M v t)
       l
       ==> (forall v v'.
                (forall x. x IN FVT (Fn s l) ==> v' x = v x)
                ==> termval M v' (Fn s l) = termval M v (Fn s l))) [sufficient] by REWRITE_TAC [FVT; termval], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let HOLDS_VALUATION = Miz3_inline.prove
 (`!M p (v:num->A) v'.
      (!x. x IN (FV p) ==> (v'(x) = v(x)))
             ==> (holds M v' p <=> holds M v p)`,
  ("@binding:Logic/fol.ml:359:4:HOLDS_VALUATION:0", {miz|!M p v (v' :num->A).
    (!x. x IN FV p ==> (v' :num->A) x = v x)
    ==> holds M (v' :num->A) p = holds M v p [1]
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  !a0 a1 v v'.
      (!x. x IN LIST_UNION (MAP FVT a1) ==> v' x = v x)
      ==> Pred M a0 (MAP (termval M v') a1) =
          Pred M a0 (MAP (termval M v) a1) [2]
  proof
    let a0 be num;
    !l v v'.
    (!x. x IN LIST_UNION (MAP FVT l) ==> v' x = v x)
    ==> Pred M a0 (MAP (termval M v') l) = Pred M a0 (MAP (termval M v) l) [3]
    proof
      let l be (term)list;
      !v' v.
          (!x. x IN LIST_UNION (MAP FVT l) ==> v' x = v x)
          ==> Pred M a0 (MAP (termval M v') l) =
              Pred M a0 (MAP (termval M v) l) [4]
      proof
        let v' v be num->A;
        assume !x. x IN LIST_UNION (MAP FVT l) ==> v' x = v x [5];
        ((!x. x IN LIST_UNION (MAP FVT []) ==> v' x = v x)
        ==> MAP (termval M v') [] = MAP (termval M v) []) [6]
          from REWRITE_TAC [MAP; LIST_UNION; IN_UNION];
        !h t.
            ((!x. x IN LIST_UNION (MAP FVT t) ==> v' x = v x)
             ==> MAP (termval M v') t = MAP (termval M v) t)
            ==> (!x.
                     x IN LIST_UNION (MAP FVT (CONS h t))
                     ==> v' x = v x)
            ==> MAP (termval M v') (CONS h t) =
                MAP (termval M v) (CONS h t) [7]
        proof
          let h be term;
          let t be (term)list;
          assume (!x. x IN LIST_UNION (MAP FVT t) ==> v' x = v x)
                 ==> MAP (termval M v') t = MAP (termval M v) t [8];
          (!x.
               x IN FVT h \/ x IN LIST_UNION (MAP FVT t) ==> v' x = v x)
          ==> CONS (termval M v' h) (MAP (termval M v') t) =
              CONS (termval M v h) (MAP (termval M v) t) [9]
            by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [TERMVAL_VALUATION]),8;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; LIST_UNION; IN_UNION]),8,9;
        !l.
            (!x. x IN LIST_UNION (MAP FVT l) ==> v' x = v x)
            ==> MAP (termval M v') l = MAP (termval M v) l [10]
          by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),6,7;
        (!x. x IN LIST_UNION (MAP FVT l) ==> v' x = v x)
        ==> MAP (termval M v') l = MAP (termval M v) l [11]
          by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "l:term list"), (parse_term "l:term list"))),10;
        MAP (termval M v') l = MAP (termval M v) l [12]
          by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),5,11;
      qed by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),5,12;
    qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "l:term list")),3;
  !a0 a1.
      (!v v'.
           (!x. x IN FV a0 ==> v' x = v x)
           ==> holds M v' a0 = holds M v a0) /\
      (!v v'.
           (!x. x IN FV a1 ==> v' x = v x)
           ==> holds M v' a1 = holds M v a1)
      ==> (!v v'.
               (!x. x IN FV a0 \/ x IN FV a1 ==> v' x = v x)
               ==> (holds M v' a0 ==> holds M v' a1) =
                   (holds M v a0 ==> holds M v a1)) [13]
    from MESON_TAC [];
  !p a1.
      (!v v'.
           (!x. x IN FV a1 ==> v' x = v x)
           ==> holds M v' a1 = holds M v a1)
      ==> (!v v'.
               (!x. x IN FV a1 /\ ~(x = p) ==> v' x = v x)
               ==> (!a. a IN Dom M ==> holds M (valmod (p,a) v') a1) =
                   (!a. a IN Dom M ==> holds M (valmod (p,a) v) a1)) [14]
  proof
    let p be num;
    !v' v a1.
    (!x. x IN FV a1 /\ ~(x = p) ==> v' x = v x)
    ==> (!v v'.
       (!x. x IN FV a1 ==> v' x = v x) ==> holds M v' a1 = holds M v a1)
    ==> (!a. a IN Dom M ==> holds M (valmod (p,a) v') a1) =
    (!a. a IN Dom M ==> holds M (valmod (p,a) v) a1) [15]
    proof
      let v' v be num->A;
      let a1 be form;
      assume !x. x IN FV a1 /\ ~(x = p) ==> v' x = v x [16];
      assume !v v'.
                 (!x. x IN FV a1 ==> v' x = v x)
                 ==> holds M v' a1 = holds M v a1 [17];
      !a.
          (a IN Dom M ==> holds M (valmod (p,a) v') a1) =
          (a IN Dom M ==> holds M (valmod (p,a) v) a1) [18]
      proof
        let a be A;
        !x. x IN FV a1 ==> valmod (p,a) v' x = valmod (p,a) v x [19]
        proof
          let x be num;
          x = p ==> x IN FV a1 ==> valmod (p,a) v' x = valmod (p,a) v x [20]
          proof
            assume x = p [21];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [valmod]),17,16,21;
          ~(x = p)
          ==> x IN FV a1
          ==> valmod (p,a) v' x = valmod (p,a) v x [22]
          proof
            assume ~(x = p) [23];
            x IN FV a1 ==> v' x = v x [24]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),17,16,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [valmod]),17,16,23,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "x:num = p")),17,16,20,22;
        holds M (valmod (p,a) v') a1 = holds M (valmod (p,a) v) a1 [25]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),17,16,19;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),17,16,25;
      (\a. a IN Dom M ==> holds M (valmod (p,a) v') a1) =
      (\a. a IN Dom M ==> holds M (valmod (p,a) v) a1) [26]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ABS_TAC),17,16,18;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),17,16,26;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),15;
  !a0 a1.
      (!v v'.
           (!x. x IN FV a1 ==> v' x = v x)
           ==> holds M v' a1 = holds M v a1)
      ==> (!v v'.
               (!x. x IN FV a1 /\ ~(x = a0) ==> v' x = v x)
               ==> (!a. a IN Dom M ==> holds M (valmod (a0,a) v') a1) =
                   (!a. a IN Dom M ==> holds M (valmod (a0,a) v) a1)) [27]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "p:num")),14;
  (!a0 a1 v v'.
       (!x. x IN LIST_UNION (MAP FVT a1) ==> v' x = v x)
       ==> Pred M a0 (MAP (termval M v') a1) =
           Pred M a0 (MAP (termval M v) a1)) /\
  (!a0 a1.
       (!v v'.
            (!x. x IN FV a0 ==> v' x = v x)
            ==> holds M v' a0 = holds M v a0) /\
       (!v v'.
            (!x. x IN FV a1 ==> v' x = v x)
            ==> holds M v' a1 = holds M v a1)
       ==> (!v v'.
                (!x. x IN FV a0 \/ x IN FV a1 ==> v' x = v x)
                ==> (holds M v' a0 ==> holds M v' a1) =
                    (holds M v a0 ==> holds M v a1))) /\
  (!a0 a1.
       (!v v'.
            (!x. x IN FV a1 ==> v' x = v x)
            ==> holds M v' a1 = holds M v a1)
       ==> (!v v'.
                (!x. x IN FV a1 /\ ~(x = a0) ==> v' x = v x)
                ==> (!a. a IN Dom M ==> holds M (valmod (a0,a) v') a1) =
                    (!a. a IN Dom M ==> holds M (valmod (a0,a) v) a1))) [28]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),2,13,27;
  (!v v'.
       (!x. x IN FV False ==> v' x = v x)
       ==> holds M v' False = holds M v False) /\
  (!a0 a1 v v'.
       (!x. x IN FV (Atom a0 a1) ==> v' x = v x)
       ==> holds M v' (Atom a0 a1) = holds M v (Atom a0 a1)) /\
  (!a0 a1.
       (!v v'.
            (!x. x IN FV a0 ==> v' x = v x)
            ==> holds M v' a0 = holds M v a0) /\
       (!v v'.
            (!x. x IN FV a1 ==> v' x = v x)
            ==> holds M v' a1 = holds M v a1)
       ==> (!v v'.
                (!x. x IN FV (a0 --> a1) ==> v' x = v x)
                ==> holds M v' (a0 --> a1) = holds M v (a0 --> a1))) /\
  (!a0 a1.
       (!v v'.
            (!x. x IN FV a1 ==> v' x = v x)
            ==> holds M v' a1 = holds M v a1)
       ==> (!v v'.
                (!x. x IN FV (!! a0 a1) ==> v' x = v x)
                ==> holds M v' (!! a0 a1) = holds M v (!! a0 a1))) [29]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FV; HOLDS; IN_UNION; IN_DELETE]),28;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),29;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Note that these are delicate given the fixed type of interpretations.     *)
(* ------------------------------------------------------------------------- *)

let satisfiable = new_definition
  `satisfiable (U:A->bool) fms <=>
   ?M:(A->bool)#(num->A list->A)#(num->A list->bool).
        ~(Dom M = {}) /\ M satisfies fms`;;

let valid = new_definition
  `valid (U:A->bool) fms <=>
   !M:(A->bool)#(num->A list->A)#(num->A list->bool).
        M satisfies fms`;;

let entails = new_definition
  `entails (U:A->bool) A p <=>
   !(M:(A->bool)#(num->A list->A)#(num->A list->bool)) v.
        hold M v A ==> holds M v p`;;

let equivalent = new_definition
  `equivalent (U:A->bool) p q <=>
   !(M:(A->bool)#(num->A list->A)#(num->A list->bool)) v.
        holds M v p <=> holds M v q`;;

(* ------------------------------------------------------------------------- *)
(* Quality of being an interpretation for a language.                        *)
(* ------------------------------------------------------------------------- *)

let interpretation = new_definition
  `interpretation (fns:(num#num)->bool,preds:(num#num)->bool) M <=>
     !f l. (f,LENGTH l) IN fns /\ ALL (\x. x IN Dom(M)) l
           ==> (Fun(M) f l) IN Dom(M)`;;


let INTERPRETATION_TERMVAL = Miz3_inline.prove
 (`!any:num#num->bool M v t.
        interpretation (functions_term t,any) M /\
        valuation(M) v
        ==> termval M v t IN Dom(M)`,
  ("@binding:Logic/fol.ml:412:4:INTERPRETATION_TERMVAL:0", {miz|!any (M:(?187012->bool)#(num->(?187012)list->?187012)#(num->(?187012)list->bool)) v t. (interpretation (functions_term t,any) M /\ valuation M v
==> termval M v t IN Dom M)
proof
  let any be num#num->bool;
  let M be (?187012->bool)#(num->(?187012)list->?187012)#(num->(?187012)list->bool);
  let v be num->?187012;
  (forall v'.
       (forall f l.
            f,LENGTH l IN functions_term (V v') /\ ALL (\x. x IN Dom M) l
            ==> Fun M f l IN Dom M) /\
       valuation M v
       ==> v v' IN Dom M) /\
  (forall s l.
       ALL
       (\t.
            (forall f l.
                 f,LENGTH l IN functions_term t /\ ALL (\x. x IN Dom M) l
                 ==> Fun M f l IN Dom M) /\
            valuation M v
            ==> termval M v t IN Dom M)
       l
       ==> (forall f l'.
                f,LENGTH l' IN functions_term (Fn s l) /\
                ALL (\x. x IN Dom M) l'
                ==> Fun M f l' IN Dom M) /\
           valuation M v
       ==> Fun M s (MAP (termval M v) l) IN Dom M) [sufficient3]
  proof
    thus forall v'.
        (forall f l.
             f,LENGTH l IN functions_term (V v') /\ ALL (\x. x IN Dom M) l
             ==> Fun M f l IN Dom M) /\
        valuation M v
        ==> v v' IN Dom M
    proof
      now [sufficient21]
        let v' be num;
        assume forall x. v x IN Dom M [hyp8];
        thus v v' IN Dom M by ASM_REWRITE_TAC [], hyp8;
      end;
      forall v'.
          (forall f l.
               f,LENGTH l IN functions_term (V v') /\ ALL (\x. x IN Dom M) l
               ==> Fun M f l IN Dom M) /\
          (forall x. v x IN Dom M)
          ==> v v' IN Dom M [sufficient20] by REPEAT STRIP_TAC, sufficient21;
    qed by REWRITE_TAC [valuation], sufficient20;
    thus forall s l.
        ALL
        (\t.
             (forall f l.
                  f,LENGTH l IN functions_term t /\ ALL (\x. x IN Dom M) l
                  ==> Fun M f l IN Dom M) /\
             valuation M v
             ==> termval M v t IN Dom M)
        l
        ==> (forall f l'.
                 f,LENGTH l' IN functions_term (Fn s l) /\
                 ALL (\x. x IN Dom M) l'
                 ==> Fun M f l' IN Dom M) /\
            valuation M v
        ==> Fun M s (MAP (termval M v) l) IN Dom M
    proof
      let s be num;
      let l be (term)list;
      assume ALL
      (\t.
           (forall f l.
                f,LENGTH l IN functions_term t /\ ALL (\x. x IN Dom M) l
                ==> Fun M f l IN Dom M) /\
           valuation M v
           ==> termval M v t IN Dom M)
      l [hyp];
      assume (forall f l'.
           f,LENGTH l' IN functions_term (Fn s l) /\ ALL (\x. x IN Dom M) l'
           ==> Fun M f l' IN Dom M) /\
      valuation M v [hyp2];
      forall f l'.
          f,LENGTH l' IN functions_term (Fn s l) /\ ALL (\x. x IN Dom M) l'
          ==> Fun M f l' IN Dom M [part] by MESON_TAC, hyp2;
      valuation M v [part2] by MESON_TAC, hyp2;
      exists P.
          (forall x. MEM x l /\ P x ==> (\x. termval M v x IN Dom M) x) /\
          ALL P l [sufficient8]
      proof
        take \t.
            (forall f l.
                 f,LENGTH l IN functions_term t /\ ALL (\x. x IN Dom M) l
                 ==> Fun M f l IN Dom M) /\
            valuation M v
            ==> termval M v t IN Dom M;
        forall x.
            MEM x l /\
            ((forall f l.
                  f,LENGTH l IN functions_term x /\ ALL (\x. x IN Dom M) l
                  ==> Fun M f l IN Dom M)
             ==> termval M v x IN Dom M)
            ==> termval M v x IN Dom M [sufficient9]
        proof
          let x be term;
          now [sufficient10]
            assume MEM x l [hyp3];
            thus forall f l.
                f,LENGTH l IN functions_term x /\ ALL (\x. x IN Dom M) l
                ==> Fun M f l IN Dom M
            proof
              now [sufficient11]
                let f be num;
                let l' be (?187012)list;
                assume f,LENGTH l' IN functions_term x [hyp4];
                assume ALL (\x. x IN Dom M) l' [hyp5];
                thus Fun M f l' IN Dom M
                proof
                  MEM x [] ==> f,LENGTH l' IN LIST_UNION (MAP functions_term []) [base] by REWRITE_TAC [MEM];
                  now [step]
                    let h be term;
                    let t be (term)list;
                    assume MEM x t ==> f,LENGTH l' IN LIST_UNION (MAP functions_term t) [hyp6];
                    thus MEM x (CONS h t)
                    ==> f,LENGTH l' IN LIST_UNION (MAP functions_term (CONS h t))
                    proof
                      x = h \/ MEM x t
                      ==> f,LENGTH l' IN LIST_UNION (MAP functions_term (CONS h t)) [sufficient19] by (REWRITE_TAC [LIST_UNION; MAP; IN_UNION] THEN ASM_MESON_TAC []), hyp, part, part2, hyp4, hyp5, hyp6;
                    qed by REWRITE_TAC [MEM], sufficient19;
                  end;
                  forall l. MEM x l ==> f,LENGTH l' IN LIST_UNION (MAP functions_term l) [sufficient18] by LIST_INDUCT_TAC, base, step;
                  MEM x l ==> f,LENGTH l' IN LIST_UNION (MAP functions_term l) [sufficient17] by SPEC_TAC (`l:term list`, `l:term list`), hyp, part, part2, hyp4, hyp5, sufficient18;
                  f,LENGTH l' IN LIST_UNION (MAP functions_term l) [sufficient16] by MATCH_MP_TAC, sufficient17, hyp3;
                  f,LENGTH l' = s,LENGTH l \/
                  f,LENGTH l' IN LIST_UNION (MAP functions_term l) [sufficient15] by DISJ2_TAC, hyp, part, part2, hyp3, hyp4, hyp5, sufficient16;
                  f,LENGTH l' IN (s,LENGTH l) INSERT LIST_UNION (MAP functions_term l) [sufficient14] by REWRITE_TAC [IN_INSERT], sufficient15;
                  f,LENGTH l' IN functions_term (Fn s l) [sufficient13] by REWRITE_TAC [functions_term], sufficient14;
                  f,LENGTH l' IN functions_term (Fn s l) /\ ALL (\x. x IN Dom M) l' [sufficient12] by ASM_REWRITE_TAC [], hyp, part, part2, hyp3, hyp4, hyp5, sufficient13;
                qed by FIRST_ASSUM MATCH_MP_TAC, hyp, part, part2, hyp3, hyp4, hyp5, sufficient12;
              end;
            qed by REPEAT STRIP_TAC, hyp, part, part2, hyp3, sufficient11;
          end;
        qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC), hyp, part, part2, sufficient10;
      qed by ASM_REWRITE_TAC [], hyp, part, part2, sufficient9;
      ALL (\x. termval M v x IN Dom M) l [sufficient7] by MATCH_MP_TAC ALL_IMP, sufficient8;
      ALL ((\x. x IN Dom M) o termval M v) l [sufficient6] by REWRITE_TAC [o_DEF], sufficient7;
      ALL (\x. x IN Dom M) (MAP (termval M v) l) [sufficient5] by REWRITE_TAC [ALL_MAP], sufficient6;
      s,LENGTH (MAP (termval M v) l) IN functions_term (Fn s l) /\
      ALL (\x. x IN Dom M) (MAP (termval M v) l) [sufficient4] by REWRITE_TAC [LENGTH_MAP; functions_term; IN_INSERT], sufficient5;
    qed by FIRST_ASSUM MATCH_MP_TAC, hyp, part, part2, sufficient4;
  end;
  (forall v'.
       (forall f l.
            f,LENGTH l IN functions_term (V v') /\ ALL (\x. x IN Dom M) l
            ==> Fun M f l IN Dom M) /\
       valuation M v
       ==> termval M v (V v') IN Dom M) /\
  (forall s l.
       ALL
       (\t.
            (forall f l.
                 f,LENGTH l IN functions_term t /\ ALL (\x. x IN Dom M) l
                 ==> Fun M f l IN Dom M) /\
            valuation M v
            ==> termval M v t IN Dom M)
       l
       ==> (forall f l'.
                f,LENGTH l' IN functions_term (Fn s l) /\
                ALL (\x. x IN Dom M) l'
                ==> Fun M f l' IN Dom M) /\
           valuation M v
       ==> termval M v (Fn s l) IN Dom M) [sufficient2] by REWRITE_TAC [termval], sufficient3;
  forall t.
      (forall f l.
           f,LENGTH l IN functions_term t /\ ALL (\x. x IN Dom M) l
           ==> Fun M f l IN Dom M) /\
      valuation M v
      ==> termval M v t IN Dom M [sufficient] by MATCH_MP_TAC term_INDUCT, sufficient2;
qed by REWRITE_TAC [interpretation], sufficient;
|miz}));;

let INTERPRETATION_SUBLANGUAGE = Miz3_inline.prove
 (`!M funs1 funs2 preds1 preds2.
        funs2 SUBSET funs1
        ==> interpretation (funs1,preds1) M
            ==> interpretation (funs2,preds2) M`,
  ("@binding:Logic/fol.ml:435:4:INTERPRETATION_SUBLANGUAGE:0", {miz|!(M:(?187043->bool)#(num->(?187043)list->?187043)#(num->(?187043)list->bool)) funs1 funs2 preds1 preds2. (funs2 SUBSET funs1
==> interpretation (funs1,preds1) M
==> interpretation (funs2,preds2) M)
proof
  let M be (?187043->bool)#(num->(?187043)list->?187043)#(num->(?187043)list->bool);
qed by (REWRITE_TAC [interpretation; SUBSET] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Substitution in terms.                                                    *)
(* ------------------------------------------------------------------------- *)

let termsubst = new_nested_recursive_definition term_RECURSION
 `(!x. termsubst v (V x) = v(x)) /\
  (!f l. termsubst v (Fn f l) = Fn f (MAP (termsubst v) l))`;;

let TERMSUBST_TERMVAL = Miz3_inline.prove
 (`!M. (Fun(M) = Fn) ==> !v t. termsubst v t = termval M v t`,
  ("@binding:Logic/fol.ml:450:4:TERMSUBST_TERMVAL:0", {miz|forall M. Fun M = Fn ==> (forall v t. termsubst v t = termval M v t)
proof
  let M be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
  assume Fun M = Fn [hyp];
  let v be num->term;
  forall s l.
      ALL (\t. termsubst v t = termval M v t) l
      ==> Fn s (MAP (termsubst v) l) = Fn s (MAP (termval M v) l) [sufficient2]
  proof
    let s be num;
    let l be (term)list;
    assume ALL (\t. termsubst v t = termval M v t) l [hyp2];
    MAP (termsubst v) l = MAP (termval M v) l [sufficient3] by MATCH_MP_TAC MAP_EQ, hyp2;
  qed by AP_TERM_TAC, sufficient3;
  (forall v'. termsubst v (V v') = termval M v (V v')) /\
  (forall s l.
       ALL (\t. termsubst v t = termval M v t) l
       ==> termsubst v (Fn s l) = termval M v (Fn s l)) [sufficient] by ASM_REWRITE_TAC [termsubst; termval], hyp, sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let TERMVAL_TRIV = Miz3_inline.prove
 (`!M. (Fun(M) = Fn) ==> !t. termval M V t = t`,
  ("@binding:Logic/fol.ml:456:4:TERMVAL_TRIV:0", {miz|forall M. Fun M = Fn ==> (forall t. termval M V t = t)
proof
  let M be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
  assume Fun M = Fn [hyp];
  forall s l.
      ALL (\t. termval M V t = t) l
      ==> Fn s (MAP (termval M V) l) = Fn s l [sufficient2]
  proof
    let s be num;
    let l be (term)list;
    assume ALL (\t. termval M V t = t) l [hyp2];
    MAP (termval M V) l = l [sufficient3] by MATCH_MP_TAC MAP_EQ_DEGEN, hyp2;
  qed by AP_TERM_TAC, sufficient3;
  (forall v. termval M V (V v) = V v) /\
  (forall s l.
       ALL (\t. termval M V t = t) l ==> termval M V (Fn s l) = Fn s l) [sufficient] by ASM_REWRITE_TAC [termval], hyp, sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let TERMVAL_TERMSUBST = Miz3_inline.prove
 (`!M v i t. termval M v (termsubst i t) = termval M (termval M v o i) t`,
  ("@binding:Logic/fol.ml:462:4:TERMVAL_TERMSUBST:0", {miz|!(M:(?187180->bool)#(num->(?187180)list->?187180)#(num->(?187180)list->bool)) v i t. (termval M v (termsubst i t) = termval M (termval M v o i) t)
proof
  let M be (?187180->bool)#(num->(?187180)list->?187180)#(num->(?187180)list->bool);
  let v be num->?187180;
  let i be num->term;
  forall s l.
      ALL
      (\t. termval M v (termsubst i t) = termval M (termval M v o i) t)
      l
      ==> Fun M s (MAP (termval M v) (MAP (termsubst i) l)) =
          Fun M s (MAP (termval M (termval M v o i)) l) [sufficient2]
  proof
    let s be num;
    let l be (term)list;
    assume ALL (\t. termval M v (termsubst i t) = termval M (termval M v o i) t) l [hyp];
    ALL (\x. (termval M v o termsubst i) x = termval M (termval M v o i) x)
    l [sufficient5] by ASM_REWRITE_TAC [o_THM], hyp;
    MAP (termval M v o termsubst i) l = MAP (termval M (termval M v o i)) l [sufficient4] by MATCH_MP_TAC MAP_EQ, sufficient5;
    MAP (termval M v) (MAP (termsubst i) l) =
    MAP (termval M (termval M v o i)) l [sufficient3] by REWRITE_TAC [GSYM MAP_o], sufficient4;
  qed by AP_TERM_TAC, sufficient3;
  (forall v'.
       termval M v (termsubst i (V v')) =
       termval M (termval M v o i) (V v')) /\
  (forall s l.
       ALL
       (\t. termval M v (termsubst i t) = termval M (termval M v o i) t)
       l
       ==> termval M v (termsubst i (Fn s l)) =
           termval M (termval M v o i) (Fn s l)) [sufficient] by REWRITE_TAC [termval; termsubst; o_THM], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let TERMSUBST_TERMSUBST = Miz3_inline.prove
 (`!i j t. termsubst j (termsubst i t) = termsubst (termsubst j o i) t`,
  ("@binding:Logic/fol.ml:469:4:TERMSUBST_TERMSUBST:0", {miz|forall i j t.
    termsubst j (termsubst i t) = termsubst (termsubst j o i) t
proof
  let i be num->term;
  let j be num->term;
  forall s l.
      ALL
      (\t. termsubst j (termsubst i t) = termsubst (termsubst j o i) t)
      l
      ==> Fn s (MAP (termsubst j o termsubst i) l) =
          Fn s (MAP (termsubst (termsubst j o i)) l) [sufficient3]
  proof
    let s be num;
    let l be (term)list;
    assume ALL (\t. termsubst j (termsubst i t) = termsubst (termsubst j o i) t) l [hyp];
    ALL (\x. (termsubst j o termsubst i) x = termsubst (termsubst j o i) x)
    l [sufficient5] by ASM_REWRITE_TAC [o_THM], hyp;
    MAP (termsubst j o termsubst i) l = MAP (termsubst (termsubst j o i)) l [sufficient4] by MATCH_MP_TAC MAP_EQ, sufficient5;
  qed by AP_TERM_TAC, sufficient4;
  forall s l.
      ALL
      (\t. termsubst j (termsubst i t) = termsubst (termsubst j o i) t)
      l
      ==> Fn s (MAP (termsubst j) (MAP (termsubst i) l)) =
          Fn s (MAP (termsubst (termsubst j o i)) l) [sufficient2] by REWRITE_TAC [GSYM MAP_o], sufficient3;
  (forall v.
       termsubst j (termsubst i (V v)) =
       termsubst (termsubst j o i) (V v)) /\
  (forall s l.
       ALL
       (\t. termsubst j (termsubst i t) = termsubst (termsubst j o i) t)
       l
       ==> termsubst j (termsubst i (Fn s l)) =
           termsubst (termsubst j o i) (Fn s l)) [sufficient] by REWRITE_TAC [termsubst; o_THM], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let TERMSUBST_TRIV = Miz3_inline.prove
 (`!t. termsubst V t = t`,
  ("@binding:Logic/fol.ml:476:4:TERMSUBST_TRIV:0", {miz|forall t. termsubst V t = t
proof
  forall s l.
      ALL (\t. termsubst V t = t) l
      ==> Fn s (MAP (termsubst V) l) = Fn s l [sufficient2]
  proof
    let s be num;
    let l be (term)list;
    assume ALL (\t. termsubst V t = t) l [hyp];
    MAP (termsubst V) l = l [sufficient3] by MATCH_MP_TAC MAP_EQ_DEGEN, hyp;
  qed by AP_TERM_TAC, sufficient3;
  (forall v. termsubst V (V v) = V v) /\
  (forall s l.
       ALL (\t. termsubst V t = t) l ==> termsubst V (Fn s l) = Fn s l) [sufficient] by REWRITE_TAC [termsubst], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let TERMSUBST_VALUATION = Miz3_inline.prove
 (`!t v v'. (!x. x IN (FVT t) ==> (v'(x) = v(x)))
            ==> (termsubst v' t = termsubst v t)`,
  ("@binding:Logic/fol.ml:482:4:TERMSUBST_VALUATION:0", {miz|forall t v v'.
    (forall x. x IN FVT t ==> v' x = v x)
    ==> termsubst v' t = termsubst v t
proof
  now [sufficient]
    let a be term->bool;
    let b be num->(term)list->bool;
    thus (Fun (Dom (a,Fn,b),Fn,Pred (a,Fn,b)) = Fn
     ==> (forall v t.
              termsubst v t = termval (Dom (a,Fn,b),Fn,Pred (a,Fn,b)) v t))
    ==> (forall t v v'.
             (forall x. x IN FVT t ==> v' x = v x)
             ==> termsubst v' t = termsubst v t)
    proof
      (forall v t.
           termsubst v t = termval (Dom (a,Fn,b),Fn,Pred (a,Fn,b)) v t)
      ==> (forall t v v'.
               (forall x. x IN FVT t ==> v' x = v x)
               ==> termsubst v' t = termsubst v t) [sufficient2] by (DISCH_THEN (fun th -> REWRITE_TAC [th]) THEN REWRITE_TAC [TERMVAL_VALUATION]);
    qed by REWRITE_TAC [Fun_DEF], sufficient2;
  end;
qed by MP_TAC (ISPEC `Dom(a,Fn,b),Fn,Pred(a,Fn,b)` TERMSUBST_TERMVAL), sufficient;
|miz}));;

let TERMSUBST_FVT = Miz3_inline.prove
 (`!t i. FVT(termsubst i t) = {x | ?y. y IN FVT(t) /\ x IN FVT(i y)}`,
  ("@binding:Logic/fol.ml:489:4:TERMSUBST_FVT:0", {miz|forall t i.
    FVT (termsubst i t) = {x | exists y. y IN FVT t /\ x IN FVT (i y)}
proof
  (forall (v :num) i.
       FVT (i (v :num)) =
       {x | exists y. y IN {(v :num)} /\ x IN FVT (i y)}) /\
  (forall l.
       ALL
       (\t.
            forall i.
                FVT (termsubst i t) =
                {x | exists y. y IN FVT t /\ x IN FVT (i y)})
       l
       ==> (forall i.
                LIST_UNION (MAP FVT (MAP (termsubst i) l)) =
                {x | exists y.
                         y IN LIST_UNION (MAP FVT l) /\ x IN FVT (i y)})) [sufficient2]
  proof
    thus forall (v :num) i.
        FVT (i (v :num)) =
        {x | exists y. y IN {(v :num)} /\ x IN FVT (i y)} by (REWRITE_TAC [IN_INSERT; IN_ELIM_THM; NOT_IN_EMPTY; EXTENSION] THEN MESON_TAC []);
    thus forall l.
        ALL
        (\t.
             forall i.
                 FVT (termsubst i t) =
                 {x | exists y. y IN FVT t /\ x IN FVT (i y)})
        l
        ==> (forall i.
                 LIST_UNION (MAP FVT (MAP (termsubst i) l)) =
                 {x | exists y.
                          y IN LIST_UNION (MAP FVT l) /\ x IN FVT (i y)})
    proof
      ALL
      (\t.
           forall i.
               FVT (termsubst i t) =
               {x | exists y. y IN FVT t /\ x IN FVT (i y)})
      []
      ==> (forall i.
               LIST_UNION (MAP FVT (MAP (termsubst i) [])) =
               {x | exists y. y IN LIST_UNION (MAP FVT []) /\ x IN FVT (i y)}) [base] by REWRITE_TAC [MAP; LIST_UNION; EXTENSION; NOT_IN_EMPTY; SUBSET; IN_ELIM_THM];
      now [step]
        let h be term;
        let t be (term)list;
        assume ALL
        (\t.
             forall i.
                 FVT (termsubst i t) =
                 {x | exists y. y IN FVT t /\ x IN FVT (i y)})
        t
        ==> (forall i.
                 LIST_UNION (MAP FVT (MAP (termsubst i) t)) =
                 {x | exists y. y IN LIST_UNION (MAP FVT t) /\ x IN FVT (i y)}) [hyp];
        thus ALL
        (\t.
             forall i.
                 FVT (termsubst i t) =
                 {x | exists y. y IN FVT t /\ x IN FVT (i y)})
        (CONS h t)
        ==> (forall i.
                 LIST_UNION (MAP FVT (MAP (termsubst i) (CONS h t))) =
                 {x | exists y.
                          y IN LIST_UNION (MAP FVT (CONS h t)) /\
                          x IN FVT (i y)})
        proof
          (forall i.
               FVT (termsubst i h) = {x | exists y. y IN FVT h /\ x IN FVT (i y)}) /\
          ALL
          (\t.
               forall i.
                   FVT (termsubst i t) =
                   {x | exists y. y IN FVT t /\ x IN FVT (i y)})
          t
          ==> (forall i.
                   FVT (termsubst i h) UNION
                   LIST_UNION (MAP FVT (MAP (termsubst i) t)) =
                   {x | exists y.
                            y IN FVT h UNION LIST_UNION (MAP FVT t) /\
                            x IN FVT (i y)}) [sufficient4]
          proof
            assume (forall i.
                 FVT (termsubst i h) = {x | exists y. y IN FVT h /\ x IN FVT (i y)}) /\
            ALL
            (\t.
                 forall i.
                     FVT (termsubst i t) =
                     {x | exists y. y IN FVT t /\ x IN FVT (i y)})
            t [hyp2];
            let i be num->term;
            FVT (termsubst i h) = {x | exists y. y IN FVT h /\ x IN FVT (i y)} [first] by ASM_REWRITE_TAC [], hyp2;
            LIST_UNION (MAP FVT (MAP (termsubst i) t)) =
            {x | exists y. y IN LIST_UNION (MAP FVT t) /\ x IN FVT (i y)} [second]
            proof
              forall i.
                  LIST_UNION (MAP FVT (MAP (termsubst i) t)) =
                  {x | exists y. y IN LIST_UNION (MAP FVT t) /\ x IN FVT (i y)} [sufficient6] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp, hyp2;
            qed by SPEC_TAC (`i:num->term`, `i:num->term`), hyp, hyp2, sufficient6;
            FVT (termsubst i h) UNION LIST_UNION (MAP FVT (MAP (termsubst i) t)) =
            {x | exists y. y IN FVT h /\ x IN FVT (i y)} UNION
            {x | exists y. y IN LIST_UNION (MAP FVT t) /\ x IN FVT (i y)} [sufficient5] by BINOP_TAC, hyp, hyp2, first, second;
          qed by exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"{x | ?y. y IN (s UNION t) /\\\\ P x y} =\\n     {x | ?y. y IN s /\\\\ P x y} UNION {x | ?y. y IN t /\\\\ P x y}\"),\n      (then_ (REWRITE_TAC [EXTENSION; IN_UNION; IN_ELIM_THM]) (MESON_TAC []))) in\nREWRITE_TAC [lemma1]", hyp, hyp2, sufficient5;
          ALL
          (\t.
               forall i.
                   FVT (termsubst i t) =
                   {x | exists y. y IN FVT t /\ x IN FVT (i y)})
          (CONS h t)
          ==> (forall i.
                   FVT (termsubst i h) UNION
                   LIST_UNION (MAP FVT (MAP (termsubst i) t)) =
                   {x | exists y.
                            y IN FVT h UNION LIST_UNION (MAP FVT t) /\
                            x IN FVT (i y)}) [sufficient3] by REWRITE_TAC [ALL], sufficient4;
        qed by REWRITE_TAC [MAP; LIST_UNION], sufficient3;
      end;
    qed by LIST_INDUCT_TAC, base, step;
  end;
  (forall v i.
       FVT (termsubst i (V v)) =
       {x | exists y. y IN FVT (V v) /\ x IN FVT (i y)}) /\
  (forall s l.
       ALL
       (\t.
            forall i.
                FVT (termsubst i t) =
                {x | exists y. y IN FVT t /\ x IN FVT (i y)})
       l
       ==> (forall i.
                FVT (termsubst i (Fn s l)) =
                {x | exists y. y IN FVT (Fn s l) /\ x IN FVT (i y)})) [sufficient] by REWRITE_TAC [FVT; termsubst], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Choice of a new variable.                                                 *)
(* ------------------------------------------------------------------------- *)

let MAX_SYM = Miz3_inline.prove
 (`!x y. MAX x y = MAX y x`,
  ("@binding:Logic/fol.ml:510:4:MAX_SYM:0", {miz|forall x y. MAX x y = MAX y x by ARITH_TAC;
|miz}));;

let MAX_ASSOC = Miz3_inline.prove
 (`!x y z. MAX x (MAX y z) = MAX (MAX x y) z`,
  ("@binding:Logic/fol.ml:514:4:MAX_ASSOC:0", {miz|forall x y z. MAX x (MAX y z) = MAX (MAX x y) z by ARITH_TAC;
|miz}));;

let SETMAX = new_definition
  `SETMAX s = ITSET MAX s 0`;;

let VARIANT = new_definition
  `VARIANT s = SETMAX s + 1`;;

let SETMAX_LEMMA = Miz3_inline.prove
 (`(SETMAX {} = 0) /\
   (!x s. FINITE s ==>
           (SETMAX (x INSERT s) = if x IN s then SETMAX s
                                  else MAX x (SETMAX s)))`,
  ("@binding:Logic/fol.ml:524:4:SETMAX_LEMMA:0", {miz|SETMAX {} = 0 /\
(!x s.
     FINITE s
     ==> SETMAX (x INSERT s) =
         (if x IN s then SETMAX s else MAX x (SETMAX s))) [1]
proof
  !s x y.
      ~(x = y)
      ==> (if x <= (if y <= s then s else y)
           then if y <= s then s else y
           else x) =
          (if y <= (if x <= s then s else x)
           then if x <= s then s else x
           else y) [2]
  proof
    let s x y be num;
    y <= x
    ==> x <= y
    ==> y <= s
    ==> x <= s
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [3]
    proof
      assume y <= x [4];
      assume x <= y [5];
      assume y <= s [6];
      assume x <= s [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4;
    ~(y <= x)
    ==> x <= y
    ==> y <= s
    ==> x <= s
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [8]
    proof
      assume ~(y <= x) [9];
      assume x <= y [10];
      assume y <= s [11];
      assume x <= s [12];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9;
    y <= x
    ==> ~(x <= y)
    ==> y <= s
    ==> x <= s
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [13]
    proof
      assume y <= x [14];
      assume ~(x <= y) [15];
      assume y <= s [16];
      assume x <= s [17];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),17,16,15,14;
    ~(y <= x)
    ==> ~(x <= y)
    ==> y <= s
    ==> x <= s
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [18]
    proof
      assume ~(y <= x) [19];
      assume ~(x <= y) [20];
      assume y <= s [21];
      assume x <= s [22];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),22,21,20,19;
    y <= x
    ==> x <= y
    ==> ~(y <= s)
    ==> x <= s
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [23]
    proof
      assume y <= x [24];
      assume x <= y [25];
      assume ~(y <= s) [26];
      assume x <= s [27];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),27,26,25,24;
    ~(y <= x)
    ==> x <= y
    ==> ~(y <= s)
    ==> x <= s
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [28]
    proof
      assume ~(y <= x) [29];
      assume x <= y [30];
      assume ~(y <= s) [31];
      assume x <= s [32];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),32,31,30,29;
    y <= x
    ==> ~(x <= y)
    ==> ~(y <= s)
    ==> x <= s
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [33]
    proof
      assume y <= x [34];
      assume ~(x <= y) [35];
      assume ~(y <= s) [36];
      assume x <= s [37];
      ~(x = y) ==> x = y [38]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS; LE_ANTISYM]),37,36,35,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),37,36,35,34,38;
    ~(y <= x)
    ==> ~(x <= y)
    ==> ~(y <= s)
    ==> x <= s
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [39]
    proof
      assume ~(y <= x) [40];
      assume ~(x <= y) [41];
      assume ~(y <= s) [42];
      assume x <= s [43];
      ~(x = y) ==> x = y [44]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS; LE_ANTISYM]),43,42,41,40;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),43,42,41,40,44;
    y <= x
    ==> x <= y
    ==> y <= s
    ==> ~(x <= s)
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [45]
    proof
      assume y <= x [46];
      assume x <= y [47];
      assume y <= s [48];
      assume ~(x <= s) [49];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),49,48,47,46;
    ~(y <= x)
    ==> x <= y
    ==> y <= s
    ==> ~(x <= s)
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [50]
    proof
      assume ~(y <= x) [51];
      assume x <= y [52];
      assume y <= s [53];
      assume ~(x <= s) [54];
      ~(x = y) ==> x = y [55]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS; LE_ANTISYM]),54,53,52,51;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),54,53,52,51,55;
    y <= x
    ==> ~(x <= y)
    ==> y <= s
    ==> ~(x <= s)
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [56]
    proof
      assume y <= x [57];
      assume ~(x <= y) [58];
      assume y <= s [59];
      assume ~(x <= s) [60];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),60,59,58,57;
    ~(y <= x)
    ==> ~(x <= y)
    ==> y <= s
    ==> ~(x <= s)
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [61]
    proof
      assume ~(y <= x) [62];
      assume ~(x <= y) [63];
      assume y <= s [64];
      assume ~(x <= s) [65];
      ~(x = y) ==> x = y [66]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS; LE_ANTISYM]),65,64,63,62;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),65,64,63,62,66;
    y <= x
    ==> x <= y
    ==> ~(y <= s)
    ==> ~(x <= s)
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [67]
    proof
      assume y <= x [68];
      assume x <= y [69];
      assume ~(y <= s) [70];
      assume ~(x <= s) [71];
      ~(x = y) ==> y = x [72]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS; LE_ANTISYM]),71,70,69,68;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),71,70,69,68,72;
    ~(y <= x)
    ==> x <= y
    ==> ~(y <= s)
    ==> ~(x <= s)
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [73]
    proof
      assume ~(y <= x) [74];
      assume x <= y [75];
      assume ~(y <= s) [76];
      assume ~(x <= s) [77];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),77,76,75,74;
    y <= x
    ==> ~(x <= y)
    ==> ~(y <= s)
    ==> ~(x <= s)
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [78]
    proof
      assume y <= x [79];
      assume ~(x <= y) [80];
      assume ~(y <= s) [81];
      assume ~(x <= s) [82];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),82,81,80,79;
    ~(y <= x)
    ==> ~(x <= y)
    ==> ~(y <= s)
    ==> ~(x <= s)
    ==> ~(x = y)
    ==> (if x <= (if y <= s then s else y) then if y <= s then s else y else x) =
    (if y <= (if x <= s then s else x) then if x <= s then s else x else y) [83]
    proof
      assume ~(y <= x) [84];
      assume ~(x <= y) [85];
      assume ~(y <= s) [86];
      assume ~(x <= s) [87];
      ~(x = y) ==> x = y [88]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS; LE_ANTISYM]),87,86,85,84;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),87,86,85,84,88;
  qed by MIZ3_HOL_BRANCHES [] 16 (MAP_EVERY ASM_CASES_TAC
  [parse_term "x:num <= s";
  parse_term "y:num <= s";
  parse_term "x:num <= y";
  parse_term "y <= x"]),3,8,13,18,23,28,33,39,45,50,56,61,67,73,78,83;
  !x y s.
      ~(x = y)
      ==> (if x <= (if y <= s then s else y)
           then if y <= s then s else y
           else x) =
          (if y <= (if x <= s then s else x)
           then if x <= s then s else x
           else y) [89] by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !x y s. ~(x = y) ==> MAX x (MAX y s) = MAX y (MAX x s) [90]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MAX]),89;
  ITSET MAX {} 0 = 0 /\
  (!x s.
       FINITE s
       ==> ITSET MAX (x INSERT s) 0 =
           (if x IN s then ITSET MAX s 0 else MAX x (ITSET MAX s 0))) [91]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_RECURSION),90;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SETMAX]),91;
|miz}));;

let SETMAX_MEMBER = Miz3_inline.prove
 (`!s. FINITE s ==> !x. x IN s ==> x <= SETMAX s`,
  ("@binding:Logic/fol.ml:535:4:SETMAX_MEMBER:0", {miz|!s. FINITE s ==> (!x. x IN s ==> x <= SETMAX s) [1]
proof
  !x s.
      (!x. x IN s ==> x <= SETMAX s) /\ ~(x IN s) /\ FINITE s
      ==> (!x'. x' = x \/ x' IN s ==> x' <= SETMAX (x INSERT s)) [2]
  proof
    let x be num;
    let s be num->bool;
    FINITE s
    ==> ~(x IN s)
    ==> (!x. x IN s ==> x <= SETMAX s)
    ==> (!x'. x' = x \/ x' IN s ==> x' <= SETMAX (x INSERT s)) [3]
    proof
      assume FINITE s [4];
      assume ~(x IN s) [5];
      assume !x. x IN s ==> x <= SETMAX s [6];
      !x'. x' = x ==> x' <= (if x <= SETMAX s then SETMAX s else x) [7]
      proof
        let x' be num;
        assume x' = x [8];
        x <= SETMAX s ==> x' <= SETMAX s [9]
        proof
          assume x <= SETMAX s [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_REFL]),6,5,4,8,10;
        ~(x <= SETMAX s) ==> x' <= x [11]
        proof
          assume ~(x <= SETMAX s) [12];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_REFL]),6,5,4,8,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,8,9,11;
      !x'. x' IN s ==> x' <= (if x <= SETMAX s then SETMAX s else x) [13]
      proof
        let x' be num;
        assume x' IN s [14];
        x <= SETMAX s ==> x' <= SETMAX s [15]
        proof
          assume x <= SETMAX s [16];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS]),6,5,4,14,16;
        ~(x <= SETMAX s) ==> x' <= x [17]
        proof
          assume ~(x <= SETMAX s) [18];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS]),6,5,4,14,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,14,15,17;
      !x'.
          x' = x \/ x' IN s
          ==> x' <= (if x <= SETMAX s then SETMAX s else x) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,7,13;
      !x'. x' = x \/ x' IN s ==> x' <= MAX x (SETMAX s) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [MAX]),6,5,4,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [SETMAX_LEMMA]),6,5,4,20;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  (!x. x IN {} ==> x <= SETMAX {}) /\
  (!x s.
       (!x. x IN s ==> x <= SETMAX s) /\ ~(x IN s) /\ FINITE s
       ==> (!x'. x' IN x INSERT s ==> x' <= SETMAX (x INSERT s))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IN_EMPTY; IN_INSERT]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),21;
|miz}));;

let SETMAX_THM = Miz3_inline.prove
 (`(SETMAX {} = 0) /\
   (!x s. FINITE s ==>
           (SETMAX (x INSERT s) = MAX x (SETMAX s)))`,
  ("@binding:Logic/fol.ml:546:4:SETMAX_THM:0", {miz|SETMAX {} = 0 /\
(!x s. FINITE s ==> SETMAX (x INSERT s) = MAX x (SETMAX s)) [1]
proof
  SETMAX {} = 0 [2] by ASM_SIMP_TAC [SETMAX_LEMMA];
  !x s. FINITE s ==> SETMAX (x INSERT s) = MAX x (SETMAX s) [3]
  proof
    let x be num;
    let s be num->bool;
    assume FINITE s [4];
    x IN s ==> SETMAX s = MAX x (SETMAX s) [5]
    proof
      assume x IN s [6];
      x <= SETMAX s ==> SETMAX s = SETMAX s [7]
      proof
        assume x <= SETMAX s [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SETMAX_MEMBER]),4,6,8;
      ~(x <= SETMAX s) ==> SETMAX s = x [9]
      proof
        assume ~(x <= SETMAX s) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SETMAX_MEMBER]),4,6,10;
      SETMAX s = (if x <= SETMAX s then SETMAX s else x) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,6,7,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MAX]),4,6,11;
    ~(x IN s) ==> MAX x (SETMAX s) = MAX x (SETMAX s) [12]
    proof
      assume ~(x IN s) [13];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [MAX]),4,13;
    (if x IN s then SETMAX s else MAX x (SETMAX s)) = MAX x (SETMAX s) [14]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [SETMAX_LEMMA]),4,14;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,3;
|miz}));;

let SETMAX_UNION = Miz3_inline.prove
 (`!s t. FINITE(s UNION t)
         ==> (SETMAX(s UNION t) = MAX (SETMAX s) (SETMAX t))`,
  ("@binding:Logic/fol.ml:554:4:SETMAX_UNION:0", {miz|forall s t.
    FINITE (s UNION t)
    ==> SETMAX (s UNION t) = MAX (SETMAX s) (SETMAX t)
proof
  forall t.
      FINITE t
      ==> (forall s.
               FINITE s
               ==> SETMAX (s UNION t) = MAX (SETMAX s) (SETMAX t)) [sufficient]
  proof
    let t be num->bool;
    assume FINITE t [hyp];
    SETMAX t = MAX 0 (SETMAX t) /\
    (forall x s.
         SETMAX (s UNION t) = MAX (SETMAX s) (SETMAX t) /\
         ~(x IN s) /\
         FINITE s
         ==> SETMAX (x INSERT s UNION t) =
             MAX (SETMAX (x INSERT s)) (SETMAX t)) [sufficient3]
    proof
      thus SETMAX t = MAX 0 (SETMAX t) by REWRITE_TAC [MAX; LE_0];
      thus forall x s.
          SETMAX (s UNION t) = MAX (SETMAX s) (SETMAX t) /\
          ~(x IN s) /\
          FINITE s
          ==> SETMAX (x INSERT s UNION t) =
              MAX (SETMAX (x INSERT s)) (SETMAX t)
      proof
        let x be num;
        let s be num->bool;
        assume SETMAX (s UNION t) = MAX (SETMAX s) (SETMAX t) /\ ~(x IN s) /\ FINITE s [hyp2];
        SETMAX (x INSERT (s UNION t)) = MAX (SETMAX (x INSERT s)) (SETMAX t) [sufficient4] by (ASM_SIMP_TAC [SETMAX_THM; FINITE_UNION] THEN REWRITE_TAC [MAX_ASSOC]), hyp, hyp2;
      qed by exec_tactic "let lemma =\n  prove\n    ((parse_term \"(x INSERT s) UNION t = x INSERT (s UNION t)\"),\n      (SET_TAC [])) in\nREWRITE_TAC [lemma]", hyp, hyp2, sufficient4;
    end;
    SETMAX ({} UNION t) = MAX (SETMAX {}) (SETMAX t) /\
    (forall x s.
         SETMAX (s UNION t) = MAX (SETMAX s) (SETMAX t) /\
         ~(x IN s) /\
         FINITE s
         ==> SETMAX (x INSERT s UNION t) =
             MAX (SETMAX (x INSERT s)) (SETMAX t)) [sufficient2] by REWRITE_TAC [UNION_EMPTY; SETMAX_THM], sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by SUBGOAL_THEN
  `!t. FINITE(t) ==> !s. FINITE(s) ==>
                        (SETMAX(s UNION t) = MAX (SETMAX s) (SETMAX t))`
  (fun th -> MESON_TAC [th; FINITE_UNION]), sufficient;
|miz}));;

let VARIANT_FINITE = Miz3_inline.prove
 (`!s:num->bool. FINITE(s) ==> ~(VARIANT(s) IN s)`,
  ("@binding:Logic/fol.ml:569:4:VARIANT_FINITE:0", {miz|!(s:num->bool).
    (FINITE:(num->bool)->bool) (s:num->bool)
    ==> ~((VARIANT:(num->bool)->num) (s:num->bool) IN (s:num->bool)) [1]
proof
  !(s:num->bool).
      (FINITE:(num->bool)->bool) (s:num->bool)
      ==> ~((SETMAX:(num->bool)->num) (s:num->bool) + 1 IN
            (s:num->bool)) [2]
    by MESON_TAC [SETMAX_MEMBER; ARITH_RULE (parse_term "~(x + 1 <= x)")];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [VARIANT]),2;
|miz}));;

let VARIANT_THM = Miz3_inline.prove
 (`!p. ~(VARIANT(FV p) IN FV(p))`,
  ("@binding:Logic/fol.ml:574:4:VARIANT_THM:0", {miz|forall p. ~(VARIANT (FV p) IN FV p)
proof
  let p be form;
  FINITE (FV p) [sufficient] by REWRITE_TAC [FV_FINITE];
qed by MATCH_MP_TAC VARIANT_FINITE, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Substitution in formulas.                                                 *)
(* ------------------------------------------------------------------------- *)

let formsubst = new_recursive_definition form_RECURSION
  `(formsubst v False = False) /\
   (formsubst v (Atom p l) = Atom p (MAP (termsubst v) l)) /\
   (formsubst v (q --> r) = (formsubst v q --> formsubst v r)) /\
   (formsubst v (!!x q) =
        let v' = valmod (x,V x) v in
        let z = if ?y. y IN FV(!!x q) /\ x IN FVT(v'(y))
                then VARIANT(FV(formsubst v' q)) else x in
        !!z (formsubst (valmod (x,V(z)) v) q))`;;

let FORMSUBST_TRIV = Miz3_inline.prove
 (`!p. formsubst V p = p`,
  ("@binding:Logic/fol.ml:592:4:FORMSUBST_TRIV:0", {miz|forall p. formsubst V p = p
proof
  now [branch]
    let a0 be num;
    let a1 be (term)list;
    thus Atom a0 (MAP (termsubst V) a1) = Atom a0 a1
    proof
      ALL (\x. termsubst V x = x) a1 [sufficient4] by REWRITE_TAC [TERMSUBST_TRIV; ALL_T];
      MAP (termsubst V) a1 = a1 [sufficient3] by MATCH_MP_TAC MAP_EQ_DEGEN, sufficient4;
    qed by AP_TERM_TAC, sufficient3;
  end;
  now [branch2]
    let a0 a1 be form;
    assume formsubst V a0 = a0 [hyp];
    assume formsubst V a1 = a1 [hyp2];
    thus formsubst V a0 --> formsubst V a1 = a0 --> a1 by ASM_REWRITE_TAC [], hyp, hyp2;
  end;
  now [branch3]
    let a0 be num;
    let a1 be form;
    assume formsubst V a1 = a1 [hyp3];
    thus (let v' = valmod (a0,V a0) V in
     let z =
         (if exists y. y IN FV (!! a0 a1) /\ a0 IN FVT (v' y)
          then VARIANT (FV (formsubst v' a1))
          else a0) in
     !! z (formsubst (valmod (a0,V z) V) a1)) =
    !! a0 a1
    proof
      !!
      (if exists y. (y IN FV a1 /\ ~(y = a0)) /\ a0 = y
       then VARIANT (FV (formsubst V a1))
       else a0)
      (formsubst
       (valmod
        (a0,
         V
         (if exists y. (y IN FV a1 /\ ~(y = a0)) /\ a0 = y
          then VARIANT (FV (formsubst V a1))
          else a0))
       V)
      a1) =
      !! a0 a1 [sufficient6] by (REWRITE_TAC [GSYM CONJ_ASSOC; EQ_SYM_EQ; TAUT `~(~p /\ p)`] THEN ASM_REWRITE_TAC [VALMOD_TRIV]), hyp3;
      !!
      (if exists y. y IN FV (!! a0 a1) /\ a0 IN FVT (V y)
       then VARIANT (FV (formsubst V a1))
       else a0)
      (formsubst
       (valmod
        (a0,
         V
         (if exists y. y IN FV (!! a0 a1) /\ a0 IN FVT (V y)
          then VARIANT (FV (formsubst V a1))
          else a0))
       V)
      a1) =
      !! a0 a1 [sufficient5] by REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; FV; IN_DELETE], sufficient6;
    qed by REWRITE_TAC [VALMOD_TRIV; LET_DEF; LET_END_DEF], sufficient5;
  end;
  (forall a0 a1. Atom a0 (MAP (termsubst V) a1) = Atom a0 a1) /\
  (forall a0 a1.
       formsubst V a0 = a0 /\ formsubst V a1 = a1
       ==> formsubst V a0 --> formsubst V a1 = a0 --> a1) /\
  (forall a0 a1.
       formsubst V a1 = a1
       ==> (let v' = valmod (a0,V a0) V in
            let z =
                (if exists y. y IN FV (!! a0 a1) /\ a0 IN FVT (v' y)
                 then VARIANT (FV (formsubst v' a1))
                 else a0) in
            !! z (formsubst (valmod (a0,V z) V) a1)) =
           !! a0 a1) [sufficient2] by REPEAT STRIP_TAC, branch, branch2, branch3;
  formsubst V False = False /\
  (forall a0 a1. formsubst V (Atom a0 a1) = Atom a0 a1) /\
  (forall a0 a1.
       formsubst V a0 = a0 /\ formsubst V a1 = a1
       ==> formsubst V (a0 --> a1) = a0 --> a1) /\
  (forall a0 a1.
       formsubst V a1 = a1 ==> formsubst V (!! a0 a1) = !! a0 a1) [sufficient] by REWRITE_TAC [formsubst], sufficient2;
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let FORMSUBST_VALUATION = Miz3_inline.prove
 (`!p v v'. (!x. x IN (FV p) ==> (v'(x) = v(x)))
            ==> (formsubst v' p = formsubst v p)`,
  ("@binding:Logic/fol.ml:603:4:FORMSUBST_VALUATION:0", {miz|!p v v'.
    (!x. x IN FV p ==> v' x = v x) ==> formsubst v' p = formsubst v p [1]
proof
  !a0 a1 v v'.
      (!x. x IN LIST_UNION (MAP FVT a1) ==> v' x = v x)
      ==> Atom a0 (MAP (termsubst v') a1) =
          Atom a0 (MAP (termsubst v) a1) [2]
  proof
    let a0 be num;
    !l v v'.
    (!x. x IN LIST_UNION (MAP FVT l) ==> v' x = v x)
    ==> Atom a0 (MAP (termsubst v') l) = Atom a0 (MAP (termsubst v) l) [3]
    proof
      let l be (term)list;
      !v' v.
          (!x. x IN LIST_UNION (MAP FVT l) ==> v' x = v x)
          ==> Atom a0 (MAP (termsubst v') l) =
              Atom a0 (MAP (termsubst v) l) [4]
      proof
        let v' v be num->term;
        assume !x. x IN LIST_UNION (MAP FVT l) ==> v' x = v x [5];
        ((!x. x IN LIST_UNION (MAP FVT []) ==> v' x = v x)
        ==> MAP (termsubst v') [] = MAP (termsubst v) []) [6]
          from REWRITE_TAC [MAP; LIST_UNION; IN_UNION];
        !h t.
            ((!x. x IN LIST_UNION (MAP FVT t) ==> v' x = v x)
             ==> MAP (termsubst v') t = MAP (termsubst v) t)
            ==> (!x.
                     x IN LIST_UNION (MAP FVT (CONS h t))
                     ==> v' x = v x)
            ==> MAP (termsubst v') (CONS h t) =
                MAP (termsubst v) (CONS h t) [7]
        proof
          let h be term;
          let t be (term)list;
          assume (!x. x IN LIST_UNION (MAP FVT t) ==> v' x = v x)
                 ==> MAP (termsubst v') t = MAP (termsubst v) t [8];
          (!x.
               x IN FVT h \/ x IN LIST_UNION (MAP FVT t) ==> v' x = v x)
          ==> CONS (termsubst v' h) (MAP (termsubst v') t) =
              CONS (termsubst v h) (MAP (termsubst v) t) [9]
            by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [TERMSUBST_VALUATION]),8;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; LIST_UNION; IN_UNION]),8,9;
        !l.
            (!x. x IN LIST_UNION (MAP FVT l) ==> v' x = v x)
            ==> MAP (termsubst v') l = MAP (termsubst v) l [10]
          by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),6,7;
        (!x. x IN LIST_UNION (MAP FVT l) ==> v' x = v x)
        ==> MAP (termsubst v') l = MAP (termsubst v) l [11]
          by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "l:term list"), (parse_term "l:term list"))),10;
        MAP (termsubst v') l = MAP (termsubst v) l [12]
          by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),5,11;
      qed by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),5,12;
    qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "l:term list")),3;
  !a0 a1.
      (!v v'.
           (!x. x IN FV a0 ==> v' x = v x)
           ==> formsubst v' a0 = formsubst v a0) /\
      (!v v'.
           (!x. x IN FV a1 ==> v' x = v x)
           ==> formsubst v' a1 = formsubst v a1)
      ==> (!v v'.
               (!x. x IN FV a0 \/ x IN FV a1 ==> v' x = v x)
               ==> formsubst v' a0 --> formsubst v' a1 =
                   formsubst v a0 --> formsubst v a1) [13]
    from MESON_TAC [];
  !p a1.
      (!v v'.
           (!x. x IN FV a1 ==> v' x = v x)
           ==> formsubst v' a1 = formsubst v a1)
      ==> (!v v'.
               (!x. x IN FV a1 /\ ~(x = p) ==> v' x = v x)
               ==> (let v'' = valmod (p,V p) v' in
                    let z =
                        (if ?y.
                                (y IN FV a1 /\ ~(y = p)) /\
                                p IN FVT (v'' y)
                         then VARIANT (FV (formsubst v'' a1))
                         else p) in
                    !! z (formsubst (valmod (p,V z) v') a1)) =
                   (let v' = valmod (p,V p) v in
                    let z =
                        (if ?y.
                                (y IN FV a1 /\ ~(y = p)) /\
                                p IN FVT (v' y)
                         then VARIANT (FV (formsubst v' a1))
                         else p) in
                    !! z (formsubst (valmod (p,V z) v) a1))) [14]
  proof
    let p be num;
    !v' v a1.
    (!x. x IN FV a1 /\ ~(x = p) ==> v' x = v x)
    ==> (!v v'.
       (!x. x IN FV a1 ==> v' x = v x)
       ==> formsubst v' a1 = formsubst v a1)
    ==> (let v'' = valmod (p,V p) v' in
    let z =
       (if ?y. (y IN FV a1 /\ ~(y = p)) /\ p IN FVT (v'' y)
        then VARIANT (FV (formsubst v'' a1))
        else p) in
    !! z (formsubst (valmod (p,V z) v') a1)) =
    (let v' = valmod (p,V p) v in
    let z =
       (if ?y. (y IN FV a1 /\ ~(y = p)) /\ p IN FVT (v' y)
        then VARIANT (FV (formsubst v' a1))
        else p) in
    !! z (formsubst (valmod (p,V z) v) a1)) [15]
    proof
      let v' v be num->term;
      let a1 be form;
      assume !x. x IN FV a1 /\ ~(x = p) ==> v' x = v x [16];
      assume !v v'.
                 (!x. x IN FV a1 ==> v' x = v x)
                 ==> formsubst v' a1 = formsubst v a1 [17];
      !y.
          ((y IN FV a1 /\ ~(y = p)) /\ p IN FVT (valmod (p,V p) v' y)) =
          ((y IN FV a1 /\ ~(y = p)) /\ p IN FVT (valmod (p,V p) v y)) [18]
      proof
        let y be num;
        v' y = v y
        ==> (p IN FVT (valmod (p,V p) v' y)) =
            (p IN FVT (valmod (p,V p) v y)) [19]
        proof
          assume v' y = v y [20];
          y = p
          ==> (p IN FVT (V p)) = (p IN FVT (if T then V p else v y)) [21]
          proof
            assume y = p [22];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),17,16,20,22;
          ~(y = p)
          ==> (p IN FVT (v' y)) = (p IN FVT (if F then V p else v y)) [23]
          proof
            assume ~(y = p) [24];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),17,16,20,24;
          (p IN FVT (if y = p then V p else v' y)) =
          (p IN FVT (if y = p then V p else v y)) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),17,16,20,21,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valmod]),17,16,20,25;
        y IN FV a1 /\ ~(y = p)
        ==> (p IN FVT (valmod (p,V p) v' y)) =
            (p IN FVT (valmod (p,V p) v y)) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (ANTE_RES_THEN ASSUME_TAC)),17,16,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> (a /\\ b <=> a /\\ c)"))),17,16,26;
      (\y. (y IN FV a1 /\ ~(y = p)) /\ p IN FVT (valmod (p,V p) v' y)) =
      (\y. (y IN FV a1 /\ ~(y = p)) /\ p IN FVT (valmod (p,V p) v y)) [27]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ABS_TAC),17,16,18;
      (?y. (y IN FV a1 /\ ~(y = p)) /\ p IN FVT (valmod (p,V p) v' y)) =
      (?y. (y IN FV a1 /\ ~(y = p)) /\ p IN FVT (valmod (p,V p) v y)) [28]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),17,16,27;
      (?y. (y IN FV a1 /\ ~(y = p)) /\ p IN FVT (valmod (p,V p) v y))
      ==> !! (VARIANT (FV (formsubst (valmod (p,V p) v') a1)))
          (formsubst
           (valmod
            (p,V (VARIANT (FV (formsubst (valmod (p,V p) v') a1))))
           v')
          a1) =
          !!
          (if T
           then VARIANT (FV (formsubst (valmod (p,V p) v) a1))
           else p)
          (formsubst
           (valmod
            (p,
             V
             (if T
              then VARIANT (FV (formsubst (valmod (p,V p) v) a1))
              else p))
           v)
          a1) [29]
      proof
        assume ?y.
                   (y IN FV a1 /\ ~(y = p)) /\
                   p IN FVT (valmod (p,V p) v y) [30];
        !x. x IN FV a1 ==> valmod (p,V p) v' x = valmod (p,V p) v x [31]
        proof
          let x be num;
          x = p ==> x IN FV a1 ==> V p = (if T then V p else v x) [32]
          proof
            assume x = p [33];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),17,16,30,33;
          ~(x = p) ==> x IN FV a1 ==> v' x = (if F then V p else v x) [34]
          proof
            assume ~(x = p) [35];
            x IN FV a1 ==> v' x = v x [36]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),17,16,30,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,30,35,36;
          x IN FV a1
          ==> (if x = p then V p else v' x) =
              (if x = p then V p else v x) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),17,16,30,32,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valmod]),17,16,30,37;
        formsubst (valmod (p,V p) v') a1 =
        formsubst (valmod (p,V p) v) a1 [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),17,16,30,31;
        FV (formsubst (valmod (p,V p) v') a1) =
        FV (formsubst (valmod (p,V p) v) a1) [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),17,16,30,38;
        VARIANT (FV (formsubst (valmod (p,V p) v') a1)) =
        VARIANT (FV (formsubst (valmod (p,V p) v) a1)) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),17,16,30,39;
        !x.
            x IN FV a1
            ==> valmod
                (p,V (VARIANT (FV (formsubst (valmod (p,V p) v') a1))))
                v'
                x =
                valmod
                (p,V (VARIANT (FV (formsubst (valmod (p,V p) v) a1))))
                v
                x [41]
        proof
          let x be num;
          x IN FV a1
          ==> valmod
              (p,V (VARIANT (FV (formsubst (valmod (p,V p) v') a1))))
              v'
              x =
              valmod
              (p,V (VARIANT (FV (formsubst (valmod (p,V p) v) a1))))
              v
              x [42]
          proof
            assume x IN FV a1 [43];
            x = p
            ==> V
                (VARIANT
                (FV (formsubst (\y. if y = p then V p else v' y) a1))) =
                (if T
                 then V
                      (VARIANT
                      (FV
                      (formsubst (\y. if y = p then V p else v y) a1)))
                 else v x) [44]
            proof
              assume x = p [45];
              !y.
                  y IN FV a1
                  ==> (\y. if y = p then V p else v' y) y =
                      (\y. if y = p then V p else v y) y [46]
              proof
                let y be num;
                y = p ==> y IN FV a1 ==> V p = (if T then V p else v y) [47]
                proof
                  assume y = p [48];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),17,16,30,43,45,48;
                ~(y = p)
                ==> y IN FV a1
                ==> v' y = (if F then V p else v y) [49]
                proof
                  assume ~(y = p) [50];
                  y IN FV a1 ==> v' y = v y [51]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,30,43,45,50;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,30,43,45,50,51;
                y IN FV a1
                ==> (if y = p then V p else v' y) =
                    (if y = p then V p else v y) [52]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),17,16,30,43,45,47,49;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),17,16,30,43,45,52;
              !x.
                  x IN FV a1
                  ==> (\y. if y = p then V p else v' y) x =
                      (\y. if y = p then V p else v y) x [53]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num"))),17,16,30,43,45,46;
              formsubst (\y. if y = p then V p else v' y) a1 =
              formsubst (\y. if y = p then V p else v y) a1 [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),17,16,30,43,45,53;
              FV (formsubst (\y. if y = p then V p else v' y) a1) =
              FV (formsubst (\y. if y = p then V p else v y) a1) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),17,16,30,43,45,54;
              VARIANT
              (FV (formsubst (\y. if y = p then V p else v' y) a1)) =
              VARIANT
              (FV (formsubst (\y. if y = p then V p else v y) a1)) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),17,16,30,43,45,55;
              V
              (VARIANT
              (FV (formsubst (\y. if y = p then V p else v' y) a1))) =
              V
              (VARIANT
              (FV (formsubst (\y. if y = p then V p else v y) a1))) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),17,16,30,43,45,56;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,30,43,45,57;
            ~(x = p)
            ==> v' x =
                (if F
                 then V
                      (VARIANT
                      (FV
                      (formsubst (\y. if y = p then V p else v y) a1)))
                 else v x) [58]
            proof
              assume ~(x = p) [59];
              v' x = v x [60]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,30,43,59;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,30,43,59,60;
            (if x = p
             then V
                  (VARIANT
                  (FV (formsubst (\y. if y = p then V p else v' y) a1)))
             else v' x) =
            (if x = p
             then V
                  (VARIANT
                  (FV (formsubst (\y. if y = p then V p else v y) a1)))
             else v x) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),17,16,30,43,44,58;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),17,16,30,43,61;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),17,16,30,42;
        formsubst
        (valmod (p,V (VARIANT (FV (formsubst (valmod (p,V p) v') a1))))
        v')
        a1 =
        formsubst
        (valmod (p,V (VARIANT (FV (formsubst (valmod (p,V p) v) a1))))
        v)
        a1 [62]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),17,16,30,41;
        !! (VARIANT (FV (formsubst (valmod (p,V p) v') a1)))
        (formsubst
         (valmod
          (p,V (VARIANT (FV (formsubst (valmod (p,V p) v') a1))))
         v')
        a1) =
        !! (VARIANT (FV (formsubst (valmod (p,V p) v) a1)))
        (formsubst
         (valmod (p,V (VARIANT (FV (formsubst (valmod (p,V p) v) a1))))
         v)
        a1) [63]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (BINOP_TAC),17,16,30,40,62;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [VALMOD_VALMOD]),17,16,30,63;
      ~(?y. (y IN FV a1 /\ ~(y = p)) /\ p IN FVT (valmod (p,V p) v y))
      ==> !! p (formsubst (valmod (p,V p) v') a1) =
          !!
          (if F
           then VARIANT (FV (formsubst (valmod (p,V p) v) a1))
           else p)
          (formsubst
           (valmod
            (p,
             V
             (if F
              then VARIANT (FV (formsubst (valmod (p,V p) v) a1))
              else p))
           v)
          a1) [64]
      proof
        assume ~(?y.
                     (y IN FV a1 /\ ~(y = p)) /\
                     p IN FVT (valmod (p,V p) v y)) [65];
        !x. x IN FV a1 ==> valmod (p,V p) v' x = valmod (p,V p) v x [66]
        proof
          let x be num;
          x = p ==> x IN FV a1 ==> V p = (if T then V p else v x) [67]
          proof
            assume x = p [68];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),17,16,65,68;
          ~(x = p) ==> x IN FV a1 ==> v' x = (if F then V p else v x) [69]
          proof
            assume ~(x = p) [70];
            x IN FV a1 ==> v' x = v x [71]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),17,16,65,70;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,65,70,71;
          x IN FV a1
          ==> (if x = p then V p else v' x) =
              (if x = p then V p else v x) [72]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),17,16,65,67,69;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valmod]),17,16,65,72;
        formsubst (valmod (p,V p) v') a1 =
        formsubst (valmod (p,V p) v) a1 [73]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),17,16,65,66;
        !! p (formsubst (valmod (p,V p) v') a1) =
        !! p (formsubst (valmod (p,V p) v) a1) [74]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),17,16,65,73;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [VALMOD_VALMOD]),17,16,65,74;
      !!
      (if ?y. (y IN FV a1 /\ ~(y = p)) /\ p IN FVT (valmod (p,V p) v y)
       then VARIANT (FV (formsubst (valmod (p,V p) v') a1))
       else p)
      (formsubst
       (valmod
        (p,
         V
         (if ?y.
                 (y IN FV a1 /\ ~(y = p)) /\
                 p IN FVT (valmod (p,V p) v y)
          then VARIANT (FV (formsubst (valmod (p,V p) v') a1))
          else p))
       v')
      a1) =
      !!
      (if ?y. (y IN FV a1 /\ ~(y = p)) /\ p IN FVT (valmod (p,V p) v y)
       then VARIANT (FV (formsubst (valmod (p,V p) v) a1))
       else p)
      (formsubst
       (valmod
        (p,
         V
         (if ?y.
                 (y IN FV a1 /\ ~(y = p)) /\
                 p IN FVT (valmod (p,V p) v y)
          then VARIANT (FV (formsubst (valmod (p,V p) v) a1))
          else p))
       v)
      a1) [75]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),17,16,29,64;
      !!
      (if ?y.
              (y IN FV a1 /\ ~(y = p)) /\
              p IN FVT (valmod (p,V p) v' y)
       then VARIANT (FV (formsubst (valmod (p,V p) v') a1))
       else p)
      (formsubst
       (valmod
        (p,
         V
         (if ?y.
                 (y IN FV a1 /\ ~(y = p)) /\
                 p IN FVT (valmod (p,V p) v' y)
          then VARIANT (FV (formsubst (valmod (p,V p) v') a1))
          else p))
       v')
      a1) =
      !!
      (if ?y. (y IN FV a1 /\ ~(y = p)) /\ p IN FVT (valmod (p,V p) v y)
       then VARIANT (FV (formsubst (valmod (p,V p) v) a1))
       else p)
      (formsubst
       (valmod
        (p,
         V
         (if ?y.
                 (y IN FV a1 /\ ~(y = p)) /\
                 p IN FVT (valmod (p,V p) v y)
          then VARIANT (FV (formsubst (valmod (p,V p) v) a1))
          else p))
       v)
      a1) [76] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(?y. (y IN FV a1 /\\ ~(y = p)) /\\ p IN FVT (valmod (p,V p) v' y)) <=>\n      (?y. (y IN FV a1 /\\ ~(y = p)) /\\ p IN FVT (valmod (p,V p) v y))")
  SUBST1_TAC),17,16,28,75;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),17,16,76;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),15;
  !a0 a1.
      (!v v'.
           (!x. x IN FV a1 ==> v' x = v x)
           ==> formsubst v' a1 = formsubst v a1)
      ==> (!v v'.
               (!x. x IN FV a1 /\ ~(x = a0) ==> v' x = v x)
               ==> (let v'' = valmod (a0,V a0) v' in
                    let z =
                        (if ?y.
                                (y IN FV a1 /\ ~(y = a0)) /\
                                a0 IN FVT (v'' y)
                         then VARIANT (FV (formsubst v'' a1))
                         else a0) in
                    !! z (formsubst (valmod (a0,V z) v') a1)) =
                   (let v' = valmod (a0,V a0) v in
                    let z =
                        (if ?y.
                                (y IN FV a1 /\ ~(y = a0)) /\
                                a0 IN FVT (v' y)
                         then VARIANT (FV (formsubst v' a1))
                         else a0) in
                    !! z (formsubst (valmod (a0,V z) v) a1))) [77]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "p:num")),14;
  (!a0 a1 v v'.
       (!x. x IN LIST_UNION (MAP FVT a1) ==> v' x = v x)
       ==> Atom a0 (MAP (termsubst v') a1) =
           Atom a0 (MAP (termsubst v) a1)) /\
  (!a0 a1.
       (!v v'.
            (!x. x IN FV a0 ==> v' x = v x)
            ==> formsubst v' a0 = formsubst v a0) /\
       (!v v'.
            (!x. x IN FV a1 ==> v' x = v x)
            ==> formsubst v' a1 = formsubst v a1)
       ==> (!v v'.
                (!x. x IN FV a0 \/ x IN FV a1 ==> v' x = v x)
                ==> formsubst v' a0 --> formsubst v' a1 =
                    formsubst v a0 --> formsubst v a1)) /\
  (!a0 a1.
       (!v v'.
            (!x. x IN FV a1 ==> v' x = v x)
            ==> formsubst v' a1 = formsubst v a1)
       ==> (!v v'.
                (!x. x IN FV a1 /\ ~(x = a0) ==> v' x = v x)
                ==> (let v'' = valmod (a0,V a0) v' in
                     let z =
                         (if ?y.
                                 (y IN FV a1 /\ ~(y = a0)) /\
                                 a0 IN FVT (v'' y)
                          then VARIANT (FV (formsubst v'' a1))
                          else a0) in
                     !! z (formsubst (valmod (a0,V z) v') a1)) =
                    (let v' = valmod (a0,V a0) v in
                     let z =
                         (if ?y.
                                 (y IN FV a1 /\ ~(y = a0)) /\
                                 a0 IN FVT (v' y)
                          then VARIANT (FV (formsubst v' a1))
                          else a0) in
                     !! z (formsubst (valmod (a0,V z) v) a1)))) [78]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),2,13,77;
  (!v v'.
       (!x. x IN FV False ==> v' x = v x)
       ==> formsubst v' False = formsubst v False) /\
  (!a0 a1 v v'.
       (!x. x IN FV (Atom a0 a1) ==> v' x = v x)
       ==> formsubst v' (Atom a0 a1) = formsubst v (Atom a0 a1)) /\
  (!a0 a1.
       (!v v'.
            (!x. x IN FV a0 ==> v' x = v x)
            ==> formsubst v' a0 = formsubst v a0) /\
       (!v v'.
            (!x. x IN FV a1 ==> v' x = v x)
            ==> formsubst v' a1 = formsubst v a1)
       ==> (!v v'.
                (!x. x IN FV (a0 --> a1) ==> v' x = v x)
                ==> formsubst v' (a0 --> a1) = formsubst v (a0 --> a1))) /\
  (!a0 a1.
       (!v v'.
            (!x. x IN FV a1 ==> v' x = v x)
            ==> formsubst v' a1 = formsubst v a1)
       ==> (!v v'.
                (!x. x IN FV (!! a0 a1) ==> v' x = v x)
                ==> formsubst v' (!! a0 a1) = formsubst v (!! a0 a1))) [79]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FV; formsubst; IN_UNION; IN_DELETE]),78;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),79;
|miz}));;

let FORMSUBST_FV = Miz3_inline.prove
 (`!p i. FV(formsubst i p) = {x | ?y. y IN FV(p) /\ x IN FVT(i y)}`,
  ("@binding:Logic/fol.ml:647:4:FORMSUBST_FV:0", {miz|!p i. FV (formsubst i p) = {x | ?y. y IN FV p /\ x IN FVT (i y)} [1]
proof
  !i.
      ({} :num->bool) =
      {x | ?y. y IN ({} :num->bool) /\ x IN FVT (i y)} [2]
    by REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM];
  !i.
      LIST_UNION
      (MAP (\x. {x' | ?y. y IN FVT x /\ x' IN FVT (i y)}) []) =
      {x | ?y. y IN LIST_UNION (MAP FVT []) /\ x IN FVT (i y)} [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LIST_UNION; MAP]),2;
  !h t.
      (!i.
           LIST_UNION
           (MAP (\x. {x' | ?y. y IN FVT x /\ x' IN FVT (i y)}) t) =
           {x | ?y. y IN LIST_UNION (MAP FVT t) /\ x IN FVT (i y)})
      ==> (!i.
               LIST_UNION
               (MAP (\x. {x' | ?y. y IN FVT x /\ x' IN FVT (i y)})
               (CONS h t)) =
               {x | ?y.
                        y IN LIST_UNION (MAP FVT (CONS h t)) /\
                        x IN FVT (i y)}) [4]
  proof
    let h be term;
    let t be (term)list;
    assume !i.
               LIST_UNION
               (MAP (\x. {x' | ?y. y IN FVT x /\ x' IN FVT (i y)}) t) =
               {x | ?y. y IN LIST_UNION (MAP FVT t) /\ x IN FVT (i y)} [5];
    !i x.
    ((?y. y IN FVT h /\ x IN FVT (i y)) \/
    (?y. y IN LIST_UNION (MAP FVT t) /\ x IN FVT (i y))) =
    (?y. (y IN FVT h \/ y IN LIST_UNION (MAP FVT t)) /\ x IN FVT (i y)) [6]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),5;
    !i.
    {x | ?y. y IN FVT h /\ x IN FVT (i y)} UNION
    {x | ?y. y IN LIST_UNION (MAP FVT t) /\ x IN FVT (i y)} =
    {x | ?y. y IN FVT h UNION LIST_UNION (MAP FVT t) /\ x IN FVT (i y)} [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; IN_UNION]),5,6;
    !i.
    {x | ?y. y IN FVT h /\ x IN FVT (i y)} UNION
    LIST_UNION (MAP (\x. {x' | ?y. y IN FVT x /\ x' IN FVT (i y)}) t) =
    {x | ?y. y IN FVT h UNION LIST_UNION (MAP FVT t) /\ x IN FVT (i y)} [8]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LIST_UNION; MAP]),5,8;
  !a1 i.
      LIST_UNION
      (MAP (\x. {x' | ?y. y IN FVT x /\ x' IN FVT (i y)}) a1) =
      {x | ?y. y IN LIST_UNION (MAP FVT a1) /\ x IN FVT (i y)} [9]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
  !a1 i.
      LIST_UNION (MAP FVT (MAP (termsubst i) a1)) =
      {x | ?y. y IN LIST_UNION (MAP FVT a1) /\ x IN FVT (i y)} [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM MAP_o; o_DEF; TERMSUBST_FVT]),9;
  !a0 a1 i.
      (!i.
           FV (formsubst i a1) = {x | ?y. y IN FV a1 /\ x IN FVT (i y)})
      ==> (!i.
               FV (formsubst i a0) =
               {x | ?y. y IN FV a0 /\ x IN FVT (i y)})
      ==> FV (formsubst i a0) UNION FV (formsubst i a1) =
          {x | ?y. y IN FV a0 UNION FV a1 /\ x IN FVT (i y)} [11]
  proof
    let a0 a1 be form;
    let i be num->term;
    assume !i.
               FV (formsubst i a1) =
               {x | ?y. y IN FV a1 /\ x IN FVT (i y)} [12];
    assume !i.
               FV (formsubst i a0) =
               {x | ?y. y IN FV a0 /\ x IN FVT (i y)} [13];
    !x.
    ((?y. y IN FV a0 /\ x IN FVT (i y)) \/
    (?y. y IN FV a1 /\ x IN FVT (i y))) =
    (?y. (y IN FV a0 \/ y IN FV a1) /\ x IN FVT (i y)) [14]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),13,12;
    {x | ?y. y IN FV a0 /\ x IN FVT (i y)} UNION
    {x | ?y. y IN FV a1 /\ x IN FVT (i y)} =
    {x | ?y. y IN FV a0 UNION FV a1 /\ x IN FVT (i y)} [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; IN_UNION]),13,12,14;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),13,12,15;
  !a0 a1.
      (!i.
           FV (formsubst i a0) = {x | ?y. y IN FV a0 /\ x IN FVT (i y)}) /\
      (!i.
           FV (formsubst i a1) = {x | ?y. y IN FV a1 /\ x IN FVT (i y)})
      ==> (!i.
               FV (formsubst i a0) UNION FV (formsubst i a1) =
               {x | ?y. y IN FV a0 UNION FV a1 /\ x IN FVT (i y)}) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),11;
  !a1 a0 i.
      (!i.
           FV (formsubst i a1) = {x | ?y. y IN FV a1 /\ x IN FVT (i y)})
      ==> FV
          (let v' = valmod (a0,V a0) i in
           let z =
               (if ?y. y IN FV a1 DELETE a0 /\ a0 IN FVT (v' y)
                then VARIANT (FV (formsubst v' a1))
                else a0) in
           !! z (formsubst (valmod (a0,V z) i) a1)) =
          {x | ?y. y IN FV a1 DELETE a0 /\ x IN FVT (i y)} [17]
  proof
    let a1 be form;
    let a0 be num;
    let i be num->term;
    assume !i.
               FV (formsubst i a1) =
               {x | ?y. y IN FV a1 /\ x IN FVT (i y)} [18];
    (?y. y IN FV a1 DELETE a0 /\ a0 IN FVT (valmod (a0,V a0) i y))
    ==> FV
    (!! (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)))
    (formsubst
    (valmod (a0,V (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)))) i)
    a1)) =
    {x | ?y. y IN FV a1 DELETE a0 /\ x IN FVT (i y)} [19]
    proof
      assume ?y.
                 y IN FV a1 DELETE a0 /\
                 a0 IN FVT (valmod (a0,V a0) i y) [20];
      !a0'.
          VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)) = a0'
          ==> ~(a0' IN FV (formsubst (valmod (a0,V a0) i) a1))
          ==> FV (formsubst (valmod (a0,V a0') i) a1) DELETE a0' =
              {x | ?y. y IN FV a1 DELETE a0 /\ x IN FVT (i y)} [21]
      proof
        let a0' be num;
        assume VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)) = a0' [22];
        !x.
            ~(?y. y IN FV a1 /\ a0' IN FVT (valmod (a0,V a0) i y))
            ==> (?y.
                     (y IN FV a1 /\ x IN FVT (valmod (a0,V a0') i y)) /\
                     ~(x = a0')) =
                (?y. (y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y)) [23]
        proof
          let x be num;
          assume ~(?y. y IN FV a1 /\ a0' IN FVT (valmod (a0,V a0) i y)) [24];
          !y.
              ((y IN FV a1 /\ x IN FVT (valmod (a0,V a0') i y)) /\
               ~(x = a0')) =
              ((y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y)) [25]
          proof
            let y be num;
            y = a0
            ==> ~(y IN FV a1 /\ a0' IN FVT (V a0))
            ==> ((y IN FV a1 /\ x IN FVT (if T then V a0' else i y)) /\
                 ~(x = a0')) =
                ((y IN FV a1 /\ ~T) /\ x IN FVT (i y)) [26]
            proof
              assume y = a0 [27];
              ~(a0 IN FV a1 /\ a0' = a0)
              ==> ~((a0 IN FV a1 /\ x = a0') /\ ~(x = a0')) [28]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC []),18,20,22,27;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; IN_DELETE]),18,20,22,27,28;
            ~(y = a0)
            ==> ~(y IN FV a1 /\ a0' IN FVT (i y))
            ==> ((y IN FV a1 /\ x IN FVT (if F then V a0' else i y)) /\
                 ~(x = a0')) =
                ((y IN FV a1 /\ ~F) /\ x IN FVT (i y)) [29]
            proof
              assume ~(y = a0) [30];
              ~(y IN FV a1 /\ a0' IN FVT (i y))
              ==> ((y IN FV a1 /\ x IN FVT (i y)) /\ ~(x = a0')) =
                  (y IN FV a1 /\ x IN FVT (i y)) [31]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC []),18,20,22,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; IN_DELETE]),18,20,22,30,31;
            ~(y IN FV a1 /\ a0' IN FVT (if y = a0 then V a0 else i y))
            ==> ((y IN FV a1 /\
                  x IN FVT (if y = a0 then V a0' else i y)) /\
                 ~(x = a0')) =
                ((y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y)) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),18,20,22,26,29;
            ~(y IN FV a1 /\ a0' IN FVT (valmod (a0,V a0) i y))
            ==> ((y IN FV a1 /\ x IN FVT (valmod (a0,V a0') i y)) /\
                 ~(x = a0')) =
                ((y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y)) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valmod]),18,20,22,32;
            (!y. ~(y IN FV a1 /\ a0' IN FVT (valmod (a0,V a0) i y)))
            ==> ((y IN FV a1 /\ x IN FVT (valmod (a0,V a0') i y)) /\
                 ~(x = a0')) =
                ((y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "y:num")))),18,20,22,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EXISTS_THM]))),18,20,22,24,34;
          (\y.
               (y IN FV a1 /\ x IN FVT (valmod (a0,V a0') i y)) /\
               ~(x = a0')) =
          (\y. (y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y)) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABS_TAC),18,20,22,24,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),18,20,22,24,35;
        ~(?y. y IN FV a1 /\ a0' IN FVT (valmod (a0,V a0) i y))
        ==> (!x.
                 (?y.
                      (y IN FV a1 /\ x IN FVT (valmod (a0,V a0') i y)) /\
                      ~(x = a0')) =
                 (?y. (y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y))) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),18,20,22,23;
        ~(?y. y IN FV a1 /\ a0' IN FVT (valmod (a0,V a0) i y))
        ==> (!x.
                 ((?y. y IN FV a1 /\ x IN FVT (valmod (a0,V a0') i y)) /\
                  ~(x = a0')) =
                 (?y. (y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y))) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM]),18,20,22,36;
        ~(a0' IN
          {x | ?y. y IN FV a1 /\ x IN FVT (valmod (a0,V a0) i y)})
        ==> {x | ?y. y IN FV a1 /\ x IN FVT (valmod (a0,V a0') i y)} DELETE
            a0' =
            {x | ?y. y IN FV a1 DELETE a0 /\ x IN FVT (i y)} [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_DELETE; IN_ELIM_THM]),18,20,22,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),18,20,22,38;
      ~(VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)) IN
        FV (formsubst (valmod (a0,V a0) i) a1))
      ==> FV
          (formsubst
           (valmod
            (a0,V (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))))
           i)
          a1) DELETE
          VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)) =
          {x | ?y. y IN FV a1 DELETE a0 /\ x IN FVT (i y)} [39]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC
  (parse_term "a0' = VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))")),18,20,21;
      FV
      (formsubst
       (valmod
        (a0,V (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))))
       i)
      a1) DELETE
      VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)) =
      {x | ?y. y IN FV a1 DELETE a0 /\ x IN FVT (i y)} [40]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "formsubst (valmod (a0,V a0) i) a1") VARIANT_THM)),18,20,39;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FV; VALMOD_VALMOD]),18,20,40;
    ~(?y. y IN FV a1 DELETE a0 /\ a0 IN FVT (valmod (a0,V a0) i y))
    ==> FV (!! a0 (formsubst (valmod (a0,V a0) i) a1)) =
    {x | ?y. y IN FV a1 DELETE a0 /\ x IN FVT (i y)} [41]
    proof
      assume ~(?y.
                   y IN FV a1 DELETE a0 /\
                   a0 IN FVT (valmod (a0,V a0) i y)) [42];
      !x.
          (?y.
               (y IN FV a1 /\ x IN FVT (valmod (a0,V a0) i y)) /\
               ~(x = a0)) =
          (?y. (y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y)) [43]
      proof
        let x be num;
        !y.
            ((y IN FV a1 /\ x IN FVT (valmod (a0,V a0) i y)) /\
             ~(x = a0)) =
            ((y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y)) [44]
        proof
          let y be num;
          y = a0
          ==> ~(y IN FV a1 DELETE a0 /\ a0 IN FVT (V a0))
          ==> ((y IN FV a1 /\ x IN FVT (V a0)) /\ ~(x = a0)) =
              ((y IN FV a1 /\ ~T) /\ x IN FVT (i y)) [45]
          proof
            assume y = a0 [46];
            ~((a0 IN FV a1 /\ x = a0) /\ ~(x = a0)) [47]
              by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),18,46;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; IN_DELETE]),18,46,47;
          ~(y = a0)
          ==> ~(y IN FV a1 DELETE a0 /\ a0 IN FVT (i y))
          ==> ((y IN FV a1 /\ x IN FVT (i y)) /\ ~(x = a0)) =
              ((y IN FV a1 /\ ~F) /\ x IN FVT (i y)) [48]
          proof
            assume ~(y = a0) [49];
            ~(y IN FV a1 /\ a0 IN FVT (i y))
            ==> ((y IN FV a1 /\ x IN FVT (i y)) /\ ~(x = a0)) =
                (y IN FV a1 /\ x IN FVT (i y)) [50]
              by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),18,49;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; IN_DELETE]),18,49,50;
          ~(y IN FV a1 DELETE a0 /\
            a0 IN FVT (if y = a0 then V a0 else i y))
          ==> ((y IN FV a1 /\ x IN FVT (if y = a0 then V a0 else i y)) /\
               ~(x = a0)) =
              ((y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y)) [51]
            by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),18,45,48;
          ~(y IN FV a1 DELETE a0 /\ a0 IN FVT (valmod (a0,V a0) i y))
          ==> ((y IN FV a1 /\ x IN FVT (valmod (a0,V a0) i y)) /\
               ~(x = a0)) =
              ((y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y)) [52]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [valmod]),18,51;
          (!y.
               ~(y IN FV a1 DELETE a0 /\
                 a0 IN FVT (valmod (a0,V a0) i y)))
          ==> ((y IN FV a1 /\ x IN FVT (valmod (a0,V a0) i y)) /\
               ~(x = a0)) =
              ((y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y)) [53]
            by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "y:num")))),18,52;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EXISTS_THM]))),18,42,53;
        (\y.
             (y IN FV a1 /\ x IN FVT (valmod (a0,V a0) i y)) /\
             ~(x = a0)) =
        (\y. (y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y)) [54]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ABS_TAC),18,42,44;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),18,42,54;
      !x.
          ((?y. y IN FV a1 /\ x IN FVT (valmod (a0,V a0) i y)) /\
           ~(x = a0)) =
          (?y. (y IN FV a1 /\ ~(y = a0)) /\ x IN FVT (i y)) [55]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM]),18,42,43;
      {x | ?y. y IN FV a1 /\ x IN FVT (valmod (a0,V a0) i y)} DELETE a0 =
      {x | ?y. y IN FV a1 DELETE a0 /\ x IN FVT (i y)} [56]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_DELETE; IN_ELIM_THM]),18,42,55;
      FV (formsubst (valmod (a0,V a0) i) a1) DELETE a0 =
      {x | ?y. y IN FV a1 DELETE a0 /\ x IN FVT (i y)} [57]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),18,42,56;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FV; VALMOD_VALMOD]),18,42,57;
    FV
    (!!
    (if ?y. y IN FV a1 DELETE a0 /\ a0 IN FVT (valmod (a0,V a0) i y)
     then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
     else a0)
    (formsubst
    (valmod
    (a0,
    V
    (if ?y. y IN FV a1 DELETE a0 /\ a0 IN FVT (valmod (a0,V a0) i y)
     then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
     else a0))
    i)
    a1)) =
    {x | ?y. y IN FV a1 DELETE a0 /\ x IN FVT (i y)} [58]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),18,19,41;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),18,58;
  !a0 a1.
      (!i.
           FV (formsubst i a1) = {x | ?y. y IN FV a1 /\ x IN FVT (i y)})
      ==> (!i.
               FV
               (let v' = valmod (a0,V a0) i in
                let z =
                    (if ?y. y IN FV a1 DELETE a0 /\ a0 IN FVT (v' y)
                     then VARIANT (FV (formsubst v' a1))
                     else a0) in
                !! z (formsubst (valmod (a0,V z) i) a1)) =
               {x | ?y. y IN FV a1 DELETE a0 /\ x IN FVT (i y)}) [59]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),17;
  (!i. {} = {x | ?(y :num). (y :num) IN {} /\ x IN FVT (i (y :num))}) /\
  (!a1 i.
       LIST_UNION (MAP FVT (MAP (termsubst i) a1)) =
       {x | ?(y :num).
                (y :num) IN LIST_UNION (MAP FVT a1) /\
                x IN FVT (i (y :num))}) /\
  (!a0 a1.
       (!i.
            FV (formsubst i a0) =
            {x | ?(y :num). (y :num) IN FV a0 /\ x IN FVT (i (y :num))}) /\
       (!i.
            FV (formsubst i a1) =
            {x | ?(y :num). (y :num) IN FV a1 /\ x IN FVT (i (y :num))})
       ==> (!i.
                FV (formsubst i a0) UNION FV (formsubst i a1) =
                {x | ?(y :num).
                         (y :num) IN FV a0 UNION FV a1 /\
                         x IN FVT (i (y :num))})) /\
  (!a0 a1.
       (!i.
            FV (formsubst i a1) =
            {x | ?(y :num). (y :num) IN FV a1 /\ x IN FVT (i (y :num))})
       ==> (!i.
                FV
                (let v' = valmod (a0,V a0) i in
                 let z =
                     (if ?(y :num).
                             (y :num) IN FV a1 DELETE a0 /\
                             a0 IN FVT (v' (y :num))
                      then VARIANT (FV (formsubst v' a1))
                      else a0) in
                 !! z (formsubst (valmod (a0,V z) i) a1)) =
                {x | ?(y :num).
                         (y :num) IN FV a1 DELETE a0 /\
                         x IN FVT (i (y :num))})) [60]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),2,10,16,59;
  (!i.
       FV (formsubst i False) =
       {x | ?y. y IN FV False /\ x IN FVT (i y)}) /\
  (!a0 a1 i.
       FV (formsubst i (Atom a0 a1)) =
       {x | ?y. y IN FV (Atom a0 a1) /\ x IN FVT (i y)}) /\
  (!a0 a1.
       (!i.
            FV (formsubst i a0) =
            {x | ?y. y IN FV a0 /\ x IN FVT (i y)}) /\
       (!i.
            FV (formsubst i a1) =
            {x | ?y. y IN FV a1 /\ x IN FVT (i y)})
       ==> (!i.
                FV (formsubst i (a0 --> a1)) =
                {x | ?y. y IN FV (a0 --> a1) /\ x IN FVT (i y)})) /\
  (!a0 a1.
       (!i.
            FV (formsubst i a1) =
            {x | ?y. y IN FV a1 /\ x IN FVT (i y)})
       ==> (!i.
                FV (formsubst i (!! a0 a1)) =
                {x | ?y. y IN FV (!! a0 a1) /\ x IN FVT (i y)})) [61]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst; FV]),60;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),61;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Important lemmas about substitution and renaming.                         *)
(* ------------------------------------------------------------------------- *)

let HOLDS_FORMSUBST = Miz3_inline.prove
 (`!p i v. holds M (v:num->A) (formsubst i p) <=>
           holds M (termval M v o i) p`,
  ("@binding:Logic/fol.ml:683:4:HOLDS_FORMSUBST:0", {miz|parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
!p i v. holds M v (formsubst i p) = holds M (termval M v o i) p [1]
proof
  !a0 v i a1.
      Pred M a0 (MAP (termval M v) (MAP (termsubst i) a1)) =
      Pred M a0 (MAP (termval M (termval M v o i)) a1) [2]
  proof
    let a0 be num;
    let v be num->A;
    let i be num->term;
    let a1 be (term)list;
    ALL (\x. (termval M v o termsubst i) x = termval M (termval M v o i) x) a1 [3]
      by REWRITE_TAC [o_THM; TERMVAL_TERMSUBST; ALL_T];
    MAP (termval M v o termsubst i) a1 = MAP (termval M (termval M v o i)) a1 [4]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MAP_EQ),3;
    MAP (termval M v) (MAP (termsubst i) a1) =
    MAP (termval M (termval M v o i)) a1 [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM MAP_o]),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),5;
  !a0 a1 v i.
      (!i v. holds M v (formsubst i a1) = holds M (termval M v o i) a1)
      ==> (!i v.
               holds M v (formsubst i a0) =
               holds M (termval M v o i) a0)
      ==> (holds M v (formsubst i a0) ==> holds M v (formsubst i a1)) =
          (holds M (termval M v o i) a0
           ==> holds M (termval M v o i) a1) [6]
  proof
    let a0 a1 be form;
    let v be num->A;
    let i be num->term;
    assume !i v.
               holds M v (formsubst i a1) =
               holds M (termval M v o i) a1 [7];
    assume !i v.
               holds M v (formsubst i a0) =
               holds M (termval M v o i) a0 [8];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),8,7;
  !a0 v i a1.
      (!i v. holds M v (formsubst i a1) = holds M (termval M v o i) a1)
      ==> holds M v
          (let v' = valmod (a0,V a0) i in
           let z =
               (if ?y. y IN FV (!! a0 a1) /\ a0 IN FVT (v' y)
                then VARIANT (FV (formsubst v' a1))
                else a0) in
           !! z (formsubst (valmod (a0,V z) i) a1)) =
          (!a.
               a IN Dom M
               ==> holds M (valmod (a0,a) (termval M v o i)) a1) [9]
  proof
    let a0 be num;
    let v be num->A;
    let i be num->term;
    let a1 be form;
    assume !i v.
               holds M v (formsubst i a1) =
               holds M (termval M v o i) a1 [10];
    !a.
    (a IN Dom M
    ==> holds M
    (valmod
    ((if ?y. y IN FV (!! a0 a1) /\ a0 IN FVT (valmod (a0,V a0) i y)
      then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
      else a0),
     a)
    v)
    (formsubst
    (valmod
     (a0,
      V
      (if ?y. y IN FV (!! a0 a1) /\ a0 IN FVT (valmod (a0,V a0) i y)
       then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
       else a0))
    i)
    a1)) =
    (a IN Dom M ==> holds M (valmod (a0,a) (termval M v o i)) a1) [11]
    proof
      let a be A;
      a IN Dom M
      ==> holds M
          (valmod
           ((if ?y.
                    y IN FV (!! a0 a1) /\
                    a0 IN FVT (valmod (a0,V a0) i y)
             then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
             else a0),
            a)
          v)
          (formsubst
           (valmod
            (a0,
             V
             (if ?y.
                     y IN FV (!! a0 a1) /\
                     a0 IN FVT (valmod (a0,V a0) i y)
              then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
              else a0))
           i)
          a1) =
          holds M (valmod (a0,a) (termval M v o i)) a1 [12]
      proof
        assume a IN Dom M [13];
        (?y. y IN FV (!! a0 a1) /\ a0 IN FVT (valmod (a0,V a0) i y))
        ==> holds M
            (valmod
             (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)),a)
            v)
            (formsubst
             (valmod
              (a0,V (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))))
             i)
            a1) =
            holds M (valmod (a0,a) (termval M v o i)) a1 [14]
        proof
          assume ?y.
                     y IN FV (!! a0 a1) /\
                     a0 IN FVT (valmod (a0,V a0) i y) [15];
          !x.
              x IN FV a1
              ==> (termval M
                   (valmod
                    (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)),
                     a)
                   v) o
                   valmod
                   (a0,
                    V
                    (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))))
                   i)
                  x =
                  valmod (a0,a) (termval M v o i) x [16]
          proof
            let x be num;
            x IN FV a1
            ==> (termval M
                 (valmod
                  (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)),a)
                 v) o
                 valmod
                 (a0,
                  V (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))))
                 i)
                x =
                valmod (a0,a) (termval M v o i) x [17]
            proof
              assume x IN FV a1 [18];
              ~(x = a0)
              ==> termval M
                  (valmod
                   (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)),a)
                  v)
                  (i x) =
                  termval M v (i x) [19]
              proof
                assume ~(x = a0) [20];
                !y.
                    y IN FVT (i x)
                    ==> valmod
                        (VARIANT
                         (FV (formsubst (valmod (a0,V a0) i) a1)),
                         a)
                        v
                        y =
                        v y [21]
                proof
                  let y be num;
                  y IN FVT (i x)
                  ==> valmod
                      (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)),
                       a)
                      v
                      y =
                      v y [22]
                  proof
                    assume y IN FVT (i x) [23];
                    y =
                    VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
                    ==> a = v y [24]
                    proof
                      assume y =
                             VARIANT
                             (FV (formsubst (valmod (a0,V a0) i) a1)) [25];
                      VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)) =
                      y
                      ==> a = v y [26]
                      proof
                        assume VARIANT
                               (FV (formsubst (valmod (a0,V a0) i) a1)) =
                               y [27];
                        ~(VARIANT
                          (FV (formsubst (valmod (a0,V a0) i) a1)) IN
                          FV (formsubst (valmod (a0,V a0) i) a1)) [28]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [VARIANT_THM]),10,13,15,18,20,23,27;
                        ~(y IN FV (formsubst (valmod (a0,V a0) i) a1)) [29]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "y"),10,13,15,18,20,23,27,28;
                        x = a0 ==> ~(y IN FVT (V a0)) ==> a = v y [30]
                        proof
                          assume x = a0 [31];
                          ~(y = a0) ==> a = v y [32]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),10,13,15,18,20,23,27,31;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY]),10,13,15,18,20,23,27,31,32;
                        ~(y IN FVT (i x)) ==> a = v y [33]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY]),10,13,15,18,20,23,27,20;
                        ~(y IN FVT (if x = a0 then V a0 else i x))
                        ==> a = v y [34]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),10,13,15,18,20,23,27,30,33;
                        ~(y IN FVT (valmod (a0,V a0) i x)) ==> a = v y [35]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),10,13,15,18,20,23,27,34;
                        ~(x IN FV a1 /\
                          y IN FVT (valmod (a0,V a0) i x))
                        ==> a = v y [36]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,13,15,18,20,23,27,35;
                        (!y'.
                             ~(y' IN FV a1 /\
                               y IN FVT (valmod (a0,V a0) i y')))
                        ==> a = v y [37]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "x:num")))),10,13,15,18,20,23,27,36;
                        ~(?y'.
                              y' IN FV a1 /\
                              y IN FVT (valmod (a0,V a0) i y'))
                        ==> a = v y [38]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),10,13,15,18,20,23,27,37;
                        ~(y IN
                          {x | ?y.
                                   y IN FV a1 /\
                                   x IN FVT (valmod (a0,V a0) i y)})
                        ==> a = v y [39]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),10,13,15,18,20,23,27,38;
                        ~(y IN FV (formsubst (valmod (a0,V a0) i) a1))
                        ==> a = v y [40]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FV]),10,13,15,18,20,23,27,39;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(y IN FV(formsubst (valmod (a0,V a0) i) a1))")
  MP_TAC),10,13,15,18,20,23,27,29,40;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) ASSUME_TAC SYM)),10,13,15,18,20,23,25,26;
                    ~(y =
                      VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)))
                    ==> v y = v y [41]
                    proof
                      assume ~(y =
                               VARIANT
                               (FV (formsubst (valmod (a0,V a0) i) a1))) [42];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),10,13,15,18,20,23,42;
                    (if y =
                        VARIANT
                        (FV (formsubst (valmod (a0,V a0) i) a1))
                     then a
                     else v y) =
                    v y [43]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),10,13,15,18,20,23,24,41;
                    (\y.
                         if y =
                            VARIANT
                            (FV (formsubst (valmod (a0,V a0) i) a1))
                         then a
                         else v y)
                    y =
                    v y [44]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),10,13,15,18,20,23,43;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [valmod]),10,13,15,18,20,23,44;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),10,13,15,18,20,22;
                !x'.
                    x' IN FVT (i x)
                    ==> valmod
                        (VARIANT
                         (FV (formsubst (valmod (a0,V a0) i) a1)),
                         a)
                        v
                        x' =
                        v x' [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),10,13,15,18,20,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TERMVAL_VALUATION),10,13,15,18,20,45;
              termval M
              (\y.
                   if y =
                      VARIANT
                      (FV
                      (formsubst (\y. if y = a0 then V a0 else i y) a1))
                   then a
                   else v y)
              (if x = a0
               then V
                    (VARIANT
                    (FV
                    (formsubst (\y. if y = a0 then V a0 else i y) a1)))
               else i x) =
              (if x = a0 then a else termval M v (i x)) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_
  (then_ (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))
     (REWRITE_TAC [GSYM valmod])) [REWRITE_TAC [termval; valmod]; ALL_TAC]),10,13,15,18,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; valmod]),10,13,15,18,46;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),10,13,15,17;
          holds M
          (termval M
           (valmod (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1)),a)
           v) o
           valmod
           (a0,V (VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))))
           i)
          a1 =
          holds M (valmod (a0,a) (termval M v o i)) a1 [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),10,13,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [VALMOD_VALMOD]),10,13,15,47;
        ~(?y. y IN FV (!! a0 a1) /\ a0 IN FVT (valmod (a0,V a0) i y))
        ==> holds M (valmod (a0,a) v)
            (formsubst (valmod (a0,V a0) i) a1) =
            holds M (valmod (a0,a) (termval M v o i)) a1 [48]
        proof
          assume ~(?y.
                       y IN FV (!! a0 a1) /\
                       a0 IN FVT (valmod (a0,V a0) i y)) [49];
          !x.
              x IN FV a1
              ==> (termval M (valmod (a0,a) v) o valmod (a0,V a0) i) x =
                  valmod (a0,a) (termval M v o i) x [50]
          proof
            let x be num;
            x IN FV a1
            ==> (termval M (valmod (a0,a) v) o valmod (a0,V a0) i) x =
                valmod (a0,a) (termval M v o i) x [51]
            proof
              assume x IN FV a1 [52];
              ~(x = a0)
              ==> termval M (valmod (a0,a) v) (i x) = termval M v (i x) [53]
              proof
                assume ~(x = a0) [54];
                !y. y IN FVT (i x) ==> valmod (a0,a) v y = v y [55]
                proof
                  let y be num;
                  y IN FVT (i x) ==> valmod (a0,a) v y = v y [56]
                  proof
                    assume y IN FVT (i x) [57];
                    y = a0 ==> a = v y [58]
                    proof
                      assume y = a0 [59];
                      x = a0 ==> ~(a0 IN FVT (V a0)) ==> a = v a0 [60]
                      proof
                        assume x = a0 [61];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY]),10,13,49,52,54,57,59,61;
                      ~(a0 IN FVT (i x)) ==> a = v a0 [62]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),10,13,49,52,54,57,59,54;
                      ~(a0 IN FVT (if x = a0 then V a0 else i x))
                      ==> a = v a0 [63]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),10,13,49,52,54,57,59,60,62;
                      ~(a0 IN FVT (valmod (a0,V a0) i x)) ==> a = v a0 [64]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),10,13,49,52,54,57,59,63;
                      ~(x IN FV (!! a0 a1) /\
                        a0 IN FVT (valmod (a0,V a0) i x))
                      ==> a = v y [65]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FV; IN_DELETE]),10,13,49,52,54,57,59,64;
                      (!y.
                           ~(y IN FV (!! a0 a1) /\
                             a0 IN FVT (valmod (a0,V a0) i y)))
                      ==> a = v y [66]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "x:num")))),10,13,49,52,54,57,59,65;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EXISTS_THM]))),10,13,49,52,54,57,59,66;
                    ~(y = a0) ==> v y = v y [67]
                    proof
                      assume ~(y = a0) [68];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),10,13,49,52,54,57,68;
                    (if y = a0 then a else v y) = v y [69]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),10,13,49,52,54,57,58,67;
                    (\y. if y = a0 then a else v y) y = v y [70]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),10,13,49,52,54,57,69;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [valmod]),10,13,49,52,54,57,70;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),10,13,49,52,54,56;
                !x'. x' IN FVT (i x) ==> valmod (a0,a) v x' = v x' [71]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),10,13,49,52,54,55;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TERMVAL_VALUATION),10,13,49,52,54,71;
              termval M (\y. if y = a0 then a else v y)
              (if x = a0 then V a0 else i x) =
              (if x = a0 then a else termval M v (i x)) [72]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_
  (then_ (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))
     (REWRITE_TAC [GSYM valmod])) [REWRITE_TAC [termval; valmod]; ALL_TAC]),10,13,49,52,53;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; valmod]),10,13,49,52,72;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),10,13,49,51;
          holds M (termval M (valmod (a0,a) v) o valmod (a0,V a0) i) a1 =
          holds M (valmod (a0,a) (termval M v o i)) a1 [73]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),10,13,49,50;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [VALMOD_VALMOD]),10,13,49,73;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),10,13,14,48;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> (a ==> b <=> a ==> c)"))),10,12;
    (\a.
    a IN Dom M
    ==> holds M
    (valmod
    ((if ?y. y IN FV (!! a0 a1) /\ a0 IN FVT (valmod (a0,V a0) i y)
      then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
      else a0),
     a)
    v)
    (formsubst
    (valmod
     (a0,
      V
      (if ?y. y IN FV (!! a0 a1) /\ a0 IN FVT (valmod (a0,V a0) i y)
       then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
       else a0))
    i)
    a1)) =
    (\a. a IN Dom M ==> holds M (valmod (a0,a) (termval M v o i)) a1) [74]
      by MIZ3_HOL_BRANCHES [""] 1 (ABS_TAC),10,11;
    (!a.
    a IN Dom M
    ==> holds M
    (valmod
    ((if ?y. y IN FV (!! a0 a1) /\ a0 IN FVT (valmod (a0,V a0) i y)
      then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
      else a0),
     a)
    v)
    (formsubst
    (valmod
     (a0,
      V
      (if ?y. y IN FV (!! a0 a1) /\ a0 IN FVT (valmod (a0,V a0) i y)
       then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
       else a0))
    i)
    a1)) =
    (!a. a IN Dom M ==> holds M (valmod (a0,a) (termval M v o i)) a1) [75]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),10,74;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF; HOLDS]),10,75;
  (!a0 a1 i v.
       Pred M a0 (MAP (termval M v) (MAP (termsubst i) a1)) =
       Pred M a0 (MAP (termval M (termval M v o i)) a1)) /\
  (!a0 a1.
       (!i v.
            holds M v (formsubst i a0) = holds M (termval M v o i) a0) /\
       (!i v.
            holds M v (formsubst i a1) = holds M (termval M v o i) a1)
       ==> (!i v.
                (holds M v (formsubst i a0)
                 ==> holds M v (formsubst i a1)) =
                (holds M (termval M v o i) a0
                 ==> holds M (termval M v o i) a1))) /\
  (!a0 a1.
       (!i v.
            holds M v (formsubst i a1) = holds M (termval M v o i) a1)
       ==> (!i v.
                holds M v
                (let v' = valmod (a0,V a0) i in
                 let z =
                     (if ?y. y IN FV (!! a0 a1) /\ a0 IN FVT (v' y)
                      then VARIANT (FV (formsubst v' a1))
                      else a0) in
                 !! z (formsubst (valmod (a0,V z) i) a1)) =
                (!a.
                     a IN Dom M
                     ==> holds M (valmod (a0,a) (termval M v o i)) a1))) [76]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,6,9;
  (!i v.
       holds M v (formsubst i False) = holds M (termval M v o i) False) /\
  (!a0 a1 i v.
       holds M v (formsubst i (Atom a0 a1)) =
       holds M (termval M v o i) (Atom a0 a1)) /\
  (!a0 a1.
       (!i v.
            holds M v (formsubst i a0) = holds M (termval M v o i) a0) /\
       (!i v.
            holds M v (formsubst i a1) = holds M (termval M v o i) a1)
       ==> (!i v.
                holds M v (formsubst i (a0 --> a1)) =
                holds M (termval M v o i) (a0 --> a1))) /\
  (!a0 a1.
       (!i v.
            holds M v (formsubst i a1) = holds M (termval M v o i) a1)
       ==> (!i v.
                holds M v (formsubst i (!! a0 a1)) =
                holds M (termval M v o i) (!! a0 a1))) [77]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [formsubst; holds]),76;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),77;
|miz}));;

let HOLDS_FORMSUBST1 = Miz3_inline.prove
 (`!x t p v. holds M (v:num->A) (formsubst (valmod (x,t) V) p) <=>
             holds M (valmod (x,termval M v t) v) p`,
  ("@binding:Logic/fol.ml:720:4:HOLDS_FORMSUBST1:0", {miz|parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
!x t p v.
    holds M v (formsubst (valmod (x,t) V) p) =
    holds M (valmod (x,termval M v t) v) p [1]
proof
  !x t v p.
      holds M v (formsubst (valmod (x,t) V) p) =
      holds M (valmod (x,termval M v t) v) p [2]
  proof
    let x be num;
    let t be term;
    let v be num->A;
    let p be form;
    !y.
    y IN FV p
    ==> (termval M v o valmod (x,t) V) y = valmod (x,termval M v t) v y [3]
    proof
      let y be num;
      y IN FV p
      ==> (termval M v o valmod (x,t) V) y =
          valmod (x,termval M v t) v y [4]
      proof
        assume y IN FV p [5];
        y = x ==> termval M v t = (if T then termval M v t else v y) [6]
        proof
          assume y = x [7];
        qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [termval]),5,7;
        ~(y = x)
        ==> termval M v (V y) = (if F then termval M v t else v y) [8]
        proof
          assume ~(y = x) [9];
        qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [termval]),5,9;
        termval M v (if y = x then t else V y) =
        (if y = x then termval M v t else v y) [10]
          by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),5,6,8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [valmod; o_THM]),5,10;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),4;
    !x'.
    x' IN FV p
    ==> (termval M v o valmod (x,t) V) x' = valmod (x,termval M v t) v x' [11]
      by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "y:num")),3;
    holds M (termval M v o valmod (x,t) V) p =
    holds M (valmod (x,termval M v t) v) p [12]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC HOLDS_VALUATION),11;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HOLDS_FORMSUBST]),12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let HOLDS_RENAME = Miz3_inline.prove
 (`!x y p v. holds M (v:num->A) (formsubst (valmod (x,V y) V) p) <=>
             holds M (valmod (x,v(y)) v) p`,
  ("@binding:Logic/fol.ml:729:4:HOLDS_RENAME:0", {miz|parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
forall x y p v.
    holds M v (formsubst (valmod (x,V y) V) p) <=>
    holds M (valmod (x,v y) v) p
proof
  let x y be num;
  let p be form;
  let v be num->A;
  forall x'.
      x' IN FV p
      ==> valmod (x,termval M v (V y)) v x' = valmod (x,v y) v x' [sufficient2] by REWRITE_TAC [termval];
  holds M (valmod (x,termval M v (V y)) v) p <=>
  holds M (valmod (x,v y) v) p [sufficient] by MATCH_MP_TAC HOLDS_VALUATION, sufficient2;
qed by REWRITE_TAC [HOLDS_FORMSUBST1], sufficient;
|miz}));;

let HOLDS_ALPHA_FORALL = Miz3_inline.prove
 (`!x y p v. ~(y IN FV(!!x p))
             ==> (holds M v (!!y (formsubst (valmod (x,V y) V) p)) <=>
                  holds M (v:num->A) (!!x p))`,
  ("@binding:Logic/fol.ml:735:4:HOLDS_ALPHA_FORALL:0", {miz|parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
!x y p v.
    ~(y IN FV (!! x p))
    ==> holds M v (!! y (formsubst (valmod (x,V y) V) p)) =
        holds M v (!! x p) [1]
proof
  !y x v p.
      ~(y IN FV p /\ ~(y = x))
      ==> holds M v (!! y (formsubst (valmod (x,V y) V) p)) =
          holds M v (!! x p) [2]
  proof
    let y x be num;
    let v be num->A;
    let p be form;
    assume ~(y IN FV p /\ ~(y = x)) [3];
    !a.
    (a IN Dom M
    ==> holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) p) =
    (a IN Dom M ==> holds M (valmod (x,a) v) p) [4]
    proof
      let a be A;
      !x'.
          x' IN FV p
          ==> (termval M (valmod (y,a) v) o valmod (x,V y) V) x' =
              valmod (x,a) v x' [5]
      proof
        let x' be num;
        x' = x
        ==> x' IN FV p
        ==> termval M (\y'. if y' = y then a else v y') (V y) =
            (if T then a else v x') [6]
        proof
          assume x' = x [7];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [valmod; termval]),3,7;
        ~(x' = x)
        ==> x' IN FV p
        ==> termval M (\y'. if y' = y then a else v y') (V x') =
            (if F then a else v x') [8]
        proof
          assume ~(x' = x) [9];
          x' = y ==> x' IN FV p ==> a = v x' [10]
          proof
            assume x' = y [11];
          qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),3,9,11;
          ~(x' = y) ==> x' IN FV p ==> v x' = v x' [12]
          proof
            assume ~(x' = y) [13];
          qed by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC []),3,9,13;
          x' IN FV p ==> (if x' = y then a else v x') = v x' [14]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,9,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [valmod; termval]),3,9,14;
        x' IN FV p
        ==> termval M (\y'. if y' = y then a else v y')
            (if x' = x then V y else V x') =
            (if x' = x then a else v x') [15]
          by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,6,8;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [valmod; termval; o_THM]),3,15;
      holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) p =
      holds M (valmod (x,a) v) p [16]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC HOLDS_VALUATION),3,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,16;
    (\a.
    a IN Dom M ==> holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) p) =
    (\a. a IN Dom M ==> holds M (valmod (x,a) v) p) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (ABS_TAC),3,4;
    (!a.
    a IN Dom M ==> holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) p) =
    (!a. a IN Dom M ==> holds M (valmod (x,a) v) p) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,17;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [HOLDS; HOLDS_FORMSUBST]),3,18;
  !x y p v.
      ~(y IN FV p /\ ~(y = x))
      ==> holds M v (!! y (formsubst (valmod (x,V y) V) p)) =
          holds M v (!! x p) [19]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FV; IN_DELETE]),19;
|miz}));;

let HOLDS_ALPHA_EXISTS = Miz3_inline.prove
 (`!x y p v. ~(y IN FV(??x p))
              ==> (holds M v (??y (formsubst (valmod (x,V y) V) p)) <=>
                   holds M (v:num->A) (??x p))`,
  ("@binding:Logic/fol.ml:747:4:HOLDS_ALPHA_EXISTS:0", {miz|parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
!x y p v.
    ~(y IN FV (?? x p))
    ==> holds M v (?? y (formsubst (valmod (x,V y) V) p)) =
        holds M v (?? x p) [1]
proof
  !y x v p.
      ~(y IN FV p /\ ~(y = x))
      ==> holds M v
          (!! y (formsubst (valmod (x,V y) V) p --> False) --> False) =
          holds M v (!! x (p --> False) --> False) [2]
  proof
    let y x be num;
    let v be num->A;
    let p be form;
    assume ~(y IN FV p /\ ~(y = x)) [3];
    !a.
    (a IN Dom M
    ==> ~holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) p) =
    (a IN Dom M ==> ~holds M (valmod (x,a) v) p) [4]
    proof
      let a be A;
      !x'.
          x' IN FV p
          ==> (termval M (valmod (y,a) v) o valmod (x,V y) V) x' =
              valmod (x,a) v x' [5]
      proof
        let x' be num;
        x' = x
        ==> x' IN FV p
        ==> termval M (\y'. if y' = y then a else v y') (V y) =
            (if T then a else v x') [6]
        proof
          assume x' = x [7];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [valmod; termval]),3,7;
        ~(x' = x)
        ==> x' IN FV p
        ==> termval M (\y'. if y' = y then a else v y') (V x') =
            (if F then a else v x') [8]
        proof
          assume ~(x' = x) [9];
          x' = y ==> x' IN FV p ==> a = v x' [10]
          proof
            assume x' = y [11];
          qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),3,9,11;
          ~(x' = y) ==> x' IN FV p ==> v x' = v x' [12]
          proof
            assume ~(x' = y) [13];
          qed by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC []),3,9,13;
          x' IN FV p ==> (if x' = y then a else v x') = v x' [14]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,9,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [valmod; termval]),3,9,14;
        x' IN FV p
        ==> termval M (\y'. if y' = y then a else v y')
            (if x' = x then V y else V x') =
            (if x' = x then a else v x') [15]
          by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,6,8;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [valmod; termval; o_THM]),3,15;
      holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) p =
      holds M (valmod (x,a) v) p [16]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC HOLDS_VALUATION),3,5;
      ~holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) p =
      ~holds M (valmod (x,a) v) p [17]
        by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,17;
    (\a.
    a IN Dom M
    ==> ~holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) p) =
    (\a. a IN Dom M ==> ~holds M (valmod (x,a) v) p) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (ABS_TAC),3,4;
    (!a.
    a IN Dom M
    ==> ~holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) p) =
    (!a. a IN Dom M ==> ~holds M (valmod (x,a) v) p) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,18;
    ~(!a.
    a IN Dom M
    ==> ~holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) p) =
    ~(!a. a IN Dom M ==> ~holds M (valmod (x,a) v) p) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,19;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [HOLDS; HOLDS_FORMSUBST]),3,20;
  !x y p v.
      ~(y IN FV p /\ ~(y = x))
      ==> holds M v
          (!! y (formsubst (valmod (x,V y) V) p --> False) --> False) =
          holds M v (!! x (p --> False) --> False) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FV; Exists_DEF; Not_DEF; IN_DELETE; UNION_EMPTY]),21;
|miz}));;

let FORMSUBST_RENAME = Miz3_inline.prove
 (`!p x y. FV(formsubst (valmod (x,V y) V) p) DELETE y =
           (FV(p) DELETE x) DELETE y`,
  ("@binding:Logic/fol.ml:759:4:FORMSUBST_RENAME:0", {miz|forall p x y.
    FV (formsubst (valmod (x,V y) V) p) DELETE y =
    FV p DELETE x DELETE y
proof
  let p be form;
  let x y be num;
  forall x'.
      (exists y'. y' IN FV p /\ x' IN FVT (valmod (x,V y) V y')) /\
      ~(x' = y) <=>
      (x' IN FV p /\ ~(x' = x)) /\ ~(x' = y) [sufficient2]
  proof
    let x' be num;
    (exists y'.
         (y' = x ==> y' IN FV p /\ x' IN FVT (V y)) /\
         (~(y' = x) ==> y' IN FV p /\ x' IN FVT (V y'))) /\
    ~(x' = y) <=>
    (x' IN FV p /\ ~(x' = x)) /\ ~(x' = y) [sufficient4] by (REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC []);
    (exists y'. y' IN FV p /\ x' IN FVT (if y' = x then V y else V y')) /\
    ~(x' = y) <=>
    (x' IN FV p /\ ~(x' = x)) /\ ~(x' = y) [sufficient3] by CONV_TAC (ONCE_DEPTH_CONV COND_ELIM_CONV), sufficient4;
  qed by REWRITE_TAC [valmod], sufficient3;
  {x' | exists y'. y' IN FV p /\ x' IN FVT (valmod (x,V y) V y')} DELETE
  y =
  FV p DELETE x DELETE y [sufficient] by REWRITE_TAC [EXTENSION; IN_DELETE; IN_ELIM_THM], sufficient2;
qed by REWRITE_TAC [FORMSUBST_FV], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Analogous theorems for the logical language.                              *)
(* ------------------------------------------------------------------------- *)

let TERMSUBST_FUNCTIONS_TERM = Miz3_inline.prove
 (`!t i. functions_term(termsubst i t) =
         functions_term t UNION
         {x | ?y. y IN FVT(t) /\ x IN functions_term(i y)}`,
  ("@binding:Logic/fol.ml:772:4:TERMSUBST_FUNCTIONS_TERM:0", {miz|forall t i.
    functions_term (termsubst i t) =
    functions_term t UNION
    {x | exists y. y IN FVT t /\ x IN functions_term (i y)}
proof
  (forall (v :num) i.
       functions_term (i (v :num)) =
       {} UNION
       {x | exists y. y IN {(v :num)} /\ x IN functions_term (i y)}) /\
  (forall s l.
       ALL
       (\t.
            forall i.
                functions_term (termsubst i t) =
                functions_term t UNION
                {x | exists y. y IN FVT t /\ x IN functions_term (i y)})
       l
       ==> (forall i.
                (s,LENGTH (MAP (termsubst i) l)) INSERT
                LIST_UNION (MAP functions_term (MAP (termsubst i) l)) =
                (s,LENGTH l) INSERT LIST_UNION (MAP functions_term l) UNION
                {x | exists y.
                         y IN LIST_UNION (MAP FVT l) /\
                         x IN functions_term (i y)})) [sufficient2]
  proof
    thus forall (v :num) i.
        functions_term (i (v :num)) =
        {} UNION
        {x | exists y. y IN {(v :num)} /\ x IN functions_term (i y)} by (REWRITE_TAC [IN_INSERT; IN_UNION; IN_ELIM_THM; NOT_IN_EMPTY; EXTENSION] THEN MESON_TAC []);
    thus forall s l.
        ALL
        (\t.
             forall i.
                 functions_term (termsubst i t) =
                 functions_term t UNION
                 {x | exists y. y IN FVT t /\ x IN functions_term (i y)})
        l
        ==> (forall i.
                 (s,LENGTH (MAP (termsubst i) l)) INSERT
                 LIST_UNION (MAP functions_term (MAP (termsubst i) l)) =
                 (s,LENGTH l) INSERT LIST_UNION (MAP functions_term l) UNION
                 {x | exists y.
                          y IN LIST_UNION (MAP FVT l) /\
                          x IN functions_term (i y)})
    proof
      let s be num;
      forall l.
          ALL
          (\t.
               forall i.
                   functions_term (termsubst i t) =
                   functions_term t UNION
                   {x | exists y. y IN FVT t /\ x IN functions_term (i y)})
          l
          ==> (forall i.
                   LIST_UNION (MAP functions_term (MAP (termsubst i) l)) =
                   LIST_UNION (MAP functions_term l) UNION
                   {x | exists y.
                            y IN LIST_UNION (MAP FVT l) /\
                            x IN functions_term (i y)}) [fact]
      proof
        ALL
        (\t.
             forall i.
                 functions_term (termsubst i t) =
                 functions_term t UNION
                 {x | exists y. y IN FVT t /\ x IN functions_term (i y)})
        []
        ==> (forall i.
                 LIST_UNION (MAP functions_term (MAP (termsubst i) [])) =
                 LIST_UNION (MAP functions_term []) UNION
                 {x | exists y.
                          y IN LIST_UNION (MAP FVT []) /\
                          x IN functions_term (i y)}) [base] by REWRITE_TAC [MAP; LIST_UNION; EXTENSION; NOT_IN_EMPTY; IN_INSERT; SUBSET; IN_ELIM_THM; IN_UNION];
        now [step]
          let h be term;
          let t be (term)list;
          assume ALL
          (\t.
               forall i.
                   functions_term (termsubst i t) =
                   functions_term t UNION
                   {x | exists y. y IN FVT t /\ x IN functions_term (i y)})
          t
          ==> (forall i.
                   LIST_UNION (MAP functions_term (MAP (termsubst i) t)) =
                   LIST_UNION (MAP functions_term t) UNION
                   {x | exists y.
                            y IN LIST_UNION (MAP FVT t) /\
                            x IN functions_term (i y)}) [hyp];
          thus ALL
          (\t.
               forall i.
                   functions_term (termsubst i t) =
                   functions_term t UNION
                   {x | exists y. y IN FVT t /\ x IN functions_term (i y)})
          (CONS h t)
          ==> (forall i.
                   LIST_UNION (MAP functions_term (MAP (termsubst i) (CONS h t))) =
                   LIST_UNION (MAP functions_term (CONS h t)) UNION
                   {x | exists y.
                            y IN LIST_UNION (MAP FVT (CONS h t)) /\
                            x IN functions_term (i y)})
          proof
            (forall i.
                 functions_term (termsubst i h) =
                 functions_term h UNION
                 {x | exists y. y IN FVT h /\ x IN functions_term (i y)}) /\
            ALL
            (\t.
                 forall i.
                     functions_term (termsubst i t) =
                     functions_term t UNION
                     {x | exists y. y IN FVT t /\ x IN functions_term (i y)})
            t
            ==> (forall i.
                     functions_term (termsubst i h) UNION
                     LIST_UNION (MAP functions_term (MAP (termsubst i) t)) =
                     (functions_term h UNION LIST_UNION (MAP functions_term t)) UNION
                     {x | exists y.
                              y IN FVT h UNION LIST_UNION (MAP FVT t) /\
                              x IN functions_term (i y)}) [sufficient4]
            proof
              assume (forall i.
                   functions_term (termsubst i h) =
                   functions_term h UNION
                   {x | exists y. y IN FVT h /\ x IN functions_term (i y)}) /\
              ALL
              (\t.
                   forall i.
                       functions_term (termsubst i t) =
                       functions_term t UNION
                       {x | exists y. y IN FVT t /\ x IN functions_term (i y)})
              t [hyp2];
              let i be num->term;
              forall i.
                  LIST_UNION (MAP functions_term (MAP (termsubst i) t)) =
                  LIST_UNION (MAP functions_term t) UNION
                  {x | exists y.
                           y IN LIST_UNION (MAP FVT t) /\ x IN functions_term (i y)} [sufficient8] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp, hyp2;
              LIST_UNION (MAP functions_term (MAP (termsubst i) t)) =
              LIST_UNION (MAP functions_term t) UNION
              {x | exists y. y IN LIST_UNION (MAP FVT t) /\ x IN functions_term (i y)} [sufficient7] by SPEC_TAC (`i:num->term`, `i:num->term`), hyp, hyp2, sufficient8;
              functions_term (termsubst i h) =
              functions_term h UNION
              {x | exists y. y IN FVT h /\ x IN functions_term (i y)} /\
              LIST_UNION (MAP functions_term (MAP (termsubst i) t)) =
              LIST_UNION (MAP functions_term t) UNION
              {x | exists y. y IN LIST_UNION (MAP FVT t) /\ x IN functions_term (i y)} [sufficient6] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient7;
              functions_term (termsubst i h) UNION
              LIST_UNION (MAP functions_term (MAP (termsubst i) t)) =
              (functions_term h UNION LIST_UNION (MAP functions_term t)) UNION
              {x | exists y. y IN FVT h /\ x IN functions_term (i y)} UNION
              {x | exists y. y IN LIST_UNION (MAP FVT t) /\ x IN functions_term (i y)} [sufficient5] by exec_tactic "let lemma2 =\n  prove\n    ((parse_term\n        \"(s = a UNION c) /\\\\ (t = b UNION d)\\n     ==> (s UNION t = (a UNION b) UNION (c UNION d))\"),\n      (SET_TAC [])) in\nMATCH_MP_TAC lemma2", hyp, hyp2, sufficient6;
            qed by exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"{x | ?y. y IN (s UNION t) /\\\\ P x y} =\\n     {x | ?y. y IN s /\\\\ P x y} UNION {x | ?y. y IN t /\\\\ P x y}\"),\n      (then_ (REWRITE_TAC [EXTENSION; IN_UNION; IN_ELIM_THM]) (MESON_TAC []))) in\nREWRITE_TAC [lemma1; LENGTH; LENGTH_MAP]", hyp, hyp2, sufficient5;
            ALL
            (\t.
                 forall i.
                     functions_term (termsubst i t) =
                     functions_term t UNION
                     {x | exists y. y IN FVT t /\ x IN functions_term (i y)})
            (CONS h t)
            ==> (forall i.
                     functions_term (termsubst i h) UNION
                     LIST_UNION (MAP functions_term (MAP (termsubst i) t)) =
                     (functions_term h UNION LIST_UNION (MAP functions_term t)) UNION
                     {x | exists y.
                              y IN FVT h UNION LIST_UNION (MAP FVT t) /\
                              x IN functions_term (i y)}) [sufficient3] by REWRITE_TAC [ALL], sufficient4;
          qed by REWRITE_TAC [MAP; LIST_UNION], sufficient3;
        end;
      qed by LIST_INDUCT_TAC, base, step;
      let l be (term)list;
    qed by (DISCH_THEN (ANTE_RES_THEN (fun th -> REWRITE_TAC [th])) THEN REWRITE_TAC [EXTENSION; IN_INSERT; IN_UNION; LENGTH_MAP; DISJ_ACI]), fact;
  end;
  (forall v i.
       functions_term (termsubst i (V v)) =
       functions_term (V v) UNION
       {x | exists y. y IN FVT (V v) /\ x IN functions_term (i y)}) /\
  (forall s l.
       ALL
       (\t.
            forall i.
                functions_term (termsubst i t) =
                functions_term t UNION
                {x | exists y. y IN FVT t /\ x IN functions_term (i y)})
       l
       ==> (forall i.
                functions_term (termsubst i (Fn s l)) =
                functions_term (Fn s l) UNION
                {x | exists y.
                         y IN FVT (Fn s l) /\ x IN functions_term (i y)})) [sufficient] by REWRITE_TAC [functions_term; termsubst; FVT], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let FORMSUBST_FUNCTIONS_FORM = Miz3_inline.prove
 (`!p i. functions_form(formsubst i p) =
         functions_form p UNION
         {x | ?y. y IN FV(p) /\ x IN functions_term(i y)}`,
  ("@binding:Logic/fol.ml:813:4:FORMSUBST_FUNCTIONS_FORM:0", {miz|!p i.
    functions_form (formsubst i p) =
    functions_form p UNION
    {x | ?y. y IN FV p /\ x IN functions_term (i y)} [1]
proof
  !i.
      {} =
      {} UNION
      {x | ?y. y IN ({} :num->bool) /\ x IN functions_term (i y)} [2]
  proof
    let i be num->term;
  qed by REWRITE_TAC [EXTENSION; IN_UNION; NOT_IN_EMPTY; IN_ELIM_THM];
  !i.
      LIST_UNION (MAP functions_term (MAP (termsubst i) [])) =
      LIST_UNION (MAP functions_term []) UNION
      {x | ?y.
               y IN LIST_UNION (MAP FVT []) /\
               x IN functions_term (i y)} [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MAP; LIST_UNION]),2;
  !h t.
      (!i.
           LIST_UNION (MAP functions_term (MAP (termsubst i) t)) =
           LIST_UNION (MAP functions_term t) UNION
           {x | ?y.
                    y IN LIST_UNION (MAP FVT t) /\
                    x IN functions_term (i y)})
      ==> (!i.
               LIST_UNION
               (MAP functions_term (MAP (termsubst i) (CONS h t))) =
               LIST_UNION (MAP functions_term (CONS h t)) UNION
               {x | ?y.
                        y IN LIST_UNION (MAP FVT (CONS h t)) /\
                        x IN functions_term (i y)}) [4]
  proof
    let h be term;
    let t be (term)list;
    assume !i.
               LIST_UNION (MAP functions_term (MAP (termsubst i) t)) =
               LIST_UNION (MAP functions_term t) UNION
               {x | ?y.
                        y IN LIST_UNION (MAP FVT t) /\
                        x IN functions_term (i y)} [5];
    !i.
    functions_term (termsubst i h) UNION
    LIST_UNION (MAP functions_term (MAP (termsubst i) t)) =
    (functions_term h UNION LIST_UNION (MAP functions_term t)) UNION
    {x | ?y.
       y IN FVT h UNION LIST_UNION (MAP FVT t) /\
       x IN functions_term (i y)} [6]
    proof
      let i be num->term;
      functions_term (termsubst i h) =
      functions_term h UNION
      {x | ?y. y IN FVT h /\ x IN functions_term (i y)} [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [TERMSUBST_FUNCTIONS_TERM]),5;
      LIST_UNION (MAP functions_term (MAP (termsubst i) t)) =
      LIST_UNION (MAP functions_term t) UNION
      {x | ?y. y IN LIST_UNION (MAP FVT t) /\ x IN functions_term (i y)} [8]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [TERMSUBST_FUNCTIONS_TERM]),5;
      functions_term (termsubst i h) UNION
      LIST_UNION (MAP functions_term (MAP (termsubst i) t)) =
      (functions_term h UNION
       {x | ?y. y IN FVT h /\ x IN functions_term (i y)}) UNION
      LIST_UNION (MAP functions_term t) UNION
      {x | ?y. y IN LIST_UNION (MAP FVT t) /\ x IN functions_term (i y)} [9]
        by MIZ3_HOL_BRANCHES [""] 2 (BINOP_TAC),5,7,8;
      functions_term (termsubst i h) UNION
      LIST_UNION (MAP functions_term (MAP (termsubst i) t)) =
      (functions_term h UNION LIST_UNION (MAP functions_term t)) UNION
      {x | ?y. y IN FVT h /\ x IN functions_term (i y)} UNION
      {x | ?y. y IN LIST_UNION (MAP FVT t) /\ x IN functions_term (i y)} [10]
        by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma2 =\n  prove\n    ((parse_term\n        \"(a UNION b) UNION (c UNION d) = (a UNION c) UNION (b UNION d)\"),\n      (REWRITE_TAC [EXTENSION; IN_UNION; DISJ_ACI])) in\nONCE_REWRITE_TAC [lemma2]"),5,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"{x | ?y. y IN (s UNION t) /\\\\ P x y} =\\n     {x | ?y. y IN s /\\\\ P x y} UNION {x | ?y. y IN t /\\\\ P x y}\"),\n      (then_ (REWRITE_TAC [EXTENSION; IN_UNION; IN_ELIM_THM]) (MESON_TAC []))) in\nREWRITE_TAC [lemma1]"),5,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; LIST_UNION]),5,6;
  !a1 i.
      LIST_UNION (MAP functions_term (MAP (termsubst i) a1)) =
      LIST_UNION (MAP functions_term a1) UNION
      {x | ?y.
               y IN LIST_UNION (MAP FVT a1) /\
               x IN functions_term (i y)} [11]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
  !a0 a1 i.
      (!i.
           functions_form (formsubst i a1) =
           functions_form a1 UNION
           {x | ?y. y IN FV a1 /\ x IN functions_term (i y)})
      ==> (!i.
               functions_form (formsubst i a0) =
               functions_form a0 UNION
               {x | ?y. y IN FV a0 /\ x IN functions_term (i y)})
      ==> functions_form (formsubst i a0) UNION
          functions_form (formsubst i a1) =
          (functions_form a0 UNION functions_form a1) UNION
          {x | ?y. y IN FV a0 /\ x IN functions_term (i y)} UNION
          {x | ?y. y IN FV a1 /\ x IN functions_term (i y)} [12]
  proof
    let a0 a1 be form;
    let i be num->term;
    assume !i.
               functions_form (formsubst i a1) =
               functions_form a1 UNION
               {x | ?y. y IN FV a1 /\ x IN functions_term (i y)} [13];
    assume !i.
               functions_form (formsubst i a0) =
               functions_form a0 UNION
               {x | ?y. y IN FV a0 /\ x IN functions_term (i y)} [14];
    functions_form (formsubst i a0) UNION functions_form (formsubst i a1) =
    (functions_form a0 UNION {x | ?y. y IN FV a0 /\ x IN functions_term (i y)}) UNION
    functions_form a1 UNION
    {x | ?y. y IN FV a1 /\ x IN functions_term (i y)} [15]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),14,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma2 =\n  prove\n    ((parse_term\n        \"(a UNION b) UNION (c UNION d) = (a UNION c) UNION (b UNION d)\"),\n      (REWRITE_TAC [EXTENSION; IN_UNION; DISJ_ACI])) in\nONCE_REWRITE_TAC [lemma2]"),14,13,15;
  !a0 a1.
      (!i.
           functions_form (formsubst i a0) =
           functions_form a0 UNION
           {x | ?y. y IN FV a0 /\ x IN functions_term (i y)}) /\
      (!i.
           functions_form (formsubst i a1) =
           functions_form a1 UNION
           {x | ?y. y IN FV a1 /\ x IN functions_term (i y)})
      ==> (!i.
               functions_form (formsubst i a0) UNION
               functions_form (formsubst i a1) =
               (functions_form a0 UNION functions_form a1) UNION
               {x | ?y. y IN FV a0 /\ x IN functions_term (i y)} UNION
               {x | ?y. y IN FV a1 /\ x IN functions_term (i y)}) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),12;
  !a0 a1.
      (!i.
           functions_form (formsubst i a0) =
           functions_form a0 UNION
           {x | ?y. y IN FV a0 /\ x IN functions_term (i y)}) /\
      (!i.
           functions_form (formsubst i a1) =
           functions_form a1 UNION
           {x | ?y. y IN FV a1 /\ x IN functions_term (i y)})
      ==> (!i.
               functions_form (formsubst i a0) UNION
               functions_form (formsubst i a1) =
               (functions_form a0 UNION functions_form a1) UNION
               {x | ?y.
                        y IN FV a0 UNION FV a1 /\
                        x IN functions_term (i y)}) [17]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"{x | ?y. y IN (s UNION t) /\\\\ P x y} =\\n     {x | ?y. y IN s /\\\\ P x y} UNION {x | ?y. y IN t /\\\\ P x y}\"),\n      (then_ (REWRITE_TAC [EXTENSION; IN_UNION; IN_ELIM_THM]) (MESON_TAC []))) in\nREWRITE_TAC [lemma1]"),16;
  !a1 a0 i.
      (!i.
           functions_form (formsubst i a1) =
           functions_form a1 UNION
           {x | ?y. y IN FV a1 /\ x IN functions_term (i y)})
      ==> functions_form
          (formsubst
           (valmod
            (a0,
             V
             (if ?y.
                     y IN FV a1 DELETE a0 /\
                     a0 IN FVT (valmod (a0,V a0) i y)
              then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
              else a0))
           i)
          a1) =
          functions_form a1 UNION
          {x | ?y. y IN FV a1 DELETE a0 /\ x IN functions_term (i y)} [18]
  proof
    let a1 be form;
    let a0 be num;
    let i be num->term;
    assume !i.
               functions_form (formsubst i a1) =
               functions_form a1 UNION
               {x | ?y. y IN FV a1 /\ x IN functions_term (i y)} [19];
    !x.
    (x IN functions_form a1 \/
    (?y.
    y IN FV a1 /\
    ((?y. (y IN FV a1 /\ ~(y = a0)) /\ (~(y = a0) ==> a0 IN FVT (i y)))
     ==> ~(y = a0) /\ (~(y = a0) ==> x IN functions_term (i y))) /\
    (~(?y.
           (y IN FV a1 /\ ~(y = a0)) /\ (~(y = a0) ==> a0 IN FVT (i y)))
     ==> ~(y = a0) /\ (~(y = a0) ==> x IN functions_term (i y))))) =
    (x IN functions_form a1 \/
    (?y. (y IN FV a1 /\ ~(y = a0)) /\ x IN functions_term (i y))) [20]
    proof
      let x be num#num;
      !y.
          (y IN FV a1 /\
           ((?y.
                 (y IN FV a1 /\ ~(y = a0)) /\
                 (~(y = a0) ==> a0 IN FVT (i y)))
            ==> ~(y = a0) /\ (~(y = a0) ==> x IN functions_term (i y))) /\
           (~(?y.
                  (y IN FV a1 /\ ~(y = a0)) /\
                  (~(y = a0) ==> a0 IN FVT (i y)))
            ==> ~(y = a0) /\ (~(y = a0) ==> x IN functions_term (i y)))) =
          ((y IN FV a1 /\ ~(y = a0)) /\ x IN functions_term (i y)) [21]
      proof
        let y be num;
        y = a0
        ==> (y IN FV a1 /\
             ((?y.
                   (y IN FV a1 /\ ~(y = a0)) /\
                   (~(y = a0) ==> a0 IN FVT (i y)))
              ==> ~(y = a0) /\
                  (~(y = a0) ==> x IN functions_term (i y))) /\
             (~(?y.
                    (y IN FV a1 /\ ~(y = a0)) /\
                    (~(y = a0) ==> a0 IN FVT (i y)))
              ==> ~(y = a0) /\
                  (~(y = a0) ==> x IN functions_term (i y)))) =
            ((y IN FV a1 /\ ~(y = a0)) /\ x IN functions_term (i y)) [22]
        proof
          assume y = a0 [23];
          ~(a0 IN FV a1 /\
            ~(?y.
                  (y IN FV a1 /\ ~(y = a0)) /\
                  (~(y = a0) ==> a0 IN FVT (i y))) /\
            (?y.
                 (y IN FV a1 /\ ~(y = a0)) /\
                 (~(y = a0) ==> a0 IN FVT (i y)))) [24]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),19,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),19,23,24;
        ~(y = a0)
        ==> (y IN FV a1 /\
             ((?y.
                   (y IN FV a1 /\ ~(y = a0)) /\
                   (~(y = a0) ==> a0 IN FVT (i y)))
              ==> ~(y = a0) /\
                  (~(y = a0) ==> x IN functions_term (i y))) /\
             (~(?y.
                    (y IN FV a1 /\ ~(y = a0)) /\
                    (~(y = a0) ==> a0 IN FVT (i y)))
              ==> ~(y = a0) /\
                  (~(y = a0) ==> x IN functions_term (i y)))) =
            ((y IN FV a1 /\ ~(y = a0)) /\ x IN functions_term (i y)) [25]
        proof
          assume ~(y = a0) [26];
          (y IN FV a1 /\
           ((?y.
                 (y IN FV a1 /\ ~(y = a0)) /\
                 (~(y = a0) ==> a0 IN FVT (i y)))
            ==> x IN functions_term (i y)) /\
           (~(?y.
                  (y IN FV a1 /\ ~(y = a0)) /\
                  (~(y = a0) ==> a0 IN FVT (i y)))
            ==> x IN functions_term (i y))) =
          (y IN FV a1 /\ x IN functions_term (i y)) [27]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),19,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),19,26,27;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "y:num = a0")),19,22,25;
      (\y.
           y IN FV a1 /\
           ((?y.
                 (y IN FV a1 /\ ~(y = a0)) /\
                 (~(y = a0) ==> a0 IN FVT (i y)))
            ==> ~(y = a0) /\ (~(y = a0) ==> x IN functions_term (i y))) /\
           (~(?y.
                  (y IN FV a1 /\ ~(y = a0)) /\
                  (~(y = a0) ==> a0 IN FVT (i y)))
            ==> ~(y = a0) /\ (~(y = a0) ==> x IN functions_term (i y)))) =
      (\y. (y IN FV a1 /\ ~(y = a0)) /\ x IN functions_term (i y)) [28]
        by MIZ3_HOL_BRANCHES [""] 1 (ABS_TAC),19,21;
      (?y.
           y IN FV a1 /\
           ((?y.
                 (y IN FV a1 /\ ~(y = a0)) /\
                 (~(y = a0) ==> a0 IN FVT (i y)))
            ==> ~(y = a0) /\ (~(y = a0) ==> x IN functions_term (i y))) /\
           (~(?y.
                  (y IN FV a1 /\ ~(y = a0)) /\
                  (~(y = a0) ==> a0 IN FVT (i y)))
            ==> ~(y = a0) /\ (~(y = a0) ==> x IN functions_term (i y)))) =
      (?y. (y IN FV a1 /\ ~(y = a0)) /\ x IN functions_term (i y)) [29]
        by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),19,28;
    qed by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),19,29;
    functions_form a1 UNION
    {x | ?y.
    y IN FV a1 /\
    ((?y. (y IN FV a1 /\ ~(y = a0)) /\ (~(y = a0) ==> a0 IN FVT (i y)))
    ==> ~(y = a0) /\ (~(y = a0) ==> x IN functions_term (i y))) /\
    (~(?y. (y IN FV a1 /\ ~(y = a0)) /\ (~(y = a0) ==> a0 IN FVT (i y)))
    ==> ~(y = a0) /\ (~(y = a0) ==> x IN functions_term (i y)))} =
    functions_form a1 UNION
    {x | ?y. (y IN FV a1 /\ ~(y = a0)) /\ x IN functions_term (i y)} [30]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_UNION; IN_ELIM_THM]),19,20;
    functions_form a1 UNION
    {x | ?y.
    y IN FV a1 /\
    ((?y.
         (y IN FV a1 /\ ~(y = a0)) /\
         (y = a0 ==> a0 IN FVT (V a0)) /\
         (~(y = a0) ==> a0 IN FVT (i y)))
    ==> ~(y = a0) /\ (~(y = a0) ==> x IN functions_term (i y))) /\
    (~(?y.
          (y IN FV a1 /\ ~(y = a0)) /\
          (y = a0 ==> a0 IN FVT (V a0)) /\
          (~(y = a0) ==> a0 IN FVT (i y)))
    ==> ~(y = a0) /\ (~(y = a0) ==> x IN functions_term (i y)))} =
    functions_form a1 UNION
    {x | ?y. (y IN FV a1 /\ ~(y = a0)) /\ x IN functions_term (i y)} [31]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY]),19,30;
    functions_form a1 UNION
    {x | ?y.
    y IN FV a1 /\
    ((?y.
         y IN FV a1 DELETE a0 /\
         (y = a0 ==> a0 IN FVT (V a0)) /\
         (~(y = a0) ==> a0 IN FVT (i y)))
    ==> (y = a0
         ==> x IN
             functions_term
             (V
             (VARIANT
             (FV (formsubst (\y. if y = a0 then V a0 else i y) a1))))) /\
        (~(y = a0) ==> x IN functions_term (i y))) /\
    (~(?y.
          y IN FV a1 DELETE a0 /\
          (y = a0 ==> a0 IN FVT (V a0)) /\
          (~(y = a0) ==> a0 IN FVT (i y)))
    ==> (y = a0 ==> x IN functions_term (V a0)) /\
        (~(y = a0) ==> x IN functions_term (i y)))} =
    functions_form a1 UNION
    {x | ?y. y IN FV a1 DELETE a0 /\ x IN functions_term (i y)} [32]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [functions_term; NOT_IN_EMPTY; IN_INSERT; IN_DELETE]),19,31;
    functions_form a1 UNION
    {x | ?y.
    y IN FV a1 /\
    x IN
    functions_term
    (if y = a0
     then V
         (if ?y.
                 y IN FV a1 DELETE a0 /\
                 a0 IN FVT (if y = a0 then V a0 else i y)
          then VARIANT
               (FV (formsubst (\y. if y = a0 then V a0 else i y) a1))
          else a0)
     else i y)} =
    functions_form a1 UNION
    {x | ?y. y IN FV a1 DELETE a0 /\ x IN functions_term (i y)} [33]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (DEPTH_CONV COND_ELIM_CONV)),19,32;
    functions_form a1 UNION
    {x | ?y.
    y IN FV a1 /\
    x IN
    functions_term
    (valmod
    (a0,
     V
     (if ?y. y IN FV a1 DELETE a0 /\ a0 IN FVT (valmod (a0,V a0) i y)
      then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
      else a0))
    i
    y)} =
    functions_form a1 UNION
    {x | ?y. y IN FV a1 DELETE a0 /\ x IN functions_term (i y)} [34]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [valmod]),19,33;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),19,34;
  !a0 a1.
      (!i.
           functions_form (formsubst i a1) =
           functions_form a1 UNION
           {x | ?y. y IN FV a1 /\ x IN functions_term (i y)})
      ==> (!i.
               functions_form
               (formsubst
                (valmod
                 (a0,
                  V
                  (if ?y.
                          y IN FV a1 DELETE a0 /\
                          a0 IN FVT (valmod (a0,V a0) i y)
                   then VARIANT
                        (FV (formsubst (valmod (a0,V a0) i) a1))
                   else a0))
                i)
               a1) =
               functions_form a1 UNION
               {x | ?y.
                        y IN FV a1 DELETE a0 /\
                        x IN functions_term (i y)}) [35]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),18;
  !a0 a1.
      (!i.
           functions_form (formsubst i a1) =
           functions_form a1 UNION
           {x | ?y. y IN FV a1 /\ x IN functions_term (i y)})
      ==> (!i.
               functions_form
               (let v' = valmod (a0,V a0) i in
                let z =
                    (if ?y. y IN FV a1 DELETE a0 /\ a0 IN FVT (v' y)
                     then VARIANT (FV (formsubst v' a1))
                     else a0) in
                !! z (formsubst (valmod (a0,V z) i) a1)) =
               functions_form a1 UNION
               {x | ?y.
                        y IN FV a1 DELETE a0 /\
                        x IN functions_term (i y)}) [36]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_form; LET_DEF; LET_END_DEF; VALMOD_VALMOD]),35;
  (!i.
       {} =
       {} UNION
       {x | ?(y :num).
                (y :num) IN {} /\ x IN functions_term (i (y :num))}) /\
  (!a1 i.
       LIST_UNION (MAP functions_term (MAP (termsubst i) a1)) =
       LIST_UNION (MAP functions_term a1) UNION
       {x | ?(y :num).
                (y :num) IN LIST_UNION (MAP FVT a1) /\
                x IN functions_term (i (y :num))}) /\
  (!a0 a1.
       (!i.
            functions_form (formsubst i a0) =
            functions_form a0 UNION
            {x | ?(y :num).
                     (y :num) IN FV a0 /\
                     x IN functions_term (i (y :num))}) /\
       (!i.
            functions_form (formsubst i a1) =
            functions_form a1 UNION
            {x | ?(y :num).
                     (y :num) IN FV a1 /\
                     x IN functions_term (i (y :num))})
       ==> (!i.
                functions_form (formsubst i a0) UNION
                functions_form (formsubst i a1) =
                (functions_form a0 UNION functions_form a1) UNION
                {x | ?(y :num).
                         (y :num) IN FV a0 UNION FV a1 /\
                         x IN functions_term (i (y :num))})) /\
  (!a0 a1.
       (!i.
            functions_form (formsubst i a1) =
            functions_form a1 UNION
            {x | ?(y :num).
                     (y :num) IN FV a1 /\
                     x IN functions_term (i (y :num))})
       ==> (!i.
                functions_form
                (let v' = valmod (a0,V a0) i in
                 let z =
                     (if ?(y :num).
                             (y :num) IN FV a1 DELETE a0 /\
                             a0 IN FVT (v' (y :num))
                      then VARIANT (FV (formsubst v' a1))
                      else a0) in
                 !! z (formsubst (valmod (a0,V z) i) a1)) =
                functions_form a1 UNION
                {x | ?(y :num).
                         (y :num) IN FV a1 DELETE a0 /\
                         x IN functions_term (i (y :num))})) [37]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),2,11,17,36;
  (!i.
       functions_form (formsubst i False) =
       functions_form False UNION
       {x | ?y. y IN FV False /\ x IN functions_term (i y)}) /\
  (!a0 a1 i.
       functions_form (formsubst i (Atom a0 a1)) =
       functions_form (Atom a0 a1) UNION
       {x | ?y. y IN FV (Atom a0 a1) /\ x IN functions_term (i y)}) /\
  (!a0 a1.
       (!i.
            functions_form (formsubst i a0) =
            functions_form a0 UNION
            {x | ?y. y IN FV a0 /\ x IN functions_term (i y)}) /\
       (!i.
            functions_form (formsubst i a1) =
            functions_form a1 UNION
            {x | ?y. y IN FV a1 /\ x IN functions_term (i y)})
       ==> (!i.
                functions_form (formsubst i (a0 --> a1)) =
                functions_form (a0 --> a1) UNION
                {x | ?y.
                         y IN FV (a0 --> a1) /\
                         x IN functions_term (i y)})) /\
  (!a0 a1.
       (!i.
            functions_form (formsubst i a1) =
            functions_form a1 UNION
            {x | ?y. y IN FV a1 /\ x IN functions_term (i y)})
       ==> (!i.
                functions_form (formsubst i (!! a0 a1)) =
                functions_form (!! a0 a1) UNION
                {x | ?y.
                         y IN FV (!! a0 a1) /\
                         x IN functions_term (i y)})) [38]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst; functions_form; FV]),37;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),38;
|miz}));;

let FORMSUBST_FUNCTIONS_FORM_1 = Miz3_inline.prove
 (`!x t p. x IN FV(p)
           ==> (functions_form(formsubst (valmod (x,t) V) p) =
                functions_form p UNION functions_term t)`,
  ("@binding:Logic/fol.ml:846:4:FORMSUBST_FUNCTIONS_FORM_1:0", {miz|forall x t p.
    x IN FV p
    ==> functions_form (formsubst (valmod (x,t) V) p) =
        functions_form p UNION functions_term t
proof
  let x be num;
  let t be term;
  let p be form;
  assume x IN FV p [hyp];
  {x' | exists y.
            (y = x ==> y IN FV p /\ x' IN functions_term t) /\ y = x} =
  functions_term t [sufficient5] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC []), hyp;
  functions_form p UNION
  {x' | exists y.
            (y = x ==> y IN FV p /\ x' IN functions_term t) /\ y = x} =
  functions_form p UNION functions_term t [sufficient4] by AP_TERM_TAC, sufficient5;
  functions_form p UNION
  {x' | exists y.
            (y = x ==> y IN FV p /\ x' IN functions_term t) /\
            (~(y = x) ==> y IN FV p /\ x' IN functions_term (V y))} =
  functions_form p UNION functions_term t [sufficient3] by REWRITE_TAC [functions_term; NOT_IN_EMPTY], sufficient4;
  functions_form p UNION
  {x' | exists y.
            y IN FV p /\ x' IN functions_term (if y = x then t else V y)} =
  functions_form p UNION functions_term t [sufficient2] by CONV_TAC (ONCE_DEPTH_CONV COND_ELIM_CONV), hyp, sufficient3;
  functions_form p UNION
  {x' | exists y. y IN FV p /\ x' IN functions_term (valmod (x,t) V y)} =
  functions_form p UNION functions_term t [sufficient] by REWRITE_TAC [valmod], sufficient2;
qed by REWRITE_TAC [FORMSUBST_FUNCTIONS_FORM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And of course we never change the predicates.                             *)
(* ------------------------------------------------------------------------- *)

let FORMSUBST_PREDICATES = Miz3_inline.prove
 (`!p i. predicates_form(formsubst i p) = predicates_form p`,
  ("@binding:Logic/fol.ml:862:4:FORMSUBST_PREDICATES:0", {miz|forall p i. predicates_form (formsubst i p) = predicates_form p
proof
  now [branch]
    let i be num->term;
    let a0 be num;
    let a1 be (term)list;
    thus {(a0,LENGTH (MAP (termsubst i) a1))} = {(a0,LENGTH a1)} by ASM_REWRITE_TAC [LENGTH_MAP];
  end;
  now [branch2]
    let i be num->term;
    let a0 a1 be form;
    assume forall i. predicates_form (formsubst i a0) = predicates_form a0 [hyp];
    assume forall i. predicates_form (formsubst i a1) = predicates_form a1 [hyp2];
    thus predicates_form (formsubst i a0) UNION predicates_form (formsubst i a1) =
    predicates_form a0 UNION predicates_form a1 by ASM_REWRITE_TAC [LENGTH_MAP], hyp, hyp2;
  end;
  now [branch3]
    let a0 be num;
    let i be num->term;
    let a1 be form;
    assume forall i. predicates_form (formsubst i a1) = predicates_form a1 [hyp3];
    thus predicates_form
    (formsubst
     (valmod
      (a0,
       V
       (if exists y. y IN FV (!! a0 a1) /\ a0 IN FVT (valmod (a0,V a0) i y)
        then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
        else a0))
     i)
    a1) =
    predicates_form a1 by ASM_REWRITE_TAC [LENGTH_MAP], hyp3;
  end;
  (forall (a0 :num) a1 i.
       {((a0 :num),LENGTH (MAP (termsubst i) a1))} =
       {((a0 :num),LENGTH a1)}) /\
  (forall a0 a1.
       (forall i. predicates_form (formsubst i a0) = predicates_form a0) /\
       (forall i. predicates_form (formsubst i a1) = predicates_form a1)
       ==> (forall i.
                predicates_form (formsubst i a0) UNION
                predicates_form (formsubst i a1) =
                predicates_form a0 UNION predicates_form a1)) /\
  (forall (a0 :num) a1.
       (forall i. predicates_form (formsubst i a1) = predicates_form a1)
       ==> (forall i.
                predicates_form
                (formsubst
                 (valmod
                  ((a0 :num),
                   V
                   (if exists y.
                           y IN FV (!! (a0 :num) a1) /\
                           (a0 :num) IN
                           FVT (valmod ((a0 :num),V (a0 :num)) i y)
                    then VARIANT
                         (FV
                         (formsubst (valmod ((a0 :num),V (a0 :num)) i)
                         a1))
                    else (a0 :num)))
                 i)
                a1) =
                predicates_form a1)) [sufficient2] by REPEAT STRIP_TAC, branch, branch2, branch3;
  (forall i. predicates_form (formsubst i False) = predicates_form False) /\
  (forall a0 a1 i.
       predicates_form (formsubst i (Atom a0 a1)) =
       predicates_form (Atom a0 a1)) /\
  (forall a0 a1.
       (forall i. predicates_form (formsubst i a0) = predicates_form a0) /\
       (forall i. predicates_form (formsubst i a1) = predicates_form a1)
       ==> (forall i.
                predicates_form (formsubst i (a0 --> a1)) =
                predicates_form (a0 --> a1))) /\
  (forall a0 a1.
       (forall i. predicates_form (formsubst i a1) = predicates_form a1)
       ==> (forall i.
                predicates_form (formsubst i (!! a0 a1)) =
                predicates_form (!! a0 a1))) [sufficient] by REWRITE_TAC [predicates_form; formsubst; LET_DEF; LET_END_DEF], sufficient2;
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Special case of renaming preserves language.                              *)
(* ------------------------------------------------------------------------- *)

let FORMSUBST_LANGUAGE_RENAME = Miz3_inline.prove
 (`language {(formsubst (valmod (x,V y) V) p)} = language {p}`,
  ("@binding:Logic/fol.ml:872:4:FORMSUBST_LANGUAGE_RENAME:0", {miz|parameter x y be num;
parameter p be form;
language {formsubst (valmod (x,V y) V) p} = language {p}
proof
  forall x'.
      x' IN functions_form p \/ (exists y'. ~(y' = x) /\ y' = x) <=>
      x' IN functions_form p [sufficient6] by REWRITE_TAC [TAUT `~p /\ p <=> F`];
  forall x'.
      x' IN functions_form p \/
      (exists y'.
           (y' = x ==> y' IN FV p /\ x' IN functions_term (V y)) /\
           (~(y' = x) ==> y' IN FV p /\ x' IN functions_term (V y'))) <=>
      x' IN functions_form p [sufficient5] by REWRITE_TAC [functions_term; NOT_IN_EMPTY], sufficient6;
  forall x'.
      x' IN functions_form p \/
      (exists y'.
           y' IN FV p /\
           x' IN functions_term (if y' = x then V y else V y')) <=>
      x' IN functions_form p [sufficient4] by CONV_TAC (ONCE_DEPTH_CONV COND_ELIM_CONV), sufficient5;
  forall x'.
      x' IN functions_form p \/
      (exists y'.
           y' IN FV p /\ x' IN functions_term (valmod (x,V y) V y')) <=>
      x' IN functions_form p [sufficient3] by REWRITE_TAC [valmod], sufficient4;
  functions_form p UNION
  {x' | exists y'.
            y' IN FV p /\ x' IN functions_term (valmod (x,V y) V y')} =
  functions_form p [sufficient2] by REWRITE_TAC [EXTENSION; IN_UNION; IN_ELIM_THM], sufficient3;
  functions_form p UNION
  {x' | exists y'.
            y' IN FV p /\ x' IN functions_term (valmod (x,V y) V y')},
  predicates_form p =
  functions_form p,predicates_form p [sufficient] by REWRITE_TAC [PAIR_EQ], sufficient2;
qed by REWRITE_TAC [LANGUAGE_1; FORMSUBST_PREDICATES; FORMSUBST_FUNCTIONS_FORM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Invariance under change of language.                                      *)
(* ------------------------------------------------------------------------- *)

let TERMVAL_FUNCTIONS = Miz3_inline.prove
 (`!M t. (!f zs. (f,LENGTH zs) IN functions_term t
                 ==> (Fun(M) f zs = Fun(M') f zs))
         ==> !v:num->A. termval M v t = termval M' v t`,
  ("@binding:Logic/fol.ml:885:4:TERMVAL_FUNCTIONS:0", {miz|parameter M' be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
forall M t.
    (forall f zs.
         f,LENGTH zs IN functions_term t ==> Fun M f zs = Fun M' f zs)
    ==> (forall v. termval M v t = termval M' v t)
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  forall s l.
      ALL
      (\t.
           (forall f zs.
                f,LENGTH zs IN functions_term t
                ==> Fun M f zs = Fun M' f zs)
           ==> (forall v. termval M v t = termval M' v t))
      l
      ==> (forall f zs.
               f,LENGTH zs IN
               (s,LENGTH l) INSERT LIST_UNION (MAP functions_term l)
               ==> Fun M f zs = Fun M' f zs)
      ==> (forall v.
               Fun M s (MAP (termval M v) l) =
               Fun M' s (MAP (termval M' v) l)) [sufficient2]
  proof
    let s be num;
    let l be (term)list;
    assume ALL
    (\t.
         (forall f zs.
              f,LENGTH zs IN functions_term t ==> Fun M f zs = Fun M' f zs)
         ==> (forall v. termval M v t = termval M' v t))
    l [hyp];
    assume forall f zs.
        f,LENGTH zs IN
        (s,LENGTH l) INSERT LIST_UNION (MAP functions_term l)
        ==> Fun M f zs = Fun M' f zs [hyp2];
    let v be num->A;
    MAP (termval M v) l = MAP (termval M' v) l [first]
    proof
      exists P.
          (forall x.
               MEM x l /\ P x ==> (\x. termval M v x = termval M' v x) x) /\
          ALL P l [sufficient4]
      proof
        take \t.
            (forall f zs.
                 f,LENGTH zs IN functions_term t ==> Fun M f zs = Fun M' f zs)
            ==> (forall v. termval M v t = termval M' v t);
        forall x.
            MEM x l /\
            ((forall f zs.
                  f,LENGTH zs IN functions_term x ==> Fun M f zs = Fun M' f zs)
             ==> (forall v. termval M v x = termval M' v x))
            ==> termval M v x = termval M' v x [sufficient5]
        proof
          let x be term;
          now [sufficient6]
            assume MEM x l [hyp3];
            thus ((forall f zs.
                  f,LENGTH zs IN functions_term x ==> Fun M f zs = Fun M' f zs)
             ==> (forall v. termval M v x = termval M' v x))
            ==> termval M v x = termval M' v x
            proof
              forall f zs.
                  f,LENGTH zs IN functions_term x ==> Fun M f zs = Fun M' f zs [sufficient7]
              proof
                let f be num;
                let zs be (A)list;
                assume f,LENGTH zs IN functions_term x [hyp4];
                MEM x [] ==> f,LENGTH zs IN LIST_UNION (MAP functions_term []) [base] by REWRITE_TAC [MEM];
                now [step]
                  let h be term;
                  let t be (term)list;
                  assume MEM x t ==> f,LENGTH zs IN LIST_UNION (MAP functions_term t) [hyp5];
                  thus MEM x (CONS h t)
                  ==> f,LENGTH zs IN LIST_UNION (MAP functions_term (CONS h t))
                  proof
                    x = h \/ MEM x t
                    ==> f,LENGTH zs IN LIST_UNION (MAP functions_term (CONS h t)) [sufficient13] by (REWRITE_TAC [LIST_UNION; MAP; IN_UNION] THEN ASM_MESON_TAC []), hyp, hyp2, hyp4, hyp5;
                  qed by REWRITE_TAC [MEM], sufficient13;
                end;
                forall l. MEM x l ==> f,LENGTH zs IN LIST_UNION (MAP functions_term l) [sufficient12] by LIST_INDUCT_TAC, base, step;
                MEM x l ==> f,LENGTH zs IN LIST_UNION (MAP functions_term l) [sufficient11] by SPEC_TAC (`l:term list`, `l:term list`), hyp, hyp2, hyp4, sufficient12;
                f,LENGTH zs IN LIST_UNION (MAP functions_term l) [sufficient10] by MATCH_MP_TAC, sufficient11, hyp3;
                f,LENGTH zs = s,LENGTH l \/
                f,LENGTH zs IN LIST_UNION (MAP functions_term l) [sufficient9] by DISJ2_TAC, hyp, hyp2, hyp3, hyp4, sufficient10;
                f,LENGTH zs IN (s,LENGTH l) INSERT LIST_UNION (MAP functions_term l) [sufficient8] by REWRITE_TAC [IN_INSERT], sufficient9;
              qed by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp3, hyp4, sufficient8;
            qed by DISCH_THEN
              (fun th ->
                 then_ (SPEC_TAC (`v:num->A`, `v:num->A`))
                   (MATCH_MP_TAC th)), hyp, hyp2, hyp3, sufficient7;
          end;
        qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, hyp2, sufficient6;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient5;
      ALL (\x. termval M v x = termval M' v x) l [sufficient3] by MATCH_MP_TAC ALL_IMP, sufficient4;
    qed by MATCH_MP_TAC MAP_EQ, sufficient3;
    Fun M s (MAP (termval M' v) l) = Fun M' s (MAP (termval M' v) l) [second]
    proof
      s,LENGTH (MAP (termval M' v) l) IN
      (s,LENGTH l) INSERT LIST_UNION (MAP functions_term l) [sufficient14] by REWRITE_TAC [IN_INSERT; LENGTH_MAP];
    qed by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, sufficient14;
  qed by SUBGOAL_THEN
    `MAP (termval M (v:num->A)) l =
                   MAP (termval M' v) l`
    SUBST1_TAC, hyp, hyp2, first, second;
  (forall v.
       (forall f zs.
            f,LENGTH zs IN functions_term (V v)
            ==> Fun M f zs = Fun M' f zs)
       ==> (forall v'. termval M v' (V v) = termval M' v' (V v))) /\
  (forall s l.
       ALL
       (\t.
            (forall f zs.
                 f,LENGTH zs IN functions_term t
                 ==> Fun M f zs = Fun M' f zs)
            ==> (forall v. termval M v t = termval M' v t))
       l
       ==> (forall f zs.
                f,LENGTH zs IN functions_term (Fn s l)
                ==> Fun M f zs = Fun M' f zs)
       ==> (forall v. termval M v (Fn s l) = termval M' v (Fn s l))) [sufficient] by REWRITE_TAC [termval; functions_term], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let HOLDS_FUNCTIONS = Miz3_inline.prove
 (`!M M' p. (Dom(M) = Dom(M')) /\
            (!P zs. Pred(M) P zs = Pred(M') P zs) /\
            (!f zs. (f,LENGTH zs) IN functions_form p
                    ==> (Fun(M) f zs = Fun(M') f zs))
            ==> !v:num->A. holds M v p <=> holds M' v p`,
  ("@binding:Logic/fol.ml:911:4:HOLDS_FUNCTIONS:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) M' p. (Dom M = Dom M' /\
(forall P zs. Pred M P zs <=> Pred M' P zs) /\
(forall f zs.
     f,LENGTH zs IN functions_form p ==> Fun M f zs = Fun M' f zs)
==> (forall v. holds M v p <=> holds M' v p))
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  let M' be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  Dom M = Dom M'
  ==> (forall P zs. Pred M P zs <=> Pred M' P zs)
  ==> (forall p.
           (forall f zs.
                f,LENGTH zs IN functions_form p
                ==> Fun M f zs = Fun M' f zs)
           ==> (forall v. holds M v p <=> holds M' v p)) [sufficient2]
  proof
    assume Dom M = Dom M' [hyp];
    assume forall P zs. Pred M P zs <=> Pred M' P zs [hyp2];
    now [branch]
      let a0 be num;
      let v be num->A;
      let a1 be (term)list;
      assume forall f zs.
          f,LENGTH zs IN functions_form (Atom a0 a1)
          ==> Fun M f zs = Fun M' f zs [hyp3];
      thus Pred M a0 (MAP (termval M v) a1) <=> Pred M' a0 (MAP (termval M' v) a1)
      proof
        ((forall f zs.
             f,LENGTH zs IN LIST_UNION (MAP functions_term [])
             ==> Fun M f zs = Fun M' f zs)
        ==> MAP (termval M v) [] = MAP (termval M' v) []) [base] by REWRITE_TAC [LIST_UNION; MAP; NOT_IN_EMPTY];
        now [step2]
          let h be term;
          let t be (term)list;
          assume (forall f zs.
               f,LENGTH zs IN LIST_UNION (MAP functions_term t)
               ==> Fun M f zs = Fun M' f zs)
          ==> MAP (termval M v) t = MAP (termval M' v) t [hyp4];
          thus (forall f zs.
               f,LENGTH zs IN LIST_UNION (MAP functions_term (CONS h t))
               ==> Fun M f zs = Fun M' f zs)
          ==> MAP (termval M v) (CONS h t) = MAP (termval M' v) (CONS h t)
          proof
            now [first]
              assume forall f zs.
                  f,LENGTH zs IN functions_term h \/
                  f,LENGTH zs IN LIST_UNION (MAP functions_term t)
                  ==> Fun M f zs = Fun M' f zs [hyp5];
              thus termval M v h = termval M' v h
              proof
                forall f zs.
                    f,LENGTH zs IN functions_term h ==> Fun M f zs = Fun M' f zs [sufficient13]
                proof
                  let f be num;
                  let zs be (A)list;
                  assume f,LENGTH zs IN functions_term h [hyp6];
                qed by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp4, hyp5, hyp6;
                forall v. termval M v h = termval M' v h [sufficient12] by MATCH_MP_TAC TERMVAL_FUNCTIONS, sufficient13;
              qed by SPEC_TAC (`v:num->A`, `v:num->A`), hyp, hyp2, hyp4, hyp5, sufficient12;
            end;
            now [second]
              assume forall f zs.
                  f,LENGTH zs IN functions_term h \/
                  f,LENGTH zs IN LIST_UNION (MAP functions_term t)
                  ==> Fun M f zs = Fun M' f zs [hyp7];
              thus MAP (termval M v) t = MAP (termval M' v) t
              proof
                forall f zs.
                    f,LENGTH zs IN LIST_UNION (MAP functions_term t)
                    ==> Fun M f zs = Fun M' f zs [sufficient14]
                proof
                  let f be num;
                  let zs be (A)list;
                  assume f,LENGTH zs IN LIST_UNION (MAP functions_term t) [hyp8];
                qed by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp4, hyp7, hyp8;
              qed by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp4, hyp7, sufficient14;
            end;
            (forall f zs.
                 f,LENGTH zs IN functions_term h \/
                 f,LENGTH zs IN LIST_UNION (MAP functions_term t)
                 ==> Fun M f zs = Fun M' f zs)
            ==> termval M v h = termval M' v h /\
                MAP (termval M v) t = MAP (termval M' v) t [sufficient11] by REPEAT STRIP_TAC, hyp, hyp2, hyp4, first, second;
            (forall f zs.
                 f,LENGTH zs IN
                 functions_term h UNION LIST_UNION (MAP functions_term t)
                 ==> Fun M f zs = Fun M' f zs)
            ==> CONS (termval M v h) (MAP (termval M v) t) =
                CONS (termval M' v h) (MAP (termval M' v) t) [sufficient10] by REWRITE_TAC [IN_UNION; CONS_11], sufficient11;
          qed by REWRITE_TAC [LIST_UNION; MAP; NOT_IN_EMPTY], sufficient10;
        end;
        forall a1.
            (forall f zs.
                 f,LENGTH zs IN LIST_UNION (MAP functions_term a1)
                 ==> Fun M f zs = Fun M' f zs)
            ==> MAP (termval M v) a1 = MAP (termval M' v) a1 [sufficient9] by LIST_INDUCT_TAC, base, step2;
        (forall f zs.
             f,LENGTH zs IN LIST_UNION (MAP functions_term a1)
             ==> Fun M f zs = Fun M' f zs)
        ==> MAP (termval M v) a1 = MAP (termval M' v) a1 [sufficient8] by SPEC_TAC (`a1:term list`, `a1:term list`), hyp, hyp2, sufficient9;
        (forall f zs.
             f,LENGTH zs IN functions_form (Atom a0 a1)
             ==> Fun M f zs = Fun M' f zs)
        ==> MAP (termval M v) a1 = MAP (termval M' v) a1 [sufficient7] by REWRITE_TAC [functions_form], sufficient8;
        MAP (termval M v) a1 = MAP (termval M' v) a1 [sufficient6] by MATCH_MP_TAC, sufficient7, hyp3;
        Pred M' a0 (MAP (termval M v) a1) <=>
        Pred M' a0 (MAP (termval M' v) a1) [sufficient5] by AP_TERM_TAC, sufficient6;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient5;
    end;
    now [branch2]
      let a0 a1 be form;
      let v be num->A;
      assume (forall f zs.
           f,LENGTH zs IN functions_form a0 ==> Fun M f zs = Fun M' f zs)
      ==> (forall v. holds M v a0 <=> holds M' v a0) [hyp9];
      assume (forall f zs.
           f,LENGTH zs IN functions_form a1 ==> Fun M f zs = Fun M' f zs)
      ==> (forall v. holds M v a1 <=> holds M' v a1) [hyp10];
      assume forall f zs.
          f,LENGTH zs IN functions_form (a0 --> a1)
          ==> Fun M f zs = Fun M' f zs [hyp11];
      thus holds M v a0 ==> holds M v a1 <=> holds M' v a0 ==> holds M' v a1
      proof
        holds M v a0 <=> holds M' v a0 [first2]
        proof
          forall f zs.
              f,LENGTH zs IN functions_form a0 ==> Fun M f zs = Fun M' f zs [sufficient16]
          proof
            let f be num;
            let zs be (A)list;
            assume f,LENGTH zs IN functions_form a0 [hyp12];
          qed by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [functions_form; IN_UNION]), hyp, hyp2, hyp9, hyp10, hyp11, hyp12;
          forall v. holds M v a0 <=> holds M' v a0 [sufficient15] by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp9, hyp10, hyp11, sufficient16;
        qed by SPEC_TAC (`v:num->A`, `v:num->A`), hyp, hyp2, hyp9, hyp10, hyp11, sufficient15;
        holds M v a1 <=> holds M' v a1 [second2]
        proof
          forall f zs.
              f,LENGTH zs IN functions_form a1 ==> Fun M f zs = Fun M' f zs [sufficient18]
          proof
            let f be num;
            let zs be (A)list;
            assume f,LENGTH zs IN functions_form a1 [hyp13];
          qed by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [functions_form; IN_UNION]), hyp, hyp2, hyp9, hyp10, hyp11, hyp13;
          forall v. holds M v a1 <=> holds M' v a1 [sufficient17] by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp9, hyp10, hyp11, sufficient18;
        qed by SPEC_TAC (`v:num->A`, `v:num->A`), hyp, hyp2, hyp9, hyp10, hyp11, sufficient17;
      qed by BINOP_TAC, hyp, hyp2, hyp9, hyp10, hyp11, first2, second2;
    end;
    now [branch3]
      let a0 be num;
      let v be num->A;
      let a1 be form;
      assume (forall f zs.
           f,LENGTH zs IN functions_form a1 ==> Fun M f zs = Fun M' f zs)
      ==> (forall v. holds M v a1 <=> holds M' v a1) [hyp14];
      assume forall f zs.
          f,LENGTH zs IN functions_form (!! a0 a1)
          ==> Fun M f zs = Fun M' f zs [hyp15];
      thus (forall a. a IN Dom M ==> holds M (valmod (a0,a) v) a1) <=>
      (forall a. a IN Dom M' ==> holds M' (valmod (a0,a) v) a1)
      proof
        now [sufficient21]
          let a be A;
          thus a IN Dom M' ==> holds M (valmod (a0,a) v) a1 <=>
          a IN Dom M' ==> holds M' (valmod (a0,a) v) a1
          proof
            forall f zs.
                f,LENGTH zs IN functions_form a1 ==> Fun M f zs = Fun M' f zs [sufficient24]
            proof
              let f be num;
              let zs be (A)list;
              assume f,LENGTH zs IN functions_form a1 [hyp16];
            qed by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [functions_form]), hyp, hyp2, hyp14, hyp15, hyp16;
            forall v. holds M v a1 <=> holds M' v a1 [sufficient23] by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp14, hyp15, sufficient24;
            holds M (valmod (a0,a) v) a1 <=> holds M' (valmod (a0,a) v) a1 [sufficient22] by SPEC_TAC (`valmod (a0,a) (v:num->A)`, `v:num->A`), hyp, hyp2, hyp14, hyp15, sufficient23;
          qed by AP_TERM_TAC, sufficient22;
        end;
        (\a. a IN Dom M' ==> holds M (valmod (a0,a) v) a1) =
        (\a. a IN Dom M' ==> holds M' (valmod (a0,a) v) a1) [sufficient20] by ABS_TAC, hyp, hyp2, hyp14, hyp15, sufficient21;
        (forall a. a IN Dom M' ==> holds M (valmod (a0,a) v) a1) <=>
        (forall a. a IN Dom M' ==> holds M' (valmod (a0,a) v) a1) [sufficient19] by AP_TERM_TAC, sufficient20;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp14, hyp15, sufficient19;
    end;
    (forall a0 a1.
         (forall f zs.
              f,LENGTH zs IN functions_form (Atom a0 a1)
              ==> Fun M f zs = Fun M' f zs)
         ==> (forall v.
                  Pred M a0 (MAP (termval M v) a1) <=>
                  Pred M' a0 (MAP (termval M' v) a1))) /\
    (forall a0 a1.
         ((forall f zs.
               f,LENGTH zs IN functions_form a0
               ==> Fun M f zs = Fun M' f zs)
          ==> (forall v. holds M v a0 <=> holds M' v a0)) /\
         ((forall f zs.
               f,LENGTH zs IN functions_form a1
               ==> Fun M f zs = Fun M' f zs)
          ==> (forall v. holds M v a1 <=> holds M' v a1))
         ==> (forall f zs.
                  f,LENGTH zs IN functions_form (a0 --> a1)
                  ==> Fun M f zs = Fun M' f zs)
         ==> (forall v.
                  holds M v a0 ==> holds M v a1 <=>
                  holds M' v a0 ==> holds M' v a1)) /\
    (forall a0 a1.
         ((forall f zs.
               f,LENGTH zs IN functions_form a1
               ==> Fun M f zs = Fun M' f zs)
          ==> (forall v. holds M v a1 <=> holds M' v a1))
         ==> (forall f zs.
                  f,LENGTH zs IN functions_form (!! a0 a1)
                  ==> Fun M f zs = Fun M' f zs)
         ==> (forall v.
                  (forall a. a IN Dom M ==> holds M (valmod (a0,a) v) a1) <=>
                  (forall a. a IN Dom M' ==> holds M' (valmod (a0,a) v) a1))) [sufficient4] by REPEAT STRIP_TAC, hyp, hyp2, branch, branch2, branch3;
    ((forall f zs.
          f,LENGTH zs IN functions_form False ==> Fun M f zs = Fun M' f zs)
     ==> (forall v. holds M v False <=> holds M' v False)) /\
    (forall a0 a1.
         (forall f zs.
              f,LENGTH zs IN functions_form (Atom a0 a1)
              ==> Fun M f zs = Fun M' f zs)
         ==> (forall v. holds M v (Atom a0 a1) <=> holds M' v (Atom a0 a1))) /\
    (forall a0 a1.
         ((forall f zs.
               f,LENGTH zs IN functions_form a0
               ==> Fun M f zs = Fun M' f zs)
          ==> (forall v. holds M v a0 <=> holds M' v a0)) /\
         ((forall f zs.
               f,LENGTH zs IN functions_form a1
               ==> Fun M f zs = Fun M' f zs)
          ==> (forall v. holds M v a1 <=> holds M' v a1))
         ==> (forall f zs.
                  f,LENGTH zs IN functions_form (a0 --> a1)
                  ==> Fun M f zs = Fun M' f zs)
         ==> (forall v. holds M v (a0 --> a1) <=> holds M' v (a0 --> a1))) /\
    (forall a0 a1.
         ((forall f zs.
               f,LENGTH zs IN functions_form a1
               ==> Fun M f zs = Fun M' f zs)
          ==> (forall v. holds M v a1 <=> holds M' v a1))
         ==> (forall f zs.
                  f,LENGTH zs IN functions_form (!! a0 a1)
                  ==> Fun M f zs = Fun M' f zs)
         ==> (forall v. holds M v (!! a0 a1) <=> holds M' v (!! a0 a1))) [sufficient3] by REWRITE_TAC [holds], sufficient4;
  qed by MATCH_MP_TAC form_INDUCTION, sufficient3;
  forall p.
      Dom M = Dom M'
      ==> (forall P zs. Pred M P zs <=> Pred M' P zs)
      ==> (forall f zs.
               f,LENGTH zs IN functions_form p
               ==> Fun M f zs = Fun M' f zs)
      ==> (forall v. holds M v p <=> holds M' v p) [sufficient] by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let HOLDS_PREDICATES = Miz3_inline.prove
 (`!M M' p. (Dom(M) = Dom(M')) /\
            (!f zs. Fun(M) f zs = Fun(M') f zs) /\
            (!P zs. (P,LENGTH zs) IN predicates_form p
                    ==> (Pred(M) P zs = Pred(M') P zs))
            ==> !v:num->A. holds M v p <=> holds M' v p`,
  ("@binding:Logic/fol.ml:944:4:HOLDS_PREDICATES:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) M' p. (Dom M = Dom M' /\
(forall f zs. Fun M f zs = Fun M' f zs) /\
(forall P zs.
     P,LENGTH zs IN predicates_form p
     ==> (Pred M P zs <=> Pred M' P zs))
==> (forall v. holds M v p <=> holds M' v p))
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  let M' be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  Dom M = Dom M'
  ==> (forall f zs. Fun M f zs = Fun M' f zs)
  ==> (forall p.
           (forall P zs.
                P,LENGTH zs IN predicates_form p
                ==> (Pred M P zs <=> Pred M' P zs))
           ==> (forall v. holds M v p <=> holds M' v p)) [sufficient2]
  proof
    assume Dom M = Dom M' [hyp];
    assume forall f zs. Fun M f zs = Fun M' f zs [hyp2];
    now [branch]
      let a0 be num;
      let v be num->A;
      let a1 be (term)list;
      assume forall P zs.
          P,LENGTH zs = a0,LENGTH a1 ==> (Pred M P zs <=> Pred M' P zs) [hyp3];
      thus Pred M a0 (MAP (termval M v) a1) <=> Pred M' a0 (MAP (termval M' v) a1)
      proof
        MAP (termval M' v) a1 = MAP (termval M v) a1 [first]
        proof
          forall x. termval M' v x = termval M v x [sufficient7]
          proof
            let x be term;
            forall f zs.
                f,LENGTH zs IN functions_term x ==> Fun M' f zs = Fun M f zs [sufficient9] by ASM_REWRITE_TAC [], hyp2;
            forall v. termval M' v x = termval M v x [sufficient8] by MATCH_MP_TAC TERMVAL_FUNCTIONS, sufficient9;
          qed by SPEC_TAC (`v:num->A`, `v:num->A`), hyp, hyp2, hyp3, sufficient8;
          ALL (\x. termval M' v x = termval M v x) a1 [sufficient6] by SUBGOAL_THEN
            `!x. termval M' (v:num->A) x = termval M (v:num->A) x`
            (fun th -> REWRITE_TAC [th; ALL_T]), hyp, hyp2, hyp3, sufficient7;
        qed by MATCH_MP_TAC MAP_EQ, sufficient6;
        Pred M a0 (MAP (termval M v) a1) <=> Pred M' a0 (MAP (termval M v) a1) [second] by (FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [LENGTH_MAP]), hyp, hyp2, hyp3;
      qed by SUBGOAL_THEN
        `MAP (termval M' (v:num->A)) a1 = MAP (termval M (v:num->A)) a1`
        SUBST1_TAC, hyp, hyp2, hyp3, first, second;
    end;
    now [branch2]
      let a0 a1 be form;
      let v be num->A;
      assume (forall P zs.
           P,LENGTH zs IN predicates_form a0
           ==> (Pred M P zs <=> Pred M' P zs))
      ==> (forall v. holds M v a0 <=> holds M' v a0) [hyp4];
      assume (forall P zs.
           P,LENGTH zs IN predicates_form a1
           ==> (Pred M P zs <=> Pred M' P zs))
      ==> (forall v. holds M v a1 <=> holds M' v a1) [hyp5];
      assume forall P zs.
          P,LENGTH zs IN predicates_form a0 \/
          P,LENGTH zs IN predicates_form a1
          ==> (Pred M P zs <=> Pred M' P zs) [hyp6];
      thus holds M v a0 ==> holds M v a1 <=> holds M' v a0 ==> holds M' v a1 by ASM_MESON_TAC [], hyp, hyp2, hyp4, hyp5, hyp6;
    end;
    now [branch3]
      let a0 be num;
      let v be num->A;
      let a1 be form;
      assume (forall P zs.
           P,LENGTH zs IN predicates_form a1
           ==> (Pred M P zs <=> Pred M' P zs))
      ==> (forall v. holds M v a1 <=> holds M' v a1) [hyp7];
      assume forall P zs.
          P,LENGTH zs IN predicates_form a1
          ==> (Pred M P zs <=> Pred M' P zs) [hyp8];
      thus (forall a. a IN Dom M ==> holds M (valmod (a0,a) v) a1) <=>
      (forall a. a IN Dom M' ==> holds M' (valmod (a0,a) v) a1)
      proof
        now [sufficient12]
          let a be A;
          thus a IN Dom M' ==> holds M (valmod (a0,a) v) a1 <=>
          a IN Dom M' ==> holds M' (valmod (a0,a) v) a1
          proof
            forall v. holds M v a1 <=> holds M' v a1 [sufficient14] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp7, hyp8;
            holds M (valmod (a0,a) v) a1 <=> holds M' (valmod (a0,a) v) a1 [sufficient13] by SPEC_TAC (`valmod (a0,a) (v:num->A)`, `v:num->A`), hyp, hyp2, hyp7, hyp8, sufficient14;
          qed by AP_TERM_TAC, sufficient13;
        end;
        (\a. a IN Dom M' ==> holds M (valmod (a0,a) v) a1) =
        (\a. a IN Dom M' ==> holds M' (valmod (a0,a) v) a1) [sufficient11] by ABS_TAC, hyp, hyp2, hyp7, hyp8, sufficient12;
        (forall a. a IN Dom M' ==> holds M (valmod (a0,a) v) a1) <=>
        (forall a. a IN Dom M' ==> holds M' (valmod (a0,a) v) a1) [sufficient10] by AP_TERM_TAC, sufficient11;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp7, hyp8, sufficient10;
    end;
    (forall a0 a1.
         (forall P zs.
              P,LENGTH zs = a0,LENGTH a1 ==> (Pred M P zs <=> Pred M' P zs))
         ==> (forall v.
                  Pred M a0 (MAP (termval M v) a1) <=>
                  Pred M' a0 (MAP (termval M' v) a1))) /\
    (forall a0 a1.
         ((forall P zs.
               P,LENGTH zs IN predicates_form a0
               ==> (Pred M P zs <=> Pred M' P zs))
          ==> (forall v. holds M v a0 <=> holds M' v a0)) /\
         ((forall P zs.
               P,LENGTH zs IN predicates_form a1
               ==> (Pred M P zs <=> Pred M' P zs))
          ==> (forall v. holds M v a1 <=> holds M' v a1))
         ==> (forall P zs.
                  P,LENGTH zs IN predicates_form a0 \/
                  P,LENGTH zs IN predicates_form a1
                  ==> (Pred M P zs <=> Pred M' P zs))
         ==> (forall v.
                  holds M v a0 ==> holds M v a1 <=>
                  holds M' v a0 ==> holds M' v a1)) /\
    (forall a0 a1.
         ((forall P zs.
               P,LENGTH zs IN predicates_form a1
               ==> (Pred M P zs <=> Pred M' P zs))
          ==> (forall v. holds M v a1 <=> holds M' v a1))
         ==> (forall P zs.
                  P,LENGTH zs IN predicates_form a1
                  ==> (Pred M P zs <=> Pred M' P zs))
         ==> (forall v.
                  (forall a. a IN Dom M ==> holds M (valmod (a0,a) v) a1) <=>
                  (forall a. a IN Dom M' ==> holds M' (valmod (a0,a) v) a1))) [sufficient5] by REPEAT STRIP_TAC, hyp, hyp2, branch, branch2, branch3;
    (forall a0 a1.
         (forall P zs.
              P,LENGTH zs IN predicates_form (Atom a0 a1)
              ==> (Pred M P zs <=> Pred M' P zs))
         ==> (forall v.
                  Pred M a0 (MAP (termval M v) a1) <=>
                  Pred M' a0 (MAP (termval M' v) a1))) /\
    (forall a0 a1.
         ((forall P zs.
               P,LENGTH zs IN predicates_form a0
               ==> (Pred M P zs <=> Pred M' P zs))
          ==> (forall v. holds M v a0 <=> holds M' v a0)) /\
         ((forall P zs.
               P,LENGTH zs IN predicates_form a1
               ==> (Pred M P zs <=> Pred M' P zs))
          ==> (forall v. holds M v a1 <=> holds M' v a1))
         ==> (forall P zs.
                  P,LENGTH zs IN predicates_form (a0 --> a1)
                  ==> (Pred M P zs <=> Pred M' P zs))
         ==> (forall v.
                  holds M v a0 ==> holds M v a1 <=>
                  holds M' v a0 ==> holds M' v a1)) /\
    (forall a0 a1.
         ((forall P zs.
               P,LENGTH zs IN predicates_form a1
               ==> (Pred M P zs <=> Pred M' P zs))
          ==> (forall v. holds M v a1 <=> holds M' v a1))
         ==> (forall P zs.
                  P,LENGTH zs IN predicates_form (!! a0 a1)
                  ==> (Pred M P zs <=> Pred M' P zs))
         ==> (forall v.
                  (forall a. a IN Dom M ==> holds M (valmod (a0,a) v) a1) <=>
                  (forall a. a IN Dom M' ==> holds M' (valmod (a0,a) v) a1))) [sufficient4] by REWRITE_TAC [predicates_form; IN_INSERT; NOT_IN_EMPTY; IN_UNION], sufficient5;
    ((forall P zs.
          P,LENGTH zs IN predicates_form False
          ==> (Pred M P zs <=> Pred M' P zs))
     ==> (forall v. holds M v False <=> holds M' v False)) /\
    (forall a0 a1.
         (forall P zs.
              P,LENGTH zs IN predicates_form (Atom a0 a1)
              ==> (Pred M P zs <=> Pred M' P zs))
         ==> (forall v. holds M v (Atom a0 a1) <=> holds M' v (Atom a0 a1))) /\
    (forall a0 a1.
         ((forall P zs.
               P,LENGTH zs IN predicates_form a0
               ==> (Pred M P zs <=> Pred M' P zs))
          ==> (forall v. holds M v a0 <=> holds M' v a0)) /\
         ((forall P zs.
               P,LENGTH zs IN predicates_form a1
               ==> (Pred M P zs <=> Pred M' P zs))
          ==> (forall v. holds M v a1 <=> holds M' v a1))
         ==> (forall P zs.
                  P,LENGTH zs IN predicates_form (a0 --> a1)
                  ==> (Pred M P zs <=> Pred M' P zs))
         ==> (forall v. holds M v (a0 --> a1) <=> holds M' v (a0 --> a1))) /\
    (forall a0 a1.
         ((forall P zs.
               P,LENGTH zs IN predicates_form a1
               ==> (Pred M P zs <=> Pred M' P zs))
          ==> (forall v. holds M v a1 <=> holds M' v a1))
         ==> (forall P zs.
                  P,LENGTH zs IN predicates_form (!! a0 a1)
                  ==> (Pred M P zs <=> Pred M' P zs))
         ==> (forall v. holds M v (!! a0 a1) <=> holds M' v (!! a0 a1))) [sufficient3] by REWRITE_TAC [holds], sufficient4;
  qed by MATCH_MP_TAC form_INDUCTION, sufficient3;
  forall p.
      Dom M = Dom M'
      ==> (forall f zs. Fun M f zs = Fun M' f zs)
      ==> (forall P zs.
               P,LENGTH zs IN predicates_form p
               ==> (Pred M P zs <=> Pred M' P zs))
      ==> (forall v. holds M v p <=> holds M' v p) [sufficient] by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Triviality of universal closure.                                          *)
(* ------------------------------------------------------------------------- *)

let HOLDS_UCLOSE = Miz3_inline.prove
 (`!M x p. (!v:num->A. valuation(M) v ==> holds M v (!!x p)) <=>
           (Dom M = EMPTY) \/ !v. valuation(M) v ==> holds M v p`,
  ("@binding:Logic/fol.ml:974:4:HOLDS_UCLOSE:0", {miz|(!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 !x p.
     (!v. valuation M v ==> holds M v (!! x p)) =
     (Dom M = {} \/ (!v. valuation M v ==> holds M v p))) [1]
proof
  !x (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) p.
      (!v.
           valuation
           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           v
           ==> holds
               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               v
               (!! x p)) =
      (Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) = {} \/
       (!v.
            valuation
            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            v
            ==> holds
                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                v
                p)) [2]
  proof
    let x be num;
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    let p be form;
    Dom M = {}
    ==> (!v. valuation M v ==> (!a. a IN Dom M ==> holds M (valmod (x,a) v) p)) =
    (Dom M = {} \/ (!v. valuation M v ==> holds M v p)) [3]
    proof
      assume Dom M = {} [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NOT_IN_EMPTY]),4;
    ~(Dom M = {})
    ==> (!v. valuation M v ==> (!a. a IN Dom M ==> holds M (valmod (x,a) v) p)) =
    (Dom M = {} \/ (!v. valuation M v ==> holds M v p)) [5]
    proof
      assume ~(Dom M = {}) [6];
      (!v.
           valuation M v
           ==> (!a. a IN Dom M ==> holds M (valmod (x,a) v) p)) =
      (!v. valuation M v ==> holds M v p) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [VALUATION_IS_VALMOD; VALUATION_VALMOD; valuation]),6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NOT_IN_EMPTY]),6,7;
    (!v. valuation M v ==> (!a. a IN Dom M ==> holds M (valmod (x,a) v) p)) =
    (Dom M = {} \/ (!v. valuation M v ==> holds M v p)) [8]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "Dom(M):A->bool = EMPTY")),3,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Sort of trivial upward LS theorem without equality.                       *)
(* ------------------------------------------------------------------------- *)

let MODEL_DUPLICATE = Miz3_inline.prove
 (`!M fns preds D.
        interpretation(fns,preds) M /\
        (Dom(M) SUBSET D) /\
        ~(Dom(M):A->bool = {})
        ==> ?M'. interpretation(fns,preds) M' /\
                 (Dom(M') = D) /\
                 !s. functions s SUBSET fns /\
                     predicates s SUBSET preds
                     ==> (M' satisfies s <=> M satisfies s)`,
  ("@binding:Logic/fol.ml:986:4:MODEL_DUPLICATE:0", {miz|(!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 !fns preds D.
     interpretation (fns,preds) M /\ Dom M SUBSET D /\ ~(Dom M = {})
     ==> (?M'.
              interpretation (fns,preds) M' /\
              Dom M' = D /\
              (!s.
                   functions s SUBSET fns /\ predicates s SUBSET preds
                   ==> (M' satisfies s) = (M satisfies s)))) [1]
proof
  !D fns preds (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
      ~(Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) = {})
      ==> Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) SUBSET
          D
      ==> interpretation (fns,preds)
          (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      ==> (?M'.
               interpretation (fns,preds) M' /\
               Dom M' = D /\
               (!s.
                    functions s SUBSET fns /\ predicates s SUBSET preds
                    ==> (M' satisfies s) =
                        ((M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                         s))) [2]
  proof
    let D be A->bool;
    let fns preds be num#num->bool;
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    assume ~(Dom M = {}) [3];
    assume Dom M SUBSET D [4];
    assume interpretation (fns,preds) M [5];
    !i.
    (\x. if x IN Dom M then x else @z. z IN Dom M) = i
    ==> (?M'.
       interpretation (fns,preds) M' /\
       Dom M' = D /\
       (!s.
            functions s SUBSET fns /\ predicates s SUBSET preds
            ==> (M' satisfies s) = (M satisfies s))) [6]
    proof
      let i be A->A;
      assume (\x. if x IN Dom M then x else @z. z IN Dom M) = i [7];
      !M'.
          D,
          (\f args. Fun M f (MAP i args)),
          (\P args. Pred M P (MAP i args)) =
          M'
          ==> (?M'.
                   interpretation (fns,preds) M' /\
                   Dom M' = D /\
                   (!s.
                        functions s SUBSET fns /\
                        predicates s SUBSET preds
                        ==> (M' satisfies s) = (M satisfies s))) [8]
      proof
        let M' be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
        assume D,
               (\f args. Fun M f (MAP i args)),
               (\P args. Pred M P (MAP i args)) =
               M' [9];
        !x. i x IN Dom M [10]
        proof
          let x be A;
          ~(x IN Dom M) ==> (@z. z IN Dom M) IN Dom M [11]
          proof
            assume ~(x IN Dom M) [12];
            ~(Dom M = {}) ==> (?z. z IN Dom M) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; NOT_FORALL_THM]),5,4,7,9,12;
            ?z. z IN Dom M [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(Dom(M) = ({}:A->bool))")),5,4,3,7,9,12,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),5,4,3,7,9,12,14;
          (if x IN Dom M then x else @z. z IN Dom M) IN Dom M [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (COND_CASES_TAC),5,4,3,7,9,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXPAND_TAC "i"),5,4,3,7,9,15;
        (!x. i x IN Dom M)
        ==> interpretation (fns,preds) M' /\
            Dom M' = D /\
            (!s.
                 functions s SUBSET fns /\ predicates s SUBSET preds
                 ==> (M' satisfies s) = (M satisfies s)) [16]
        proof
          assume !x. i x IN Dom M [17];
          Dom
          (D,
           (\f args. Fun M f (MAP i args)),
           (\P args. Pred M P (MAP i args))) =
          D [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [Dom_DEF]),5,4,3,7,9,17;
          Dom M' = D [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),5,4,3,7,9,17,18;
          Dom M' = D
          ==> interpretation (fns,preds) M' /\
              (!s.
                   functions s SUBSET fns /\ predicates s SUBSET preds
                   ==> (M' satisfies s) = (M satisfies s)) [20]
          proof
            assume Dom M' = D [21];
            !f l.
                ALL (\x. x IN D) l
                ==> f,LENGTH l IN fns
                ==> (!f l.
                         f,LENGTH l IN fns /\ ALL (\x. x IN Dom M) l
                         ==> Fun M f l IN Dom M)
                ==> Fun M f (MAP i l) IN D [22]
            proof
              let f be num;
              let l be (A)list;
              assume ALL (\x. x IN D) l [23];
              assume f,LENGTH l IN fns [24];
              assume !f l.
                         f,LENGTH l IN fns /\ ALL (\x. x IN Dom M) l
                         ==> Fun M f l IN Dom M [25];
              !x. (\x. x IN D) x ==> ((\x. x IN Dom M) o i) x [26]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [o_THM])),5,4,3,7,9,17,21,25,24;
              ALL (\x. x IN D) l ==> ALL ((\x. x IN Dom M) o i) l [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_ALL),5,4,3,7,9,17,21,25,24,26;
              ALL (\x. x IN D) l ==> ALL (\x. x IN Dom M) (MAP i l) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),5,4,3,7,9,17,21,25,24,27;
              ALL (\x. x IN Dom M) (MAP i l) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ALL (\\x:A. x IN D) l")),5,4,3,7,9,17,21,25,24,23,28;
              f,LENGTH (MAP i l) IN fns /\
              ALL (\x. x IN Dom M) (MAP i l) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH_MAP]),5,4,3,7,9,17,21,25,24,23,29;
              Fun M f (MAP i l) IN Dom M [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,7,9,17,21,25,24,23,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [SUBSET]))),5,4,3,7,9,17,21,25,24,23,31;
            (!f l.
                 f,LENGTH l IN fns /\ ALL (\x. x IN Dom M) l
                 ==> Fun M f l IN Dom M)
            ==> (!f l.
                     f,LENGTH l IN fns /\ ALL (\x. x IN D) l
                     ==> Fun M f (MAP i l) IN D) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,7,9,17,21,22;
            (!f l.
                 f,LENGTH l IN fns /\ ALL (\x. x IN Dom M) l
                 ==> Fun M f l IN Dom M)
            ==> (!f l.
                     f,LENGTH l IN fns /\ ALL (\x. x IN D) l
                     ==> Fun
                         (D,
                          (\f args. Fun M f (MAP i args)),
                          (\P args. Pred M P (MAP i args)))
                         f
                         l IN
                         D) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Fun_DEF]),5,4,3,7,9,17,21,32;
            (!f l.
                 f,LENGTH l IN fns /\ ALL (\x. x IN Dom M) l
                 ==> Fun M f l IN Dom M)
            ==> (!f l.
                     f,LENGTH l IN fns /\ ALL (\x. x IN D) l
                     ==> Fun M' f l IN D) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),5,4,3,7,9,17,21,33;
            (!f l.
                 f,LENGTH l IN fns /\ ALL (\x. x IN Dom M) l
                 ==> Fun M f l IN Dom M)
            ==> interpretation (fns,preds) M' [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [interpretation]),5,4,3,7,9,17,21,34;
            interpretation (fns,preds) M' [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [interpretation]))),5,4,3,7,9,17,21,35;
            !P args.
                ALL
                (\t.
                     functions_term t SUBSET fns
                     ==> (!v. i (termval M' v t) = termval M (i o v) t))
                args
                ==> functions_term (Fn P args) SUBSET fns
                ==> (!v.
                         i (Fun M P (MAP (i o termval M' v) args)) =
                         Fun M P (MAP (termval M (i o v)) args)) [37]
            proof
              let P be num;
              let args be (term)list;
              (!x.
                   MEM x args
                   ==> (!x'. x' IN functions_term x ==> x' IN fns)
                   ==> (!v. i (termval M' v x) = termval M (i o v) x))
              ==> (!x.
                       x = P,LENGTH args \/
                       (?x'.
                            x IN x' /\ MEM x' (MAP functions_term args))
                       ==> x IN fns)
              ==> (!v.
                       i (Fun M P (MAP (i o termval M' v) args)) =
                       Fun M P (MAP (termval M (i o v)) args)) [38]
              proof
                assume !x.
                           MEM x args
                           ==> (!x'.
                                    x' IN functions_term x
                                    ==> x' IN fns)
                           ==> (!v.
                                    i (termval M' v x) =
                                    termval M (i o v) x) [39];
                (!x.
                     x = P,LENGTH args \/
                     (?x'. x IN x' /\ MEM x' (MAP functions_term args))
                     ==> x IN fns)
                ==> (!v.
                         i (Fun M P (MAP (i o termval M' v) args)) =
                         Fun M P (MAP (termval M (i o v)) args)) [40]
                proof
                  assume !x.
                             x = P,LENGTH args \/
                             (?x'.
                                  x IN x' /\
                                  MEM x' (MAP functions_term args))
                             ==> x IN fns [41];
                  P,LENGTH args IN fns [42]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,7,9,17,21,39,41;
                  P,LENGTH args IN fns
                  ==> (!v.
                           i (Fun M P (MAP (i o termval M' v) args)) =
                           Fun M P (MAP (termval M (i o v)) args)) [43]
                  proof
                    assume P,LENGTH args IN fns [44];
                    !t.
                        MEM t args
                        ==> (!x. x IN functions_term t ==> x IN fns) [45]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM_MAP]),5,4,3,7,9,17,21,39,41,44;
                    !t. MEM t args ==> functions_term t SUBSET fns [46]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),5,4,3,7,9,17,21,39,41,44,45;
                    (!t. MEM t args ==> functions_term t SUBSET fns)
                    ==> (!v.
                             i (Fun M P (MAP (i o termval M' v) args)) =
                             Fun M P (MAP (termval M (i o v)) args)) [47]
                    proof
                      assume !t.
                                 MEM t args
                                 ==> functions_term t SUBSET fns [48];
                      !t.
                          MEM t args
                          ==> (!v.
                                   i (termval M' v t) =
                                   termval M (i o v) t) [49]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),5,4,3,7,9,17,21,39,41,44,48;
                      (!t.
                           MEM t args
                           ==> (!v.
                                    i (termval M' v t) =
                                    termval M (i o v) t))
                      ==> (!v.
                               i
                               (Fun M P (MAP (i o termval M' v) args)) =
                               Fun M P (MAP (termval M (i o v)) args)) [50]
                      proof
                        assume !t.
                                   MEM t args
                                   ==> (!v.
                                            i (termval M' v t) =
                                            termval M (i o v) t) [51];
                        !v.
                            i (Fun M P (MAP (i o termval M' v) args)) =
                            Fun M P (MAP (termval M (i o v)) args) [52]
                        proof
                          let v be num->A;
                          !x.
                              (?x'.
                                   MEM x' args /\
                                   x = i (termval M' v x'))
                              ==> x IN Dom M [53]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,7,9,17,21,39,41,44,48,51;
                          !x.
                              MEM x (MAP (i o termval M' v) args)
                              ==> x IN Dom M [54]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEM_MAP; o_THM]),5,4,3,7,9,17,21,39,41,44,48,51,53;
                          ALL (\x. x IN Dom M)
                          (MAP (i o termval M' v) args) [55]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),5,4,3,7,9,17,21,39,41,44,48,51,54;
                          P,LENGTH (MAP (i o termval M' v) args) IN fns /\
                          ALL (\x. x IN Dom M)
                          (MAP (i o termval M' v) args) [56]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH_MAP]),5,4,3,7,9,17,21,39,41,44,48,51,55;
                          Fun M P (MAP (i o termval M' v) args) IN
                          Dom M [57]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (GEN_REWRITE_RULE I [interpretation]))),5,4,3,7,9,17,21,39,41,44,48,51,56;
                          (\x.
                               if x IN Dom M then x else @z. z IN Dom M)
                          (Fun M P (MAP (i o termval M' v) args)) =
                          Fun M P (MAP (i o termval M' v) args) [58] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "Fun M P (MAP ((i:A->A) o termval M' (v:num->A)) args) IN\n                    Dom(M)")
  (fun th -> REWRITE_TAC [th]))),5,4,3,7,9,17,21,39,41,44,48,51,57;
                          i (Fun M P (MAP (i o termval M' v) args)) =
                          Fun M P (MAP (i o termval M' v) args) [59]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV RATOR_CONV) [SYM th])),5,4,3,7,9,17,21,39,41,44,48,51,58;
                          !x.
                              MEM x args
                              ==> i (termval M' v x) =
                                  termval M (i o v) x [60]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,7,9,17,21,39,41,44,48,51;
                          ALL
                          (\x.
                               (i o termval M' v) x =
                               termval M (i o v) x)
                          args [61]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM; o_THM]),5,4,3,7,9,17,21,39,41,44,48,51,60;
                          MAP (i o termval M' v) args =
                          MAP (termval M (i o v)) args [62]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MAP_EQ),5,4,3,7,9,17,21,39,41,44,48,51,61;
                          Fun M P (MAP (i o termval M' v) args) =
                          Fun M P (MAP (termval M (i o v)) args) [63]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,7,9,17,21,39,41,44,48,51,62;
                          i (Fun M P (MAP (i o termval M' v) args)) =
                          Fun M P (MAP (i o termval M' v) args) /\
                          Fun M P (MAP (i o termval M' v) args) =
                          Fun M P (MAP (termval M (i o v)) args) [64]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,17,21,39,41,44,48,51,59,63;
                          ?y.
                              i (Fun M P (MAP (i o termval M' v) args)) =
                              y /\
                              y =
                              Fun M P (MAP (termval M (i o v)) args) [65]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "Fun M P (MAP ((i:A->A) o termval M' (v:num->A)) args)")),5,4,3,7,9,17,21,39,41,44,48,51,64;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),5,4,3,7,9,17,21,39,41,44,48,51,65;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:num->A")),5,4,3,7,9,17,21,39,41,44,48,51,52;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!t. MEM t args\n          ==> !v:num->A. (i:A->A) (termval M' v t) = termval M (i o v) t")
  ASSUME_TAC),5,4,3,7,9,17,21,39,41,44,48,49,50;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!t. MEM t args ==> functions_term t SUBSET fns")
  ASSUME_TAC),5,4,3,7,9,17,21,39,41,44,46,47;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(P:num,LENGTH(args:term list)) IN fns") ASSUME_TAC),5,4,3,7,9,17,21,39,41,42,43;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,7,9,17,21,39,40;
              ALL
              (\t.
                   (!x. x IN functions_term t ==> x IN fns)
                   ==> (!v. i (termval M' v t) = termval M (i o v) t))
              args
              ==> (!x.
                       x = P,LENGTH args \/
                       EX (\s. x IN s) (MAP functions_term args)
                       ==> x IN fns)
              ==> (!v.
                       i (Fun M P (MAP (i o termval M' v) args)) =
                       Fun M P (MAP (termval M (i o v)) args)) [66]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EX_MEM; GSYM ALL_MEM]),5,4,3,7,9,17,21,38;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [functions_term; SUBSET; IN_LIST_UNION; IN_INSERT]),5,4,3,7,9,17,21,66;
            !s l.
                ALL
                (\t.
                     functions_term t SUBSET fns
                     ==> (!v. i (termval M' v t) = termval M (i o v) t))
                l
                ==> functions_term (Fn s l) SUBSET fns
                ==> (!v.
                         i (Fun M s (MAP (i o termval M' v) l)) =
                         Fun M s (MAP (termval M (i o v)) l)) [67]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "P:num"; parse_term "args:term list"]),5,4,3,7,9,17,21,37;
            !s l.
                ALL
                (\t.
                     functions_term t SUBSET fns
                     ==> (!v. i (termval M' v t) = termval M (i o v) t))
                l
                ==> functions_term (Fn s l) SUBSET fns
                ==> (!v.
                         i (Fun M s (MAP i (MAP (termval M' v) l))) =
                         Fun M s (MAP (termval M (i o v)) l)) [68]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MAP_o]),5,4,3,7,9,17,21,67;
            !s l.
                ALL
                (\t.
                     functions_term t SUBSET fns
                     ==> (!v.
                              i
                              (termval
                               (D,
                                (\f args. Fun M f (MAP i args)),
                                (\P args. Pred M P (MAP i args)))
                               v
                              t) =
                              termval M (i o v) t))
                l
                ==> functions_term (Fn s l) SUBSET fns
                ==> (!v.
                         i
                         (Fun M s
                         (MAP i
                         (MAP
                          (termval
                           (D,
                            (\f args. Fun M f (MAP i args)),
                            (\P args. Pred M P (MAP i args)))
                          v)
                         l))) =
                         Fun M s (MAP (termval M (i o v)) l)) [69]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,9,17,21,68;
            !s l.
                ALL
                (\t.
                     functions_term t SUBSET fns
                     ==> (!v.
                              i
                              (termval
                               (D,
                                (\f args. Fun M f (MAP i args)),
                                (\P args. Pred M P (MAP i args)))
                               v
                              t) =
                              termval M (i o v) t))
                l
                ==> functions_term (Fn s l) SUBSET fns
                ==> (!v.
                         i
                         (Fun
                          (D,
                           (\f args. Fun M f (MAP i args)),
                           (\P args. Pred M P (MAP i args)))
                          s
                         (MAP
                          (termval
                           (D,
                            (\f args. Fun M f (MAP i args)),
                            (\P args. Pred M P (MAP i args)))
                          v)
                         l)) =
                         Fun M s (MAP (termval M (i o v)) l)) [70]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Fun_DEF]),5,4,3,7,9,17,21,69;
            !s l.
                ALL
                (\t.
                     functions_term t SUBSET fns
                     ==> (!v. i (termval M' v t) = termval M (i o v) t))
                l
                ==> functions_term (Fn s l) SUBSET fns
                ==> (!v.
                         i (Fun M' s (MAP (termval M' v) l)) =
                         Fun M s (MAP (termval M (i o v)) l)) [71]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),5,4,3,7,9,17,21,70;
            (!v.
                 functions_term (V v) SUBSET fns
                 ==> (!v'.
                          i (termval M' v' (V v)) =
                          termval M (i o v') (V v))) /\
            (!s l.
                 ALL
                 (\t.
                      functions_term t SUBSET fns
                      ==> (!v.
                               i (termval M' v t) = termval M (i o v) t))
                 l
                 ==> functions_term (Fn s l) SUBSET fns
                 ==> (!v.
                          i (termval M' v (Fn s l)) =
                          termval M (i o v) (Fn s l))) [72]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [termval; o_THM]),5,4,3,7,9,17,21,71;
            !t.
                functions_term t SUBSET fns
                ==> (!v. i (termval M' v t) = termval M (i o v) t) [73]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC term_INDUCT),5,4,3,7,9,17,21,72;
            (!t.
                 functions_term t SUBSET fns
                 ==> (!v. i (termval M' v t) = termval M (i o v) t))
            ==> (!s.
                     functions s SUBSET fns /\
                     predicates s SUBSET preds
                     ==> (M' satisfies s) = (M satisfies s)) [74]
            proof
              assume !t.
                         functions_term t SUBSET fns
                         ==> (!v.
                                  i (termval M' v t) =
                                  termval M (i o v) t) [75];
              !a0 v a1.
                  (!x.
                       (?x'.
                            x IN x' /\
                            (?x. MEM x a1 /\ x' = functions_term x))
                       ==> x IN fns)
                  ==> Pred M' a0 (MAP (termval M' v) a1) =
                      Pred M a0 (MAP (termval M (i o v)) a1) [76]
              proof
                let a0 be num;
                let v be num->A;
                let a1 be (term)list;
                assume !x.
                           (?x'.
                                x IN x' /\
                                (?x. MEM x a1 /\ x' = functions_term x))
                           ==> x IN fns [77];
                !x.
                    MEM x a1
                    ==> i (termval M' v x) = termval M (i o v) x [78]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),5,4,3,7,9,17,21,75,77;
                !x.
                    MEM x a1
                    ==> (i o termval M' v) x = termval M (i o v) x [79]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),5,4,3,7,9,17,21,75,77,78;
                ALL (\x. (i o termval M' v) x = termval M (i o v) x) a1 [80]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),5,4,3,7,9,17,21,75,77,79;
                MAP (i o termval M' v) a1 = MAP (termval M (i o v)) a1 [81]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MAP_EQ),5,4,3,7,9,17,21,75,77,80;
                MAP i (MAP (termval M' v) a1) =
                MAP (termval M (i o v)) a1 [82]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MAP_o]),5,4,3,7,9,17,21,75,77,81;
                Pred M a0 (MAP i (MAP (termval M' v) a1)) =
                Pred M a0 (MAP (termval M (i o v)) a1) [83]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,7,9,17,21,75,77,82;
                Pred M a0
                (MAP i
                (MAP
                 (termval
                  (D,
                   (\f args. Fun M f (MAP i args)),
                   (\P args. Pred M P (MAP i args)))
                 v)
                a1)) =
                Pred M a0 (MAP (termval M (i o v)) a1) [84]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,9,17,21,75,77,83;
                Pred
                (D,
                 (\f args. Fun M f (MAP i args)),
                 (\P args. Pred M P (MAP i args)))
                a0
                (MAP
                 (termval
                  (D,
                   (\f args. Fun M f (MAP i args)),
                   (\P args. Pred M P (MAP i args)))
                 v)
                a1) =
                Pred M a0 (MAP (termval M (i o v)) a1) [85]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Pred_DEF]),5,4,3,7,9,17,21,75,77,84;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),5,4,3,7,9,17,21,75,77,85;
              !a0 a1.
                  (!x.
                       (?x'.
                            x IN x' /\
                            (?x. MEM x a1 /\ x' = functions_term x))
                       ==> x IN fns)
                  ==> (!v.
                           Pred M' a0 (MAP (termval M' v) a1) =
                           Pred M a0 (MAP (termval M (i o v)) a1)) [86]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,7,9,17,21,75,76;
              !a0 a1.
                  LIST_UNION (MAP functions_term a1) SUBSET fns
                  ==> (!v.
                           Pred M' a0 (MAP (termval M' v) a1) =
                           Pred M a0 (MAP (termval M (i o v)) a1)) [87]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_LIST_UNION; GSYM EX_MEM; MEM_MAP]),5,4,3,7,9,17,21,75,86;
              !a0 a1.
                  ((!x. x IN functions_form a0 ==> x IN fns)
                   ==> (!v. holds M' v a0 = holds M (i o v) a0)) /\
                  ((!x. x IN functions_form a1 ==> x IN fns)
                   ==> (!v. holds M' v a1 = holds M (i o v) a1))
                  ==> (!x.
                           x IN functions_form a0 \/
                           x IN functions_form a1
                           ==> x IN fns)
                  ==> (!v.
                           (holds M' v a0 ==> holds M' v a1) =
                           (holds M (i o v) a0 ==> holds M (i o v) a1)) [88]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),5,4,3,7,9,17,21,75;
              !a0 a1.
                  (functions_form a0 SUBSET fns
                   ==> (!v. holds M' v a0 = holds M (i o v) a0)) /\
                  (functions_form a1 SUBSET fns
                   ==> (!v. holds M' v a1 = holds M (i o v) a1))
                  ==> functions_form a0 UNION functions_form a1 SUBSET
                      fns
                  ==> (!v.
                           (holds M' v a0 ==> holds M' v a1) =
                           (holds M (i o v) a0 ==> holds M (i o v) a1)) [89]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNION]),5,4,3,7,9,17,21,75,88;
              !x p.
                  (functions_form p SUBSET fns
                   ==> (!v. holds M' v p = holds M (i o v) p))
                  ==> functions_form p SUBSET fns
                  ==> (!v.
                           (!a.
                                a IN Dom M'
                                ==> holds M' (valmod (x,a) v) p) =
                           (!a.
                                a IN Dom M
                                ==> holds M (valmod (x,a) (i o v)) p)) [90]
              proof
                let x be num;
                let p be form;
                functions_form p SUBSET fns
                ==> (functions_form p SUBSET fns
                     ==> (!v. holds M' v p = holds M (i o v) p))
                ==> (!v.
                         (!a.
                              a IN Dom M'
                              ==> holds M' (valmod (x,a) v) p) =
                         (!a.
                              a IN Dom M
                              ==> holds M (valmod (x,a) (i o v)) p)) [91]
                proof
                  assume functions_form p SUBSET fns [92];
                  (!v. holds M' v p = holds M (i o v) p)
                  ==> (!v.
                           (!a. a IN D ==> holds M' (valmod (x,a) v) p) =
                           (!a.
                                a IN Dom M
                                ==> holds M (valmod (x,a) (i o v)) p)) [93]
                  proof
                    assume !v. holds M' v p = holds M (i o v) p [94];
                    !v.
                        (!a. a IN D ==> holds M (i o valmod (x,a) v) p) =
                        (!a.
                             a IN Dom M
                             ==> holds M (valmod (x,a) (i o v)) p) [95]
                    proof
                      let v be num->A;
                      !a x'.
                          (i o valmod (x,a) v) x' =
                          valmod (x,i a) (i o v) x' [96]
                      proof
                        let a be A;
                        let x' be num;
                        x' = x
                        ==> (i o (\y. if y = x then a else v y)) x' =
                            i a [97]
                        proof
                          assume x' = x [98];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [o_THM]),5,4,3,7,9,17,21,75,92,94,98;
                        ~(x' = x)
                        ==> (i o (\y. if y = x then a else v y)) x' =
                            (i o v) x' [99]
                        proof
                          assume ~(x' = x) [100];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [o_THM]),5,4,3,7,9,17,21,75,92,94,100;
                        (i o (\y. if y = x then a else v y)) x' =
                        (if x' = x then i a else (i o v) x') [101]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,7,9,17,21,75,92,94,97,99;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),5,4,3,7,9,17,21,75,92,94,101;
                      !a. i o valmod (x,a) v = valmod (x,i a) (i o v) [102]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),5,4,3,7,9,17,21,75,92,94,96;
                      !x.
                          x IN Dom M
                          ==> (if x IN Dom M then x else @z. z IN Dom M) =
                              x [103]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),5,4,3,7,9,17,21,75,92,94;
                      !x. x IN Dom M ==> i x = x [104]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "i"),5,4,3,7,9,17,21,75,92,94,103;
                      (!x. x IN Dom M ==> i x = x)
                      ==> (!a.
                               a IN D
                               ==> holds M (valmod (x,i a) (i o v)) p) =
                          (!a.
                               a IN Dom M
                               ==> holds M (valmod (x,a) (i o v)) p) [105]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),5,4,3,7,9,17,21,75,92,94;
                      (!a.
                           a IN D
                           ==> holds M (valmod (x,i a) (i o v)) p) =
                      (!a.
                           a IN Dom M
                           ==> holds M (valmod (x,a) (i o v)) p) [106]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x:A. x IN Dom(M) ==> (i x = x)") MP_TAC),5,4,3,7,9,17,21,75,92,94,104,105;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!a. i o valmod (x,a) (v:num->A) = valmod (x,i(a)) ((i:A->A) o v)")
  (fun th -> REWRITE_TAC [th])),5,4,3,7,9,17,21,75,92,94,102,106;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,9,17,21,75,92,94,95;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,9,17,21,75,92,93;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),5,4,3,7,9,17,21,75,91;
              !a0 a1.
                  (functions_form a1 SUBSET fns
                   ==> (!v. holds M' v a1 = holds M (i o v) a1))
                  ==> functions_form a1 SUBSET fns
                  ==> (!v.
                           (!a.
                                a IN Dom M'
                                ==> holds M' (valmod (a0,a) v) a1) =
                           (!a.
                                a IN Dom M
                                ==> holds M (valmod (a0,a) (i o v)) a1)) [107]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "p:form"]),5,4,3,7,9,17,21,75,90;
              (!a0 a1.
                   LIST_UNION (MAP functions_term a1) SUBSET fns
                   ==> (!v.
                            Pred M' a0 (MAP (termval M' v) a1) =
                            Pred M a0 (MAP (termval M (i o v)) a1))) /\
              (!a0 a1.
                   (functions_form a0 SUBSET fns
                    ==> (!v. holds M' v a0 = holds M (i o v) a0)) /\
                   (functions_form a1 SUBSET fns
                    ==> (!v. holds M' v a1 = holds M (i o v) a1))
                   ==> functions_form a0 UNION functions_form a1 SUBSET
                       fns
                   ==> (!v.
                            (holds M' v a0 ==> holds M' v a1) =
                            (holds M (i o v) a0 ==> holds M (i o v) a1))) /\
              (!a0 a1.
                   (functions_form a1 SUBSET fns
                    ==> (!v. holds M' v a1 = holds M (i o v) a1))
                   ==> functions_form a1 SUBSET fns
                   ==> (!v.
                            (!a.
                                 a IN Dom M'
                                 ==> holds M' (valmod (a0,a) v) a1) =
                            (!a.
                                 a IN Dom M
                                 ==> holds M (valmod (a0,a) (i o v)) a1))) [108]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),5,4,3,7,9,17,21,75,87,89,107;
              (functions_form False SUBSET fns
               ==> (!v. holds M' v False = holds M (i o v) False)) /\
              (!a0 a1.
                   functions_form (Atom a0 a1) SUBSET fns
                   ==> (!v.
                            holds M' v (Atom a0 a1) =
                            holds M (i o v) (Atom a0 a1))) /\
              (!a0 a1.
                   (functions_form a0 SUBSET fns
                    ==> (!v. holds M' v a0 = holds M (i o v) a0)) /\
                   (functions_form a1 SUBSET fns
                    ==> (!v. holds M' v a1 = holds M (i o v) a1))
                   ==> functions_form (a0 --> a1) SUBSET fns
                   ==> (!v.
                            holds M' v (a0 --> a1) =
                            holds M (i o v) (a0 --> a1))) /\
              (!a0 a1.
                   (functions_form a1 SUBSET fns
                    ==> (!v. holds M' v a1 = holds M (i o v) a1))
                   ==> functions_form (!! a0 a1) SUBSET fns
                   ==> (!v.
                            holds M' v (!! a0 a1) =
                            holds M (i o v) (!! a0 a1))) [109]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds; functions_form]),5,4,3,7,9,17,21,75,108;
              !p.
                  functions_form p SUBSET fns
                  ==> (!v. holds M' v p = holds M (i o v) p) [110]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC form_INDUCTION),5,4,3,7,9,17,21,75,109;
              (!p.
                   functions_form p SUBSET fns
                   ==> (!v. holds M' v p = holds M (i o v) p))
              ==> (!s.
                       functions s SUBSET fns /\
                       predicates s SUBSET preds
                       ==> (M' satisfies s) = (M satisfies s)) [111]
              proof
                assume !p.
                           functions_form p SUBSET fns
                           ==> (!v. holds M' v p = holds M (i o v) p) [112];
                !s.
                    functions s SUBSET fns /\ predicates s SUBSET preds
                    ==> (M' satisfies s) = (M satisfies s) [113]
                proof
                  let s be form->bool;
                  predicates s SUBSET preds
                  ==> functions s SUBSET fns
                  ==> (M' satisfies s) = (M satisfies s) [114]
                  proof
                    assume predicates s SUBSET preds [115];
                    assume functions s SUBSET fns [116];
                    !p.
                        (\p.
                             !v.
                                 (!x. v x IN D) /\ p IN s
                                 ==> holds M' v p)
                        p =
                        (\p.
                             !v.
                                 (!x. v x IN Dom M) /\ p IN s
                                 ==> holds M v p)
                        p [117]
                    proof
                      let p be form;
                      p IN s
                      ==> (\p.
                               !v.
                                   (!x. v x IN D) /\ p IN s
                                   ==> holds M' v p)
                          p =
                          (\p.
                               !v.
                                   (!x. v x IN Dom M) /\ p IN s
                                   ==> holds M v p)
                          p [118]
                      proof
                        assume p IN s [119];
                        (!x.
                             (?t.
                                  (?f. f IN s /\ t = functions_form f) /\
                                  x IN t)
                             ==> x IN fns)
                        ==> (!x. x IN functions_form p ==> x IN fns) [120]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,7,9,17,21,75,112,115,119;
                        functions s SUBSET fns
                        ==> functions_form p SUBSET fns [121]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [functions; SUBSET; IN_UNIONS; IN_ELIM_THM]),5,4,3,7,9,17,21,75,112,115,119,120;
                        functions_form p SUBSET fns [122]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "functions s SUBSET fns")),5,4,3,7,9,17,21,75,112,116,115,119,121;
                        functions_form p SUBSET fns
                        ==> (!v. (!x. v x IN D) ==> holds M' v p) =
                            (!v. (!x. v x IN Dom M) ==> holds M v p) [123]
                        proof
                          assume functions_form p SUBSET fns [124];
                          (!v. (!x. v x IN D) ==> holds M (i o v) p)
                          ==> (!v. (!x. v x IN Dom M) ==> holds M v p) [125]
                          proof
                            assume !v.
                                       (!x. v x IN D)
                                       ==> holds M (i o v) p [126];
                            !v. (!x. v x IN Dom M) ==> holds M v p [127]
                            proof
                              let v be num->A;
                              (!x. v x IN Dom M) ==> holds M v p [128]
                              proof
                                assume !x. v x IN Dom M [129];
                                !x.
                                    v x =
                                    (if v x IN Dom M
                                     then v x
                                     else @z. z IN Dom M) [130]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,7,9,17,21,75,112,116,115,119,124,126,129;
                                v =
                                (\x.
                                     if x IN Dom M
                                     then x
                                     else @z. z IN Dom M) o
                                v [131]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM]),5,4,3,7,9,17,21,75,112,116,115,119,124,126,129,130;
                                v = i o v [132]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "i"),5,4,3,7,9,17,21,75,112,116,115,119,124,126,129,131;
                                holds M (i o v) p [133]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),5,4,3,7,9,17,21,75,112,116,115,119,124,126,129;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "v:num->A = i o v") SUBST1_TAC),5,4,3,7,9,17,21,75,112,116,115,119,124,126,129,132,133;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,7,9,17,21,75,112,116,115,119,124,126,128;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:num->A")),5,4,3,7,9,17,21,75,112,116,115,119,124,126,127;
                          (!v. (!x. v x IN Dom M) ==> holds M v p)
                          ==> (!v.
                                   (!x. v x IN D) ==> holds M (i o v) p) [134]
                          proof
                            assume !v.
                                       (!x. v x IN Dom M)
                                       ==> holds M v p [135];
                            !v. (!x. v x IN D) ==> holds M (i o v) p [136]
                            proof
                              let v be num->A;
                              (!x. v x IN D) ==> holds M (i o v) p [137]
                              proof
                                assume !x. v x IN D [138];
                                !x. (i o v) x IN Dom M [139]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [o_THM]),5,4,3,7,9,17,21,75,112,116,115,119,124,135,138;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,7,9,17,21,75,112,116,115,119,124,135,138,139;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,7,9,17,21,75,112,116,115,119,124,135,137;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:num->A")),5,4,3,7,9,17,21,75,112,116,115,119,124,135,136;
                          (!v. (!x. v x IN D) ==> holds M (i o v) p) =
                          (!v. (!x. v x IN Dom M) ==> holds M v p) [140]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),5,4,3,7,9,17,21,75,112,116,115,119,124,125,134;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),5,4,3,7,9,17,21,75,112,116,115,119,124,140;
                        (!v. (!x. v x IN D) ==> holds M' v p) =
                        (!v. (!x. v x IN Dom M) ==> holds M v p) [141]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "functions_form p SUBSET fns") ASSUME_TAC),5,4,3,7,9,17,21,75,112,116,115,119,122,123;
                      qed
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),5,4,3,7,9,17,21,75,112,116,115,119,141;
                      ~(p IN s)
                      ==> (\p.
                               !v.
                                   (!x. v x IN D) /\ p IN s
                                   ==> holds M' v p)
                          p =
                          (\p.
                               !v.
                                   (!x. v x IN Dom M) /\ p IN s
                                   ==> holds M v p)
                          p [142]
                      proof
                        assume ~(p IN s) [143];
                      qed
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),5,4,3,7,9,17,21,75,112,116,115,143;
                    qed
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p:form IN s"))),5,4,3,7,9,17,21,75,112,116,115,118,142;
                    !x.
                        (\p.
                             !v.
                                 (!x. v x IN D) /\ p IN s
                                 ==> holds M' v p)
                        x =
                        (\p.
                             !v.
                                 (!x. v x IN Dom M) /\ p IN s
                                 ==> holds M v p)
                        x [144]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:form"))),5,4,3,7,9,17,21,75,112,116,115,117;
                    (\p. !v. (!x. v x IN D) /\ p IN s ==> holds M' v p) =
                    (\p.
                         !v.
                             (!x. v x IN Dom M) /\ p IN s
                             ==> holds M v p) [145]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),5,4,3,7,9,17,21,75,112,116,115,144;
                    (!p v. (!x. v x IN D) /\ p IN s ==> holds M' v p) =
                    (!p v.
                         (!x. v x IN Dom M) /\ p IN s ==> holds M v p) [146]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,7,9,17,21,75,112,116,115,145;
                    (!v p. (!x. v x IN D) /\ p IN s ==> holds M' v p) =
                    (!v p.
                         (!x. v x IN Dom M) /\ p IN s ==> holds M v p) [147]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),5,4,3,7,9,17,21,75,112,116,115,146;
                    (!v p.
                         (!x. v x IN D) /\ p IN s
                         ==> holds
                             (D,
                              (\f args. Fun M f (MAP i args)),
                              (\P args. Pred M P (MAP i args)))
                             v
                             p) =
                    (!v p.
                         (!x. v x IN Dom M) /\ p IN s ==> holds M v p) [148]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,9,17,21,75,112,116,115,147;
                    (!v p.
                         (!x.
                              v x IN
                              Dom
                              (D,
                               (\f args. Fun M f (MAP i args)),
                               (\P args. Pred M P (MAP i args)))) /\
                         p IN s
                         ==> holds
                             (D,
                              (\f args. Fun M f (MAP i args)),
                              (\P args. Pred M P (MAP i args)))
                             v
                             p) =
                    (!v p.
                         (!x. v x IN Dom M) /\ p IN s ==> holds M v p) [149]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),5,4,3,7,9,17,21,75,112,116,115,148;
                    (!v p.
                         (!x. v x IN Dom M') /\ p IN s ==> holds M' v p) =
                    (!v p.
                         (!x. v x IN Dom M) /\ p IN s ==> holds M v p) [150]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),5,4,3,7,9,17,21,75,112,116,115,149;
                    (!v p. valuation M' v /\ p IN s ==> holds M' v p) =
                    (!v p. valuation M v /\ p IN s ==> holds M v p) [151]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),5,4,3,7,9,17,21,75,112,116,115,150;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies]),5,4,3,7,9,17,21,75,112,116,115,151;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,7,9,17,21,75,112,114;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "s:form->bool")),5,4,3,7,9,17,21,75,112,113;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p. functions_form p SUBSET fns\n        ==> !v:num->A. holds M' v p <=> holds M ((i:A->A) o v) p")
  ASSUME_TAC),5,4,3,7,9,17,21,75,110,111;
            !s.
                functions s SUBSET fns /\ predicates s SUBSET preds
                ==> (M' satisfies s) = (M satisfies s) [152] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!t. functions_term t SUBSET fns\n        ==> !v:num->A. (i:A->A) (termval M' v t) = termval M (i o v) t")
  ASSUME_TAC),5,4,3,7,9,17,21,73,74;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,17,21,36,152;
          Dom M' = D /\
          (Dom M' = D
           ==> interpretation (fns,preds) M' /\
               (!s.
                    functions s SUBSET fns /\ predicates s SUBSET preds
                    ==> (M' satisfies s) = (M satisfies s))) [153]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,9,17,19,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "b /\\ (b ==> a /\\ c) ==> a /\\ b /\\ c"))),5,4,3,7,9,17,153;
        interpretation (fns,preds) M' /\
        Dom M' = D /\
        (!s.
             functions s SUBSET fns /\ predicates s SUBSET preds
             ==> (M' satisfies s) = (M satisfies s)) [154]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x. (i:A->A) x IN Dom(M)") ASSUME_TAC),5,4,3,7,9,10,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) EXISTS_TAC fst) dest_exists) snd)),5,4,3,7,9,154;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "M' = (D:A->bool,\n                   (\\f args. Fun(M) f (MAP (i:A->A) args)),\n                   (\\P args. Pred(M) P (MAP i args)))")),5,4,3,7,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABBREV_TAC
  (parse_term "i = \\x. if x IN Dom(M) then x else @z:A. z IN Dom(M)")),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

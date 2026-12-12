(* ========================================================================= *)
(* Refinement of canonical model theorem to consider ground terms only.      *)
(* ========================================================================= *)

let herbase_RULES,herbase_INDUCT,herbase_CASES = new_inductive_definition
  `(~(?c. (c,0) IN fns) ==> herbase fns (V 0)) /\
   (!f l. (f,LENGTH l) IN fns /\ ALL (herbase fns) l
          ==> herbase fns (Fn f l))`;;

(* ------------------------------------------------------------------------- *)
(* Canonical model based on the language of a set of formulas.               *)
(* ------------------------------------------------------------------------- *)

let herbrand = new_definition
  `herbrand (L:(num#num->bool)#(num#num->bool)) M <=>
       (Dom M = herbase (FST L)) /\
       (!f. Fun(M) f = Fn f)`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let HERBRAND_INTERPRETATION = Miz3_inline.prove
 (`!L M. herbrand L M ==> interpretation L M`,
  ("@binding:Logic/herbrand.ml:23:4:HERBRAND_INTERPRETATION:0", {miz|forall L M. herbrand L M ==> interpretation L M
proof
  forall p1 M.
      Dom M = herbase p1 /\ (forall f. Fun M f = Fn f)
      ==> (forall f l.
               f,LENGTH l IN p1 /\ ALL (\x. x IN herbase p1) l
               ==> Fn f l IN herbase p1) [sufficient2]
  proof
    let p1 be num#num->bool;
    let M be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
    assume Dom M = herbase p1 /\ (forall f. Fun M f = Fn f) [hyp];
    let f be num;
    let l be (term)list;
    now [sufficient3]
      assume f,LENGTH l IN p1 [hyp2];
      thus ALL (\x. x IN herbase p1) l ==> Fn f l IN herbase p1
      proof
        ALL (\x. herbase p1 x) l ==> herbase p1 (Fn f l) [sufficient4] by (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV) THEN ASM_SIMP_TAC [herbase_RULES]), hyp, hyp2;
      qed by REWRITE_TAC [IN], sufficient4;
    end;
  qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, sufficient3;
  forall p1 p2 M. herbrand (p1,p2) M ==> interpretation (p1,p2) M [sufficient] by SIMP_TAC [herbrand; interpretation], sufficient2;
qed by GEN_REWRITE_TAC I [FORALL_PAIR_THM], sufficient;
|miz}));;

let HERBASE_FUNCTIONS = Miz3_inline.prove
 (`!fns t. t IN herbase fns ==> (functions_term t) SUBSET fns`,
  ("@binding:Logic/herbrand.ml:32:4:HERBASE_FUNCTIONS:0", {miz|forall fns t. t IN herbase fns ==> functions_term t SUBSET fns
proof
  let fns be num#num->bool;
  forall f l.
      f,LENGTH l IN fns /\ ALL (\t. functions_term t SUBSET fns) l
      ==> (f,LENGTH l) INSERT LIST_UNION (MAP functions_term l) SUBSET
          fns [sufficient3] by (REWRITE_TAC
    [SUBSET; IN_INSERT; IN_LIST_UNION; GSYM ALL_MEM; GSYM EX_MEM; MEM_MAP] THEN MESON_TAC []);
  (~(exists c. c,0 IN fns) ==> functions_term (V 0) SUBSET fns) /\
  (forall f l.
       f,LENGTH l IN fns /\ ALL (\t. functions_term t SUBSET fns) l
       ==> functions_term (Fn f l) SUBSET fns) [sufficient2] by REWRITE_TAC [functions_term; EMPTY_SUBSET], sufficient3;
  forall t. herbase fns t ==> functions_term t SUBSET fns [sufficient] by MATCH_MP_TAC herbase_INDUCT, sufficient2;
qed by REWRITE_TAC [IN], sufficient;
|miz}));;

let HERBASE_NONEMPTY = Miz3_inline.prove
 (`!fns. ?t. t IN herbase fns`,
  ("@binding:Logic/herbrand.ml:40:4:HERBASE_NONEMPTY:0", {miz|forall fns. exists t. t IN herbase fns
proof
  let fns be num#num->bool;
  exists t. herbase fns t [sufficient] by (ONCE_REWRITE_TAC [herbase_CASES] THEN MESON_TAC [ALL; LENGTH]);
qed by REWRITE_TAC [IN], sufficient;
|miz}));;

let HERBRAND_NONEMPTY = Miz3_inline.prove
 (`!L M. herbrand L M ==> ~(Dom M = {})`,
  ("@binding:Logic/herbrand.ml:45:4:HERBRAND_NONEMPTY:0", {miz|!(L:(num#num->bool)#(num#num->bool)) (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
    (herbrand:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (L:(num#num->bool)#(num#num->bool))
    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    ==> ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
          {}) [1]
proof
  !(L:(num#num->bool)#(num#num->bool)) (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
      (!(x:term).
           ((x:term) IN
            (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))) =
           ((x:term) IN
            (herbase:(num#num->bool)->term->bool)
            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
            (L:(num#num->bool)#(num#num->bool))))) /\
      (!(f:num).
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (f:num) =
           (Fn:num->(term)list->term) (f:num))
      ==> ~(!(x:term).
                ~((x:term) IN
                  (herbase:(num#num->bool)->term->bool)
                  ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                  (L:(num#num->bool)#(num#num->bool))))) [2]
    by REWRITE_TAC [NOT_FORALL_THM; HERBASE_NONEMPTY];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [herbrand; Dom_DEF; EXTENSION; NOT_IN_EMPTY]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Mappings between models and propositional valuations.                     *)
(* ------------------------------------------------------------------------- *)

let herbrand_of_prop = new_definition
  `herbrand_of_prop (L:((num#num)->bool)#((num#num)->bool)) (d:form->bool) =
   herbase(FST L),Fn,\p l. d(Atom p l)`;;

let PROP_OF_HERBRAND_OF_PROP = Miz3_inline.prove
 (`!p l. prop_of_model (herbrand_of_prop L d) V (Atom p l) = d (Atom p l)`,
  ("@binding:Logic/herbrand.ml:58:4:PROP_OF_HERBRAND_OF_PROP:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d be form->bool;
forall p l.
    prop_of_model (herbrand_of_prop L d) V (Atom p l) <=> d (Atom p l)
proof
  forall p l.
      d
      (Atom p
      (MAP (termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V) l)) <=>
      d (Atom p l) [sufficient]
  proof
    let p be num;
    let l be (term)list;
    (ALL (\x. termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V x = x) []) [base] by ASM_REWRITE_TAC [ALL];
    now [step]
      let h be term;
      let t be (term)list;
      assume ALL (\x. termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V x = x) t [hyp];
      thus ALL (\x. termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V x = x)
      (CONS h t)
      proof
        forall s l.
            ALL (\t. termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V t = t)
            l
            ==> Fn s
                (MAP (termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V) l) =
                Fn s l [sufficient8]
        proof
          let s be num;
          let l be (term)list;
          assume ALL (\t. termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V t = t) l [hyp2];
          MAP (termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V) l = l [sufficient9] by MATCH_MP_TAC MAP_EQ_DEGEN, hyp2;
        qed by AP_TERM_TAC, sufficient9;
        (forall v.
             termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V (V v) = V v) /\
        (forall s l.
             ALL
             (\t. termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V t = t)
             l
             ==> termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V (Fn s l) =
                 Fn s l) [sufficient7] by REWRITE_TAC [termval; Fun_DEF], sufficient8;
        forall t. termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V t = t [sufficient6] by MATCH_MP_TAC term_INDUCT, sufficient7;
        termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V h = h [sufficient5] by SPEC_TAC (`h:term`, `t:term`), hyp, sufficient6;
      qed by ASM_REWRITE_TAC [ALL], hyp, sufficient5;
    end;
    forall l.
        ALL (\x. termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V x = x)
        l [sufficient4] by LIST_INDUCT_TAC, base, step;
    ALL (\x. termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V x = x) l [sufficient3] by SPEC_TAC (`l:term list`, `l:term list`), sufficient4;
    MAP (termval (herbase (FST L),Fn,(\p l. d (Atom p l))) V) l = l [sufficient2] by MATCH_MP_TAC MAP_EQ_DEGEN, sufficient3;
  qed by REPEAT AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [prop_of_model; herbrand_of_prop; holds; Pred_DEF], sufficient;
|miz}));;

let HOLDS_HERBRAND_OF_PROP = Miz3_inline.prove
 (`!p. qfree p ==> (holds (herbrand_of_prop L d) V p <=> pholds d p)`,
  ("@binding:Logic/herbrand.ml:71:4:HOLDS_HERBRAND_OF_PROP:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d be form->bool;
forall p. qfree p ==> (holds (herbrand_of_prop L d) V p <=> pholds d p)
proof
  let p be form;
  forall a0 a1.
      (qfree a0
       ==> (pholds (prop_of_model (herbrand_of_prop L d) V) a0 <=>
            pholds d a0)) /\
      (qfree a1
       ==> (pholds (prop_of_model (herbrand_of_prop L d) V) a1 <=>
            pholds d a1))
      ==> qfree a0 /\ qfree a1
      ==> (pholds (prop_of_model (herbrand_of_prop L d) V) a0
           ==> pholds (prop_of_model (herbrand_of_prop L d) V) a1 <=>
           pholds d a0 ==> pholds d a1) [sufficient4]
  proof
    let a0 a1 be form;
    assume (qfree a0
     ==> (pholds (prop_of_model (herbrand_of_prop L d) V) a0 <=>
          pholds d a0)) /\
    (qfree a1
     ==> (pholds (prop_of_model (herbrand_of_prop L d) V) a1 <=>
          pholds d a1)) [hyp];
    qfree a0
    ==> (pholds (prop_of_model (herbrand_of_prop L d) V) a0 <=>
         pholds d a0) [part] by MESON_TAC, hyp;
    qfree a1
    ==> (pholds (prop_of_model (herbrand_of_prop L d) V) a1 <=>
         pholds d a1) [part2] by MESON_TAC, hyp;
  qed by (DISCH_THEN (CONJUNCTS_THEN (ANTE_RES_THEN SUBST1_TAC)) THEN REFL_TAC), part, part2;
  (qfree False
   ==> (pholds (prop_of_model (herbrand_of_prop L d) V) False <=>
        pholds d False)) /\
  (forall a0 a1.
       qfree (Atom a0 a1)
       ==> (pholds (prop_of_model (herbrand_of_prop L d) V) (Atom a0 a1) <=>
            pholds d (Atom a0 a1))) /\
  (forall a0 a1.
       (qfree a0
        ==> (pholds (prop_of_model (herbrand_of_prop L d) V) a0 <=>
             pholds d a0)) /\
       (qfree a1
        ==> (pholds (prop_of_model (herbrand_of_prop L d) V) a1 <=>
             pholds d a1))
       ==> qfree (a0 --> a1)
       ==> (pholds (prop_of_model (herbrand_of_prop L d) V) (a0 --> a1) <=>
            pholds d (a0 --> a1))) /\
  (forall a0 a1.
       (qfree a1
        ==> (pholds (prop_of_model (herbrand_of_prop L d) V) a1 <=>
             pholds d a1))
       ==> qfree (!! a0 a1)
       ==> (pholds (prop_of_model (herbrand_of_prop L d) V) (!! a0 a1) <=>
            pholds d (!! a0 a1))) [sufficient3] by REWRITE_TAC [pholds; qfree; PROP_OF_HERBRAND_OF_PROP], sufficient4;
  forall p.
      qfree p
      ==> (pholds (prop_of_model (herbrand_of_prop L d) V) p <=>
           pholds d p) [sufficient2] by MATCH_MP_TAC form_INDUCTION, sufficient3;
  qfree p
  ==> (pholds (prop_of_model (herbrand_of_prop L d) V) p <=> pholds d p) [sufficient] by SPEC_TAC (`p:form`, `p:form`), sufficient2;
qed by DISCH_THEN
  (fun th ->
     then_ (MP_TAC th)
       (REWRITE_TAC [GSYM (MATCH_MP PHOLDS_PROP_OF_MODEL th)])), sufficient;
|miz}));;

let HOLDS_HERBRAND_OF_PROP_GENERAL = Miz3_inline.prove
 (`qfree p ==> (holds (herbrand_of_prop L d) v p <=> pholds d (formsubst v p))`,
  ("@binding:Logic/herbrand.ml:81:4:HOLDS_HERBRAND_OF_PROP_GENERAL:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d be form->bool;
parameter v be num->term;
parameter p be form;
qfree p
==> (holds (herbrand_of_prop L d) v p <=> pholds d (formsubst v p))
proof
  (forall a0 a1.
       prop_of_model (herbrand_of_prop L d) v (Atom a0 a1) <=>
       d (Atom a0 (MAP (termsubst v) a1))) /\
  (forall a0 a1.
       (qfree a0
        ==> (pholds (prop_of_model (herbrand_of_prop L d) v) a0 <=>
             pholds d (formsubst v a0))) /\
       (qfree a1
        ==> (pholds (prop_of_model (herbrand_of_prop L d) v) a1 <=>
             pholds d (formsubst v a1)))
       ==> qfree a0 /\ qfree a1
       ==> (pholds (prop_of_model (herbrand_of_prop L d) v) a0
            ==> pholds (prop_of_model (herbrand_of_prop L d) v) a1 <=>
            pholds d (formsubst v a0) ==> pholds d (formsubst v a1))) [sufficient4]
  proof
    thus forall a0 a1.
        prop_of_model (herbrand_of_prop L d) v (Atom a0 a1) <=>
        d (Atom a0 (MAP (termsubst v) a1))
    proof
      let a0 be num;
      let a1 be (term)list;
      termval (herbase (FST L),Fn,(\p l. d (Atom p l))) v = termsubst v [sufficient10] by (REWRITE_TAC [FUN_EQ_THM] THEN SIMP_TAC [GSYM TERMSUBST_TERMVAL; Fun_DEF]);
      MAP (termval (herbase (FST L),Fn,(\p l. d (Atom p l))) v) =
      MAP (termsubst v) [sufficient9] by AP_TERM_TAC, sufficient10;
      MAP (termval (herbase (FST L),Fn,(\p l. d (Atom p l))) v) a1 =
      MAP (termsubst v) a1 [sufficient8] by AP_THM_TAC, sufficient9;
      Atom a0 (MAP (termval (herbase (FST L),Fn,(\p l. d (Atom p l))) v) a1) =
      Atom a0 (MAP (termsubst v) a1) [sufficient7] by AP_TERM_TAC, sufficient8;
      d
      (Atom a0
      (MAP (termval (herbase (FST L),Fn,(\p l. d (Atom p l))) v) a1)) <=>
      d (Atom a0 (MAP (termsubst v) a1)) [sufficient6] by AP_TERM_TAC, sufficient7;
      Pred (herbase (FST L),Fn,(\p l. d (Atom p l))) a0
      (MAP (termval (herbase (FST L),Fn,(\p l. d (Atom p l))) v) a1) <=>
      d (Atom a0 (MAP (termsubst v) a1)) [sufficient5] by REWRITE_TAC [Pred_DEF], sufficient6;
    qed by REWRITE_TAC [prop_of_model; herbrand_of_prop; holds], sufficient5;
    thus forall a0 a1.
        (qfree a0
         ==> (pholds (prop_of_model (herbrand_of_prop L d) v) a0 <=>
              pholds d (formsubst v a0))) /\
        (qfree a1
         ==> (pholds (prop_of_model (herbrand_of_prop L d) v) a1 <=>
              pholds d (formsubst v a1)))
        ==> qfree a0 /\ qfree a1
        ==> (pholds (prop_of_model (herbrand_of_prop L d) v) a0
             ==> pholds (prop_of_model (herbrand_of_prop L d) v) a1 <=>
             pholds d (formsubst v a0) ==> pholds d (formsubst v a1))
    proof
      let a0 a1 be form;
      assume (qfree a0
       ==> (pholds (prop_of_model (herbrand_of_prop L d) v) a0 <=>
            pholds d (formsubst v a0))) /\
      (qfree a1
       ==> (pholds (prop_of_model (herbrand_of_prop L d) v) a1 <=>
            pholds d (formsubst v a1))) [hyp];
      qfree a0
      ==> (pholds (prop_of_model (herbrand_of_prop L d) v) a0 <=>
           pholds d (formsubst v a0)) [part] by MESON_TAC, hyp;
      qfree a1
      ==> (pholds (prop_of_model (herbrand_of_prop L d) v) a1 <=>
           pholds d (formsubst v a1)) [part2] by MESON_TAC, hyp;
    qed by (DISCH_THEN (CONJUNCTS_THEN (ANTE_RES_THEN SUBST1_TAC)) THEN REFL_TAC), part, part2;
  end;
  (qfree False
   ==> (pholds (prop_of_model (herbrand_of_prop L d) v) False <=>
        pholds d (formsubst v False))) /\
  (forall a0 a1.
       qfree (Atom a0 a1)
       ==> (pholds (prop_of_model (herbrand_of_prop L d) v) (Atom a0 a1) <=>
            pholds d (formsubst v (Atom a0 a1)))) /\
  (forall a0 a1.
       (qfree a0
        ==> (pholds (prop_of_model (herbrand_of_prop L d) v) a0 <=>
             pholds d (formsubst v a0))) /\
       (qfree a1
        ==> (pholds (prop_of_model (herbrand_of_prop L d) v) a1 <=>
             pholds d (formsubst v a1)))
       ==> qfree (a0 --> a1)
       ==> (pholds (prop_of_model (herbrand_of_prop L d) v) (a0 --> a1) <=>
            pholds d (formsubst v (a0 --> a1)))) /\
  (forall a0 a1.
       (qfree a1
        ==> (pholds (prop_of_model (herbrand_of_prop L d) v) a1 <=>
             pholds d (formsubst v a1)))
       ==> qfree (!! a0 a1)
       ==> (pholds (prop_of_model (herbrand_of_prop L d) v) (!! a0 a1) <=>
            pholds d (formsubst v (!! a0 a1)))) [sufficient3] by REWRITE_TAC [formsubst; pholds; qfree; PROP_OF_HERBRAND_OF_PROP], sufficient4;
  forall p.
      qfree p
      ==> (pholds (prop_of_model (herbrand_of_prop L d) v) p <=>
           pholds d (formsubst v p)) [sufficient2] by MATCH_MP_TAC form_INDUCTION, sufficient3;
  qfree p
  ==> (pholds (prop_of_model (herbrand_of_prop L d) v) p <=>
       pholds d (formsubst v p)) [sufficient] by SPEC_TAC (`p:form`, `p:form`), sufficient2;
qed by DISCH_THEN
  (fun th ->
     then_ (MP_TAC th)
       (REWRITE_TAC [GSYM (MATCH_MP PHOLDS_PROP_OF_MODEL th)])), sufficient;
|miz}));;

let HERBRAND_HERBRAND_OF_PROP = Miz3_inline.prove
 (`!d. herbrand L (herbrand_of_prop L d)`,
  ("@binding:Logic/herbrand.ml:98:4:HERBRAND_HERBRAND_OF_PROP:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
forall d. herbrand L (herbrand_of_prop L d) by REWRITE_TAC [herbrand; herbrand_of_prop; Dom_DEF; Fun_DEF; FUN_EQ_THM];
|miz}));;

let INTERPRETATION_HERBRAND_OF_PROP = Miz3_inline.prove
 (`!L d. interpretation L (herbrand_of_prop L d)`,
  ("@binding:Logic/herbrand.ml:102:4:INTERPRETATION_HERBRAND_OF_PROP:0", {miz|forall L d. interpretation L (herbrand_of_prop L d)
proof
  forall p1 f l.
      p1 (f,LENGTH l) /\ ALL (herbase p1) l ==> herbase p1 (Fn f l) [sufficient] by MESON_TAC [herbase_RULES; IN];
qed by REWRITE_TAC
  [FORALL_PAIR_THM;
  interpretation;
  herbrand_of_prop;
  Fun_DEF;
  Dom_DEF;
  IN;
  ETA_AX], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Same thing for satisfiability.                                            *)
(* ------------------------------------------------------------------------- *)

let PSATISFIES_HERBRAND_INSTANCES = Miz3_inline.prove
 (`(!p. p IN s ==> qfree p) /\
   d psatisfies {formsubst v p | (!x. v x IN herbase(FST L)) /\ p IN s}
   ==> (herbrand_of_prop L d) satisfies s`,
  ("@binding:Logic/herbrand.ml:112:4:PSATISFIES_HERBRAND_INSTANCES:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d s be form->bool;
(forall p. p IN s ==> qfree p) /\
d psatisfies
{formsubst v' p | (forall x. v' x IN herbase (FST L)) /\ p IN s}
==> herbrand_of_prop L d satisfies s
proof
  (forall p. p IN s ==> qfree p) /\
  (forall p v p'.
       ((forall x. v x IN herbase (FST L)) /\ p' IN s) /\
       p = formsubst v p'
       ==> pholds d p)
  ==> (forall v p.
           valuation (herbrand_of_prop L d) v /\ p IN s
           ==> holds (herbrand_of_prop L d) v p) [sufficient]
  proof
    assume (forall p. p IN s ==> qfree p) /\
    (forall p v p'.
         ((forall x. v x IN herbase (FST L)) /\ p' IN s) /\
         p = formsubst v p'
         ==> pholds d p) [hyp];
    forall p. p IN s ==> qfree p [part] by MESON_TAC, hyp;
    forall p v p'.
        ((forall x. v x IN herbase (FST L)) /\ p' IN s) /\
        p = formsubst v p'
        ==> pholds d p [part2] by MESON_TAC, hyp;
    let v be num->term;
    let p be form;
    (forall x. v x IN herbase (FST L)) /\ p IN s
    ==> holds (herbrand_of_prop L d) v p [sufficient2]
    proof
      assume (forall x. v x IN herbase (FST L)) /\ p IN s [hyp2];
      forall x. v x IN herbase (FST L) [part3] by MESON_TAC, hyp2;
      p IN s [part4] by MESON_TAC, hyp2;
      ((forall x. v x IN herbase (FST L)) /\ p IN s) /\
      formsubst v p = formsubst v p
      ==> pholds d (formsubst v p) [fact] by SPECL
        [`formsubst v p`; `v:num->term`; `p:form`], part2;
      pholds d (formsubst v p) ==> holds (herbrand_of_prop L d) v p [sufficient4]
      proof
        assume pholds d (formsubst v p) [hyp3];
        holds (herbrand_of_prop L d) V (formsubst v p) [first] by ASM_MESON_TAC [HOLDS_HERBRAND_OF_PROP; QFREE_FORMSUBST], part, part3, part4, hyp3;
        holds (herbrand_of_prop L d) V (formsubst v p)
        ==> holds (herbrand_of_prop L d) v p [second]
        proof
          holds (herbrand_of_prop L d) V (formsubst v p) <=>
          holds (herbrand_of_prop L d) (termval (herbrand_of_prop L d) V o v) p [first2] by REWRITE_TAC [HOLDS_FORMSUBST];
          holds (herbrand_of_prop L d) (termval (herbrand_of_prop L d) V o v) p
          ==> holds (herbrand_of_prop L d) v p [second2]
          proof
            forall x. termval (herbrand_of_prop L d) V (v x) = v x [sufficient8]
            proof
              let x be num;
              Fun (herbrand_of_prop L d) = Fn [sufficient10] by REWRITE_TAC [herbrand_of_prop; Fun_DEF];
              forall t. termval (herbrand_of_prop L d) V t = t [sufficient9] by MATCH_MP_TAC TERMVAL_TRIV, sufficient10;
            qed by SPEC_TAC (`(v:num->term) x`, `t:term`), part, part3, part4, hyp3, sufficient9;
            termval (herbrand_of_prop L d) V o v = v [sufficient7] by REWRITE_TAC [FUN_EQ_THM; o_THM], sufficient8;
            holds (herbrand_of_prop L d) (termval (herbrand_of_prop L d) V o v) =
            holds (herbrand_of_prop L d) v [sufficient6] by AP_TERM_TAC, sufficient7;
            holds (herbrand_of_prop L d) (termval (herbrand_of_prop L d) V o v) p <=>
            holds (herbrand_of_prop L d) v p [sufficient5] by AP_THM_TAC, part, part3, part4, hyp3, sufficient6;
          qed by MATCH_MP_TAC EQ_IMP, sufficient5;
        qed by SUBGOAL_THEN
          `holds (herbrand_of_prop L d) V (formsubst v p) <=>
                        holds (herbrand_of_prop L d)
                              (termval (herbrand_of_prop L d) V o v)
                              p`
          SUBST1_TAC, part, part3, part4, hyp3, first2, second2;
      qed by SUBGOAL_THEN `holds (herbrand_of_prop L d) V (formsubst v p)`
        MP_TAC, part, part3, part4, hyp3, first, second;
      (((forall x. v x IN herbase (FST L)) /\ p IN s) /\
       formsubst v p = formsubst v p
       ==> pholds d (formsubst v p))
      ==> holds (herbrand_of_prop L d) v p [sufficient3] by ASM_REWRITE_TAC [], part, part3, part4, sufficient4;
    qed by MATCH_MP_TAC, sufficient3, fact;
  qed by GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
    [herbrand_of_prop; Dom_DEF; valuation], part, part2, sufficient2;
qed by REWRITE_TAC [satisfies; psatisfies; IN_ELIM_THM; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the Herbrand theorem.                                               *)
(* ------------------------------------------------------------------------- *)

let SATISFIES_SUBSET = Miz3_inline.prove
 (`!M s t. s SUBSET t /\ M satisfies t ==> M satisfies s`,
  ("@binding:Logic/herbrand.ml:141:4:SATISFIES_SUBSET:0", {miz|!(M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)) 
    (s:form->bool) (t:form->bool).
    (s:form->bool) SUBSET (t:form->bool) /\
    (M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)) satisfies
    (t:form->bool)
    ==> (M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)) satisfies
        (s:form->bool) [1]
proof
  !(M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)) 
      (s:form->bool) (t:form->bool).
      (!(x:form).
           (x:form) IN (s:form->bool) ==> (x:form) IN (t:form->bool)) /\
      (!(v:num->?202026) (p:form).
           (valuation:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)->(num->?202026)->bool)
           (M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool))
           (v:num->?202026) /\
           (p:form) IN (t:form->bool)
           ==> (holds:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)->(num->?202026)->form->bool)
               (M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool))
               (v:num->?202026)
               (p:form))
      ==> (!(v:num->?202026) (p:form).
               (valuation:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)->(num->?202026)->bool)
               (M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool))
               (v:num->?202026) /\
               (p:form) IN (s:form->bool)
               ==> (holds:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)->(num->?202026)->form->bool)
                   (M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool))
                   (v:num->?202026)
                   (p:form)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [satisfies; SUBSET]),2;
|miz}));;

let HERBASE_SUBSET_TERMS = Miz3_inline.prove
 (`!t. t IN herbase fns ==> t IN terms fns`,
  ("@binding:Logic/herbrand.ml:145:4:HERBASE_SUBSET_TERMS:0", {miz|parameter fns be num#num->bool;
forall t. t IN herbase fns ==> t IN terms fns
proof
  (~(exists c. c,0 IN fns) ==> terms fns (V 0)) /\
  (forall f l.
       f,LENGTH l IN fns /\ ALL (\t. terms fns t) l
       ==> terms fns (Fn f l)) [sufficient2] by (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV) THEN REWRITE_TAC [terms_RULES]);
  forall t. herbase fns t ==> terms fns t [sufficient] by MATCH_MP_TAC herbase_INDUCT, sufficient2;
qed by REWRITE_TAC [IN], sufficient;
|miz}));;

let HERBRAND_THEOREM = Miz3_inline.prove
 (`!s. (!p. p IN s ==> qfree p)
       ==> ((?M:(term->bool)#(num->term list->term)#(num->term list->bool).
                 interpretation (language s) M /\ ~(Dom M = {}) /\
                 M satisfies s) <=>
            (?d. d psatisfies
                 {formsubst v p | (!x. v x IN herbase(functions s)) /\
                                  p IN s}))`,
  ("@binding:Logic/herbrand.ml:150:4:HERBRAND_THEOREM:0", {miz|!s. ((forall p. p IN s ==> qfree p)
==> ((exists M.
          interpretation (language s) M /\
          ~(Dom M = ({} :term->bool)) /\
          M satisfies s) <=>
     (exists d.
          d psatisfies
          {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\
                            p IN s})))
proof
  let s be form->bool;
  assume forall p. p IN s ==> qfree p [hyp];
  (exists M.
       interpretation (language s) M /\
       ~(Dom M = ({} :term->bool)) /\
       M satisfies s)
  ==> (exists d.
           d psatisfies
           {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\
                             p IN s}) [forward]
  proof
    now [sufficient]
      let M be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
      assume interpretation (language s) M [hyp2];
      assume ~(Dom M = {}) [hyp3];
      assume M satisfies s [hyp4];
      thus exists d.
          d psatisfies
          {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\
                            p IN s}
      proof
        now [sufficient2]
          let v be num->term;
          assume valuation M v [hyp5];
          thus exists d.
              d psatisfies
              {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\
                                p IN s}
          proof
            take prop_of_model M v;
            (forall p.
                 p IN
                 {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\
                                   p IN s}
                 ==> qfree p) /\
            M satisfies
            {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\ p IN s} [sufficient4]
            proof
              thus forall p.
                  p IN
                  {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\
                                    p IN s}
                  ==> qfree p by ASM_SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM; QFREE_FORMSUBST], hyp;
              thus M satisfies
              {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\ p IN s}
              proof
                forall s'.
                    M satisfies
                    {formsubst i p | p IN s' /\
                                     (forall x. i x IN terms (FST (language s)))} <=>
                    M satisfies s' [fact] by MATCH_MP SATISFIES_INSTANCES, hyp2;
                {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\ p IN s} SUBSET
                {formsubst i p | p IN s /\ (forall x. i x IN terms (FST (language s)))} [sufficient8] by (REWRITE_TAC [SUBSET; IN_ELIM_THM; language] THEN MESON_TAC [HERBASE_SUBSET_TERMS; SUBSET]), hyp, hyp2, hyp3, hyp4, hyp5;
                M satisfies
                {formsubst i p | p IN s /\ (forall x. i x IN terms (FST (language s)))}
                ==> M satisfies
                    {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\
                                      p IN s} [sufficient7] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] SATISFIES_SUBSET), sufficient8;
                (M satisfies
                 {formsubst i p | p IN s /\ (forall x. i x IN terms (FST (language s)))} <=>
                 M satisfies s)
                ==> M satisfies
                    {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\
                                      p IN s} [sufficient6] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient7;
                (forall s'.
                     M satisfies
                     {formsubst i p | p IN s' /\
                                      (forall x. i x IN terms (FST (language s)))} <=>
                     M satisfies s')
                ==> M satisfies
                    {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\
                                      p IN s} [sufficient5] by DISCH_THEN ((o) MP_TAC (SPEC `s:form->bool`)), hyp, hyp2, hyp3, hyp4, hyp5, sufficient6;
              qed by MATCH_MP_TAC, sufficient5, fact;
            end;
            (forall p.
                 p IN
                 {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\
                                   p IN s}
                 ==> qfree p) /\
            M satisfies
            {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\ p IN s} /\
            valuation M v [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient4;
          qed by MATCH_MP_TAC SATISFIES_PSATISFIES, sufficient3;
        end;
      qed by FIRST_ASSUM
        ((o) (X_CHOOSE_TAC `v:num->term`) (MATCH_MP VALUATION_EXISTS)), hyp, hyp2, hyp3, hyp4, sufficient2;
    end;
  qed by STRIP_TAC, hyp, sufficient;
  (exists d.
       d psatisfies
       {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\
                         p IN s})
  ==> (exists M.
           interpretation (language s) M /\
           ~(Dom M = ({} :term->bool)) /\
           M satisfies s) [backward]
  proof
    assume exists d.
        d psatisfies
        {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\
                          p IN s} [given2];
    consider d such that d psatisfies
    {formsubst v' p | (forall x. v' x IN herbase (functions s)) /\ p IN s} [given_fact] by MESON_TAC, given2;
    take herbrand_of_prop (language s) d;
    interpretation (language s) (herbrand_of_prop (language s) d) [branch] by REWRITE_TAC [INTERPRETATION_HERBRAND_OF_PROP];
    ~(Dom (herbrand_of_prop (language s) d) = {}) [branch2]
    proof
      ~(forall x. ~(x IN herbase (functions s))) [sufficient9] by (REWRITE_TAC [IN] THEN MESON_TAC [herbase_RULES; ALL; LENGTH]), hyp, given_fact;
    qed by REWRITE_TAC [herbrand_of_prop; Dom_DEF; language; EXTENSION; NOT_IN_EMPTY], sufficient9;
    herbrand_of_prop (language s) d satisfies s [branch3] by ASM_SIMP_TAC [PSATISFIES_HERBRAND_INSTANCES; language], hyp, given_fact;
  qed by REPEAT CONJ_TAC, hyp, given_fact, branch, branch2, branch3;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ========================================================================= *)
(* Syntax and semantics of modal logic.                                      *)
(*                                                                           *)
(* (c) Copyright, Marco Maggesi, Cosimo Perini Brogi 2020-2022.              *)
(*                                                                           *)
(* Part of this code is copied or adapted from                               *)
(*   John Harrison (2017) The HOL Light Tutorial.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Syntax of formulae.                                                       *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("&&",(16,"right"));;
parse_as_infix("||",(15,"right"));;
parse_as_infix("-->",(14,"right"));;
parse_as_infix("<->",(13,"right"));;
parse_as_prefix "Not";;
parse_as_prefix "Box";;

let form_INDUCT,form_RECURSION = define_type
  "form = False
        | True
        | Atom string
        | Not form
        | && form form
        | || form form
        | --> form form
        | <-> form form
        | Box form";;

let form_CASES = (Miz3_inline.theorem "@binding:GL/modal.ml:32:4:form_CASES:0" {miz|!(x:form).
    (x:form) = (False:form) \/
    (x:form) = (True:form) \/
    (?(a:(char)list).
         (x:form) = (Atom:(char)list->form) (a:(char)list)) \/
    (?(a:form). (x:form) = Not (a:form)) \/
    (?(a0:form) (a1:form). (x:form) = (a0:form) && (a1:form)) \/
    (?(a0:form) (a1:form). (x:form) = (a0:form) || (a1:form)) \/
    (?(a0:form) (a1:form). (x:form) = (a0:form) --> (a1:form)) \/
    (?(a0:form) (a1:form). (x:form) = (a0:form) <-> (a1:form)) \/
    (?(a:form). (x:form) = Box (a:form)) [1] by ACCEPT_TAC (prove_cases_thm form_INDUCT);
|miz});;
let form_DISTINCT = (Miz3_inline.theorem "@binding:GL/modal.ml:33:4:form_DISTINCT:0" {miz|~((False:form) = (True:form)) /\
(!(a':(char)list).
     ~((False:form) = (Atom:(char)list->form) (a':(char)list))) /\
(!(a':form). ~((False:form) = Not (a':form))) /\
(!(a0':form) (a1':form). ~((False:form) = (a0':form) && (a1':form))) /\
(!(a0':form) (a1':form). ~((False:form) = (a0':form) || (a1':form))) /\
(!(a0':form) (a1':form). ~((False:form) = (a0':form) --> (a1':form))) /\
(!(a0':form) (a1':form). ~((False:form) = (a0':form) <-> (a1':form))) /\
(!(a':form). ~((False:form) = Box (a':form))) /\
(!(a':(char)list).
     ~((True:form) = (Atom:(char)list->form) (a':(char)list))) /\
(!(a':form). ~((True:form) = Not (a':form))) /\
(!(a0':form) (a1':form). ~((True:form) = (a0':form) && (a1':form))) /\
(!(a0':form) (a1':form). ~((True:form) = (a0':form) || (a1':form))) /\
(!(a0':form) (a1':form). ~((True:form) = (a0':form) --> (a1':form))) /\
(!(a0':form) (a1':form). ~((True:form) = (a0':form) <-> (a1':form))) /\
(!(a':form). ~((True:form) = Box (a':form))) /\
(!(a:(char)list) (a':form).
     ~((Atom:(char)list->form) (a:(char)list) = Not (a':form))) /\
(!(a:(char)list) (a0':form) (a1':form).
     ~((Atom:(char)list->form) (a:(char)list) =
       (a0':form) && (a1':form))) /\
(!(a:(char)list) (a0':form) (a1':form).
     ~((Atom:(char)list->form) (a:(char)list) =
       (a0':form) || (a1':form))) /\
(!(a:(char)list) (a0':form) (a1':form).
     ~((Atom:(char)list->form) (a:(char)list) =
       (a0':form) --> (a1':form))) /\
(!(a:(char)list) (a0':form) (a1':form).
     ~((Atom:(char)list->form) (a:(char)list) =
       (a0':form) <-> (a1':form))) /\
(!(a:(char)list) (a':form).
     ~((Atom:(char)list->form) (a:(char)list) = Box (a':form))) /\
(!(a:form) (a0':form) (a1':form).
     ~(Not (a:form) = (a0':form) && (a1':form))) /\
(!(a:form) (a0':form) (a1':form).
     ~(Not (a:form) = (a0':form) || (a1':form))) /\
(!(a:form) (a0':form) (a1':form).
     ~(Not (a:form) = (a0':form) --> (a1':form))) /\
(!(a:form) (a0':form) (a1':form).
     ~(Not (a:form) = (a0':form) <-> (a1':form))) /\
(!(a:form) (a':form). ~(Not (a:form) = Box (a':form))) /\
(!(a0:form) (a1:form) (a0':form) (a1':form).
     ~((a0:form) && (a1:form) = (a0':form) || (a1':form))) /\
(!(a0:form) (a1:form) (a0':form) (a1':form).
     ~((a0:form) && (a1:form) = (a0':form) --> (a1':form))) /\
(!(a0:form) (a1:form) (a0':form) (a1':form).
     ~((a0:form) && (a1:form) = (a0':form) <-> (a1':form))) /\
(!(a0:form) (a1:form) (a':form).
     ~((a0:form) && (a1:form) = Box (a':form))) /\
(!(a0:form) (a1:form) (a0':form) (a1':form).
     ~((a0:form) || (a1:form) = (a0':form) --> (a1':form))) /\
(!(a0:form) (a1:form) (a0':form) (a1':form).
     ~((a0:form) || (a1:form) = (a0':form) <-> (a1':form))) /\
(!(a0:form) (a1:form) (a':form).
     ~((a0:form) || (a1:form) = Box (a':form))) /\
(!(a0:form) (a1:form) (a0':form) (a1':form).
     ~((a0:form) --> (a1:form) = (a0':form) <-> (a1':form))) /\
(!(a0:form) (a1:form) (a':form).
     ~((a0:form) --> (a1:form) = Box (a':form))) /\
(!(a0:form) (a1:form) (a':form).
     ~((a0:form) <-> (a1:form) = Box (a':form))) [1] by ACCEPT_TAC (distinctness "form");
|miz});;
let form_INJ = (Miz3_inline.theorem "@binding:GL/modal.ml:34:4:form_INJ:0" {miz|(!(a:(char)list) (a':(char)list).
     ((Atom:(char)list->form) (a:(char)list) =
      (Atom:(char)list->form) (a':(char)list)) =
     (a:(char)list) =
     (a':(char)list)) /\
(!(a:form) (a':form).
     (Not (a:form) = Not (a':form)) = (a:form) = (a':form)) /\
(!(a0:form) (a1:form) (a0':form) (a1':form).
     ((a0:form) && (a1:form) = (a0':form) && (a1':form)) =
     ((a0:form) = (a0':form) /\ (a1:form) = (a1':form))) /\
(!(a0:form) (a1:form) (a0':form) (a1':form).
     ((a0:form) || (a1:form) = (a0':form) || (a1':form)) =
     ((a0:form) = (a0':form) /\ (a1:form) = (a1':form))) /\
(!(a0:form) (a1:form) (a0':form) (a1':form).
     ((a0:form) --> (a1:form) = (a0':form) --> (a1':form)) =
     ((a0:form) = (a0':form) /\ (a1:form) = (a1':form))) /\
(!(a0:form) (a1:form) (a0':form) (a1':form).
     ((a0:form) <-> (a1:form) = (a0':form) <-> (a1':form)) =
     ((a0:form) = (a0':form) /\ (a1:form) = (a1':form))) /\
(!(a:form) (a':form).
     (Box (a:form) = Box (a':form)) = (a:form) = (a':form)) [1] by ACCEPT_TAC (injectivity "form");
|miz});;

(* ------------------------------------------------------------------------- *)
(* Kripke's Semantics of formulae.                                           *)
(* ------------------------------------------------------------------------- *)

let holds =
  let pth = Miz3_inline.prove
    (`(!WP. P WP) <=> (!W R. P (W,R))`,
     ("@binding:GL/modal.ml:41:12:__miz3_local_1702:0", {miz|parameter P be ?178417#?178416->bool;
(forall WP. P WP) <=> (forall W R. P (W,R)) by MATCH_ACCEPT_TAC FORALL_PAIR_THM;
|miz})) in
  (end_itlist CONJ o map (REWRITE_RULE[pth] o GEN_ALL) o CONJUNCTS o
   new_recursive_definition form_RECURSION)
  `(holds WR V False (w:W) <=> F) /\
   (holds WR V True w <=> T) /\
   (holds WR V (Atom s) w <=> V s w) /\
   (holds WR V (Not p) w <=> ~(holds WR V p w)) /\
   (holds WR V (p && q) w <=> holds WR V p w /\ holds WR V q w) /\
   (holds WR V (p || q) w <=> holds WR V p w \/ holds WR V q w) /\
   (holds WR V (p --> q) w <=> holds WR V p w ==> holds WR V q w) /\
   (holds WR V (p <-> q) w <=> holds WR V p w <=> holds WR V q w) /\
   (holds WR V (Box p) w <=>
    !w'. w' IN FST WR /\ SND WR w w' ==> holds WR V p w')`;;

let holds_in = new_definition
  `holds_in (W,R) p <=> !V w. w IN W ==> holds (W,R) V p w`;;

parse_as_infix("|=",(11,"right"));;

let valid = new_definition
  `L: (W->bool)#(W->W->bool)->bool |= p <=> !f. L f ==> holds_in f p`;;

(* ------------------------------------------------------------------------- *)
(* Some model-theoretic lemmas.                                              *)
(* ------------------------------------------------------------------------- *)

let MODAL_TAC =
  REWRITE_TAC[valid; FORALL_PAIR_THM; holds_in; holds] THEN MESON_TAC[];;

let MODAL_RULE tm = prove(tm,MODAL_TAC);;

let HOLDS_FORALL_LEMMA = Miz3_inline.prove
 (`!W R P. (!p V. P (holds (W,R) V p)) <=> (!p:W->bool. P p)`,
  ("@binding:GL/modal.ml:74:4:HOLDS_FORALL_LEMMA:0", {miz|!(W:W->bool) (R:W->W->bool) (P:(W->bool)->bool).
    (!(p:form) (V:(char)list->W->bool).
         (P:(W->bool)->bool)
         ((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
          ((W:W->bool),(R:W->W->bool))
          (V:(char)list->W->bool)
         (p:form))) =
    (!(p:W->bool). (P:(W->bool)->bool) (p:W->bool)) [1]
proof
  let W be W->bool;
  let R be W->W->bool;
  let P be (W->bool)->bool;
  (!(p:form) (V:(char)list->W->bool).
       (P:(W->bool)->bool)
       ((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
        ((W:W->bool),(R:W->W->bool))
        (V:(char)list->W->bool)
       (p:form)))
  ==> (!(p:W->bool). (P:(W->bool)->bool) (p:W->bool)) [2]
  proof
    assume !(p:form) (V:(char)list->W->bool).
               (P:(W->bool)->bool)
               ((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
                ((W:W->bool),(R:W->W->bool))
                (V:(char)list->W->bool)
               (p:form)) [3];
    !(p:W->bool). (P:(W->bool)->bool) (p:W->bool) [4]
    proof
      let p be W->bool;
      !(a:(char)list).
          (P:(W->bool)->bool)
          (\(w:W).
               (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
               ((W:W->bool),(R:W->W->bool))
               (\(a:(char)list). (p:W->bool))
               ((Atom:(char)list->form) (a:(char)list))
               (w:W)) [5]
      proof
        let a be (char)list;
      qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ETA_AX]),3;
      (P:(W->bool)->bool) (\(w:W). (p:W->bool) (w:W))
      ==> (P:(W->bool)->bool) (p:W->bool) [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ETA_AX]),3;
    qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "P (\\w:W. holds (W,R) (\\a. p) (Atom a) w):bool")
  ((o) MP_TAC (REWRITE_RULE [holds]))),3,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),3,4;
  (!(p:W->bool). (P:(W->bool)->bool) (p:W->bool))
  ==> (!(p:form) (V:(char)list->W->bool).
           (P:(W->bool)->bool)
           ((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
            ((W:W->bool),(R:W->W->bool))
            (V:(char)list->W->bool)
           (p:form))) [7] from SIMP_TAC [];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,7;
|miz}));;

let MODAL_SCHEMA_TAC =
  REWRITE_TAC[holds_in; holds] THEN MP_TAC HOLDS_FORALL_LEMMA THEN
  REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]);;

(* ------------------------------------------------------------------------- *)
(* Transitive Noetherian frames.                                             *)
(* ------------------------------------------------------------------------- *)

let MODAL_TRANS = Miz3_inline.prove
 (`!W R.
     (!w w' w'':W. w IN W /\ w' IN W /\ w'' IN W /\
                   R w w' /\ R w' w''
                   ==> R w w'') <=>
     (!p. holds_in (W,R) (Box p --> Box Box p))`,
  ("@binding:GL/modal.ml:91:4:MODAL_TRANS:0", {miz|!(W:W->bool) (R:W->W->bool).
    (!(w:W) (w':W) (w'':W).
         (w:W) IN (W:W->bool) /\
         (w':W) IN (W:W->bool) /\
         (w'':W) IN (W:W->bool) /\
         (R:W->W->bool) (w:W) (w':W) /\
         (R:W->W->bool) (w':W) (w'':W)
         ==> (R:W->W->bool) (w:W) (w'':W)) =
    (!(p:form).
         (holds_in:(W->bool)#(W->W->bool)->form->bool)
         ((W:W->bool),(R:W->W->bool))
         (Box (p:form) --> Box Box (p:form))) [1]
proof
  !(W:W->bool) (R:W->W->bool).
      (!(w:W) (w':W) (w'':W).
           (w:W) IN (W:W->bool) /\
           (w':W) IN (W:W->bool) /\
           (w'':W) IN (W:W->bool) /\
           (R:W->W->bool) (w:W) (w':W) /\
           (R:W->W->bool) (w':W) (w'':W)
           ==> (R:W->W->bool) (w:W) (w'':W)) =
      (!(p:W->bool) (w:W).
           (w:W) IN (W:W->bool)
           ==> (!(w':W).
                    (w':W) IN (W:W->bool) /\
                    (R:W->W->bool) (w:W) (w':W)
                    ==> (p:W->bool) (w':W))
           ==> (!(w':W).
                    (w':W) IN (W:W->bool) /\
                    (R:W->W->bool) (w:W) (w':W)
                    ==> (!(w'':W).
                             (w'':W) IN (W:W->bool) /\
                             (R:W->W->bool) (w':W) (w'':W)
                             ==> (p:W->bool) (w'':W)))) [2]
  proof
    let W be W->bool;
    let R be W->W->bool;
  qed by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (MODAL_SCHEMA_TAC),2;
|miz}));;

let TRANSNT = new_definition
  `TRANSNT (W:W->bool,R:W->W->bool) <=>
   ~(W = {}) /\
   (!x y:W. R x y ==> x IN W /\ y IN W) /\
   (!x y z:W. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
   WF(\x y. R y x)`;;

(* ------------------------------------------------------------------------- *)
(* Subformulas.                                                              *)
(* ------------------------------------------------------------------------- *)

let IN_MINOR_RULES,IN_MINOR_INDUCT,IN_MINOR_CASES = new_inductive_set
  `(!p. p IN MINOR (Not p)) /\
   (!p q. p IN MINOR (p && q)) /\
   (!p q. q IN MINOR (p && q)) /\
   (!p q. p IN MINOR (p || q)) /\
   (!p q. q IN MINOR (p || q)) /\
   (!p q. p IN MINOR (p --> q)) /\
   (!p q. q IN MINOR (p --> q)) /\
   (!p q. p IN MINOR (p <-> q)) /\
   (!p q. q IN MINOR (p <-> q)) /\
   (!p. p IN MINOR (Box p))`;;

let MINOR_CLAUSES = Miz3_inline.prove
 (`MINOR False = {} /\
   MINOR True = {} /\
   MINOR (Atom s) = {} /\
   (!p. MINOR (Not p) = {p}) /\
   (!p q. MINOR (p && q) = {p,q}) /\
   (!p q. MINOR (p || q) = {p,q}) /\
   (!p q. MINOR (p --> q) = {p,q}) /\
   (!p q. MINOR (p <-> q) = {p,q}) /\
   (!p. MINOR (Box p) = {p})`,
  ("@binding:GL/modal.ml:122:4:MINOR_CLAUSES:0", {miz|parameter s be (char)list;
(MINOR:form->form->bool) (False:form) = {} /\
(MINOR:form->form->bool) (True:form) = {} /\
(MINOR:form->form->bool) ((Atom:(char)list->form) (s:(char)list)) = {} /\
(!(p:form). (MINOR:form->form->bool) (Not (p:form)) = {(p:form)}) /\
(!(p:form) (q:form).
     (MINOR:form->form->bool) ((p:form) && (q:form)) =
     {(p:form), (q:form)}) /\
(!(p:form) (q:form).
     (MINOR:form->form->bool) ((p:form) || (q:form)) =
     {(p:form), (q:form)}) /\
(!(p:form) (q:form).
     (MINOR:form->form->bool) ((p:form) --> (q:form)) =
     {(p:form), (q:form)}) /\
(!(p:form) (q:form).
     (MINOR:form->form->bool) ((p:form) <-> (q:form)) =
     {(p:form), (q:form)}) /\
(!(p:form). (MINOR:form->form->bool) (Box (p:form)) = {(p:form)}) [1]
proof
  (!(p:form) (x:form). ((p:form) = (x:form)) = (x:form) = (p:form)) /\
  (!(p:form) (q:form) (x:form).
       ((?(q':form). (p:form) = (x:form) /\ (q:form) = (q':form)) \/
        (?(p':form). (p:form) = (p':form) /\ (q:form) = (x:form))) =
       ((x:form) = (p:form) \/ (x:form) = (q:form))) /\
  (!(p:form) (q:form) (x:form).
       ((?(q':form). (p:form) = (x:form) /\ (q:form) = (q':form)) \/
        (?(p':form). (p:form) = (p':form) /\ (q:form) = (x:form))) =
       ((x:form) = (p:form) \/ (x:form) = (q:form))) /\
  (!(p:form) (q:form) (x:form).
       ((?(q':form). (p:form) = (x:form) /\ (q:form) = (q':form)) \/
        (?(p':form). (p:form) = (p':form) /\ (q:form) = (x:form))) =
       ((x:form) = (p:form) \/ (x:form) = (q:form))) /\
  (!(p:form) (q:form) (x:form).
       ((?(q':form). (p:form) = (x:form) /\ (q:form) = (q':form)) \/
        (?(p':form). (p:form) = (p':form) /\ (q:form) = (x:form))) =
       ((x:form) = (p:form) \/ (x:form) = (q:form))) /\
  (!(p:form) (x:form). ((p:form) = (x:form)) = (x:form) = (p:form)) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [EXTENSION;
  IN_INSERT;
  NOT_IN_EMPTY;
  IN_MINOR_CASES;
  distinctness "form";
  injectivity "form"]),2;
|miz}));;

parse_as_infix("SUBFORMULA",get_infix_status "SUBSET");;

let SUBFORMULA = new_definition
  `(SUBFORMULA) = RTC (\p q. p IN MINOR q)`;;

let SUBFORMULA_REFL = Miz3_inline.prove
 (`!p. p SUBFORMULA p`,
  ("@binding:GL/modal.ml:141:4:SUBFORMULA_REFL:0", {miz|!(p:form). (p:form) SUBFORMULA (p:form) [1] by REWRITE_TAC [SUBFORMULA; RTC_REFL];
|miz}));;

let SUBFORMULA_TRANS = Miz3_inline.prove
 (`!p q r. p SUBFORMULA q /\ q SUBFORMULA r ==> p SUBFORMULA r`,
  ("@binding:GL/modal.ml:145:4:SUBFORMULA_TRANS:0", {miz|!(p:form) (q:form) (r:form).
    (p:form) SUBFORMULA (q:form) /\ (q:form) SUBFORMULA (r:form)
    ==> (p:form) SUBFORMULA (r:form) [1] by REWRITE_TAC [SUBFORMULA; RTC_TRANS];
|miz}));;

let SUBFORMULA_CASES_L = Miz3_inline.prove
 (`!p q. p SUBFORMULA q <=> p = q \/ (?r. p SUBFORMULA r /\ r IN MINOR q)`,
  ("@binding:GL/modal.ml:149:4:SUBFORMULA_CASES_L:0", {miz|!(p:form) (q:form).
    ((p:form) SUBFORMULA (q:form)) =
    ((p:form) = (q:form) \/
     (?(r:form).
          (p:form) SUBFORMULA (r:form) /\
          (r:form) IN (MINOR:form->form->bool) (q:form))) [1]
proof
  !(p:form) (q:form).
      (RTC:(form->form->bool)->form->form->bool)
      (\(p:form) (q:form).
           (p:form) IN (MINOR:form->form->bool) (q:form))
      (p:form)
      (q:form) =
      ((p:form) = (q:form) \/
       (?(r:form).
            (RTC:(form->form->bool)->form->form->bool)
            (\(p:form) (q:form).
                 (p:form) IN (MINOR:form->form->bool) (q:form))
            (p:form)
            (r:form) /\
            (r:form) IN (MINOR:form->form->bool) (q:form))) [2]
    by MESON_TAC [RTC_CASES_L];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBFORMULA]),2;
|miz}));;

let FINITE_SUBFORMULA = Miz3_inline.prove
 (`!p. FINITE {q | q SUBFORMULA p}`,
  ("@binding:GL/modal.ml:153:4:FINITE_SUBFORMULA:0", {miz|!(p:form).
    (FINITE:(form->bool)->bool)
    {(q:form) | (q:form) SUBFORMULA (p:form)} [1]
proof
  (FINITE:(form->bool)->bool)
  {(q:form) | (q:form) = (False:form) \/
              (?(r:form).
                   (q:form) SUBFORMULA (r:form) /\
                   (r:form) IN (MINOR:form->form->bool) (False:form))} [2] by ASM_REWRITE_TAC
  [MINOR_CLAUSES;
  IN_INSERT;
  NOT_IN_EMPTY;
  SET_RULE (parse_term "{x | x = a} = {a}");
  SET_RULE (parse_term "{q | q = a \\/ P q} = a INSERT {q | P q}");
  SET_RULE
    (parse_term "{q | ?r. q SUBFORMULA r /\\ r = a} = {q | q SUBFORMULA a}");
  SET_RULE
    (parse_term
       "{q | ?r. q SUBFORMULA r /\\ (r = a0 \\/ r = a1)} =\n                       {q | q SUBFORMULA a0} UNION {q | q SUBFORMULA a1}");
  EMPTY_GSPEC;
  FINITE_UNION;
  FINITE_INSERT;
  FINITE_EMPTY];
  (FINITE:(form->bool)->bool)
  {(q:form) | (q:form) SUBFORMULA (False:form)} [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SUBFORMULA_CASES_L]),2;
  (FINITE:(form->bool)->bool)
  {(q:form) | (q:form) = (True:form) \/
              (?(r:form).
                   (q:form) SUBFORMULA (r:form) /\
                   (r:form) IN (MINOR:form->form->bool) (True:form))} [4] from ASM_REWRITE_TAC
  [MINOR_CLAUSES;
  IN_INSERT;
  NOT_IN_EMPTY;
  SET_RULE (parse_term "{x | x = a} = {a}");
  SET_RULE (parse_term "{q | q = a \\/ P q} = a INSERT {q | P q}");
  SET_RULE
    (parse_term "{q | ?r. q SUBFORMULA r /\\ r = a} = {q | q SUBFORMULA a}");
  SET_RULE
    (parse_term
       "{q | ?r. q SUBFORMULA r /\\ (r = a0 \\/ r = a1)} =\n                       {q | q SUBFORMULA a0} UNION {q | q SUBFORMULA a1}");
  EMPTY_GSPEC;
  FINITE_UNION;
  FINITE_INSERT;
  FINITE_EMPTY];
  (FINITE:(form->bool)->bool)
  {(q:form) | (q:form) SUBFORMULA (True:form)} [5]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SUBFORMULA_CASES_L]),4;
  !(a:(char)list).
      (FINITE:(form->bool)->bool)
      {(q:form) | (q:form) SUBFORMULA
                  (Atom:(char)list->form) (a:(char)list)} [6]
  proof
    let a be (char)list;
    (FINITE:(form->bool)->bool)
    {(q:form) | (q:form) = (Atom:(char)list->form) (a:(char)list) \/
                (?(r:form).
                     (q:form) SUBFORMULA (r:form) /\
                     (r:form) IN
                     (MINOR:form->form->bool)
                     ((Atom:(char)list->form) (a:(char)list)))} [7] from ASM_REWRITE_TAC
  [MINOR_CLAUSES;
  IN_INSERT;
  NOT_IN_EMPTY;
  SET_RULE (parse_term "{x | x = a} = {a}");
  SET_RULE (parse_term "{q | q = a \\/ P q} = a INSERT {q | P q}");
  SET_RULE
    (parse_term "{q | ?r. q SUBFORMULA r /\\ r = a} = {q | q SUBFORMULA a}");
  SET_RULE
    (parse_term
       "{q | ?r. q SUBFORMULA r /\\ (r = a0 \\/ r = a1)} =\n                       {q | q SUBFORMULA a0} UNION {q | q SUBFORMULA a1}");
  EMPTY_GSPEC;
  FINITE_UNION;
  FINITE_INSERT;
  FINITE_EMPTY];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SUBFORMULA_CASES_L]),7;
  !(a:form).
      (FINITE:(form->bool)->bool)
      {(q:form) | (q:form) SUBFORMULA (a:form)}
      ==> (FINITE:(form->bool)->bool)
          {(q:form) | (q:form) SUBFORMULA Not (a:form)} [8]
  proof
    let a be form;
    assume (FINITE:(form->bool)->bool)
           {(q:form) | (q:form) SUBFORMULA (a:form)} [9];
    (FINITE:(form->bool)->bool)
    {(q:form) | (q:form) = Not (a:form) \/
                (?(r:form).
                     (q:form) SUBFORMULA (r:form) /\
                     (r:form) IN
                     (MINOR:form->form->bool) (Not (a:form)))} [10] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [MINOR_CLAUSES;
  IN_INSERT;
  NOT_IN_EMPTY;
  SET_RULE (parse_term "{x | x = a} = {a}");
  SET_RULE (parse_term "{q | q = a \\/ P q} = a INSERT {q | P q}");
  SET_RULE
    (parse_term "{q | ?r. q SUBFORMULA r /\\ r = a} = {q | q SUBFORMULA a}");
  SET_RULE
    (parse_term
       "{q | ?r. q SUBFORMULA r /\\ (r = a0 \\/ r = a1)} =\n                       {q | q SUBFORMULA a0} UNION {q | q SUBFORMULA a1}");
  EMPTY_GSPEC;
  FINITE_UNION;
  FINITE_INSERT;
  FINITE_EMPTY]),9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [SUBFORMULA_CASES_L]),9,10;
  !(a0:form) (a1:form).
      (FINITE:(form->bool)->bool)
      {(q:form) | (q:form) SUBFORMULA (a1:form)}
      ==> (FINITE:(form->bool)->bool)
          {(q:form) | (q:form) SUBFORMULA (a0:form)}
      ==> (FINITE:(form->bool)->bool)
          {(q:form) | (q:form) SUBFORMULA (a0:form) && (a1:form)} [11]
  proof
    let a0 a1 be form;
    assume (FINITE:(form->bool)->bool)
           {(q:form) | (q:form) SUBFORMULA (a1:form)} [12];
    assume (FINITE:(form->bool)->bool)
           {(q:form) | (q:form) SUBFORMULA (a0:form)} [13];
    (FINITE:(form->bool)->bool)
    {(q:form) | (q:form) = (a0:form) && (a1:form) \/
                (?(r:form).
                     (q:form) SUBFORMULA (r:form) /\
                     (r:form) IN
                     (MINOR:form->form->bool) ((a0:form) && (a1:form)))} [14] by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [MINOR_CLAUSES;
  IN_INSERT;
  NOT_IN_EMPTY;
  SET_RULE (parse_term "{x | x = a} = {a}");
  SET_RULE (parse_term "{q | q = a \\/ P q} = a INSERT {q | P q}");
  SET_RULE
    (parse_term "{q | ?r. q SUBFORMULA r /\\ r = a} = {q | q SUBFORMULA a}");
  SET_RULE
    (parse_term
       "{q | ?r. q SUBFORMULA r /\\ (r = a0 \\/ r = a1)} =\n                       {q | q SUBFORMULA a0} UNION {q | q SUBFORMULA a1}");
  EMPTY_GSPEC;
  FINITE_UNION;
  FINITE_INSERT;
  FINITE_EMPTY]),13,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SUBFORMULA_CASES_L]),13,12,14;
  !(a0:form) (a1:form).
      (FINITE:(form->bool)->bool)
      {(q:form) | (q:form) SUBFORMULA (a1:form)}
      ==> (FINITE:(form->bool)->bool)
          {(q:form) | (q:form) SUBFORMULA (a0:form)}
      ==> (FINITE:(form->bool)->bool)
          {(q:form) | (q:form) SUBFORMULA (a0:form) || (a1:form)} [15]
  proof
    let a0 a1 be form;
    assume (FINITE:(form->bool)->bool)
           {(q:form) | (q:form) SUBFORMULA (a1:form)} [16];
    assume (FINITE:(form->bool)->bool)
           {(q:form) | (q:form) SUBFORMULA (a0:form)} [17];
    (FINITE:(form->bool)->bool)
    {(q:form) | (q:form) = (a0:form) || (a1:form) \/
                (?(r:form).
                     (q:form) SUBFORMULA (r:form) /\
                     (r:form) IN
                     (MINOR:form->form->bool) ((a0:form) || (a1:form)))} [18] by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [MINOR_CLAUSES;
  IN_INSERT;
  NOT_IN_EMPTY;
  SET_RULE (parse_term "{x | x = a} = {a}");
  SET_RULE (parse_term "{q | q = a \\/ P q} = a INSERT {q | P q}");
  SET_RULE
    (parse_term "{q | ?r. q SUBFORMULA r /\\ r = a} = {q | q SUBFORMULA a}");
  SET_RULE
    (parse_term
       "{q | ?r. q SUBFORMULA r /\\ (r = a0 \\/ r = a1)} =\n                       {q | q SUBFORMULA a0} UNION {q | q SUBFORMULA a1}");
  EMPTY_GSPEC;
  FINITE_UNION;
  FINITE_INSERT;
  FINITE_EMPTY]),17,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SUBFORMULA_CASES_L]),17,16,18;
  !(a0:form) (a1:form).
      (FINITE:(form->bool)->bool)
      {(q:form) | (q:form) SUBFORMULA (a1:form)}
      ==> (FINITE:(form->bool)->bool)
          {(q:form) | (q:form) SUBFORMULA (a0:form)}
      ==> (FINITE:(form->bool)->bool)
          {(q:form) | (q:form) SUBFORMULA (a0:form) --> (a1:form)} [19]
  proof
    let a0 a1 be form;
    assume (FINITE:(form->bool)->bool)
           {(q:form) | (q:form) SUBFORMULA (a1:form)} [20];
    assume (FINITE:(form->bool)->bool)
           {(q:form) | (q:form) SUBFORMULA (a0:form)} [21];
    (FINITE:(form->bool)->bool)
    {(q:form) | (q:form) = (a0:form) --> (a1:form) \/
                (?(r:form).
                     (q:form) SUBFORMULA (r:form) /\
                     (r:form) IN
                     (MINOR:form->form->bool) ((a0:form) --> (a1:form)))} [22] by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [MINOR_CLAUSES;
  IN_INSERT;
  NOT_IN_EMPTY;
  SET_RULE (parse_term "{x | x = a} = {a}");
  SET_RULE (parse_term "{q | q = a \\/ P q} = a INSERT {q | P q}");
  SET_RULE
    (parse_term "{q | ?r. q SUBFORMULA r /\\ r = a} = {q | q SUBFORMULA a}");
  SET_RULE
    (parse_term
       "{q | ?r. q SUBFORMULA r /\\ (r = a0 \\/ r = a1)} =\n                       {q | q SUBFORMULA a0} UNION {q | q SUBFORMULA a1}");
  EMPTY_GSPEC;
  FINITE_UNION;
  FINITE_INSERT;
  FINITE_EMPTY]),21,20;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SUBFORMULA_CASES_L]),21,20,22;
  !(a0:form) (a1:form).
      (FINITE:(form->bool)->bool)
      {(q:form) | (q:form) SUBFORMULA (a1:form)}
      ==> (FINITE:(form->bool)->bool)
          {(q:form) | (q:form) SUBFORMULA (a0:form)}
      ==> (FINITE:(form->bool)->bool)
          {(q:form) | (q:form) SUBFORMULA (a0:form) <-> (a1:form)} [23]
  proof
    let a0 a1 be form;
    assume (FINITE:(form->bool)->bool)
           {(q:form) | (q:form) SUBFORMULA (a1:form)} [24];
    assume (FINITE:(form->bool)->bool)
           {(q:form) | (q:form) SUBFORMULA (a0:form)} [25];
    (FINITE:(form->bool)->bool)
    {(q:form) | (q:form) = (a0:form) <-> (a1:form) \/
                (?(r:form).
                     (q:form) SUBFORMULA (r:form) /\
                     (r:form) IN
                     (MINOR:form->form->bool) ((a0:form) <-> (a1:form)))} [26] by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [MINOR_CLAUSES;
  IN_INSERT;
  NOT_IN_EMPTY;
  SET_RULE (parse_term "{x | x = a} = {a}");
  SET_RULE (parse_term "{q | q = a \\/ P q} = a INSERT {q | P q}");
  SET_RULE
    (parse_term "{q | ?r. q SUBFORMULA r /\\ r = a} = {q | q SUBFORMULA a}");
  SET_RULE
    (parse_term
       "{q | ?r. q SUBFORMULA r /\\ (r = a0 \\/ r = a1)} =\n                       {q | q SUBFORMULA a0} UNION {q | q SUBFORMULA a1}");
  EMPTY_GSPEC;
  FINITE_UNION;
  FINITE_INSERT;
  FINITE_EMPTY]),25,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SUBFORMULA_CASES_L]),25,24,26;
  !(a:form).
      (FINITE:(form->bool)->bool)
      {(q:form) | (q:form) SUBFORMULA (a:form)}
      ==> (FINITE:(form->bool)->bool)
          {(q:form) | (q:form) SUBFORMULA Box (a:form)} [27]
  proof
    let a be form;
    assume (FINITE:(form->bool)->bool)
           {(q:form) | (q:form) SUBFORMULA (a:form)} [28];
    (FINITE:(form->bool)->bool)
    {(q:form) | (q:form) = Box (a:form) \/
                (?(r:form).
                     (q:form) SUBFORMULA (r:form) /\
                     (r:form) IN
                     (MINOR:form->form->bool) (Box (a:form)))} [29] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [MINOR_CLAUSES;
  IN_INSERT;
  NOT_IN_EMPTY;
  SET_RULE (parse_term "{x | x = a} = {a}");
  SET_RULE (parse_term "{q | q = a \\/ P q} = a INSERT {q | P q}");
  SET_RULE
    (parse_term "{q | ?r. q SUBFORMULA r /\\ r = a} = {q | q SUBFORMULA a}");
  SET_RULE
    (parse_term
       "{q | ?r. q SUBFORMULA r /\\ (r = a0 \\/ r = a1)} =\n                       {q | q SUBFORMULA a0} UNION {q | q SUBFORMULA a1}");
  EMPTY_GSPEC;
  FINITE_UNION;
  FINITE_INSERT;
  FINITE_EMPTY]),28;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [SUBFORMULA_CASES_L]),28,29;
  ((((/\) :bool->bool->bool)
    ((FINITE :(form->bool)->bool)
     ((GSPEC :(form->bool)->form->bool)
      (\(v :form).
       (((?) :(form->bool)->bool)
        (\(q :form).
         ((((SETSPEC :form->bool->form->bool) (v :form))
           ((((SUBFORMULA) :form->form->bool) (q :form)) (False :form)))
          (q :form))))))))
   ((((/\) :bool->bool->bool)
     ((FINITE :(form->bool)->bool)
      ((GSPEC :(form->bool)->form->bool)
       (\(v :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((SETSPEC :form->bool->form->bool) (v :form))
            ((((SUBFORMULA) :form->form->bool) (q :form)) (True :form)))
           (q :form))))))))
    ((((/\) :bool->bool->bool)
      (((!) :((char)list->bool)->bool)
       (\(a :(char)list).
        ((FINITE :(form->bool)->bool)
         ((GSPEC :(form->bool)->form->bool)
          (\(v :form).
           (((?) :(form->bool)->bool)
            (\(q :form).
             ((((SETSPEC :form->bool->form->bool) (v :form))
               ((((SUBFORMULA) :form->form->bool) (q :form))
                ((Atom :(char)list->form) (a :(char)list)))) (q :form))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(form->bool)->bool)
        (\(a :form).
         ((((==>) :bool->bool->bool)
           ((FINITE :(form->bool)->bool)
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(q :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((SUBFORMULA) :form->form->bool) (q :form))
                   (a :form))) (q :form))))))))
          ((FINITE :(form->bool)->bool)
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(q :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((SUBFORMULA) :form->form->bool) (q :form))
                  (((Not) :form->form) (a :form)))) (q :form)))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(form->bool)->bool)
         (\(a0 :form).
          (((!) :(form->bool)->bool)
           (\(a1 :form).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((FINITE :(form->bool)->bool)
                 ((GSPEC :(form->bool)->form->bool)
                  (\(v :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((SUBFORMULA) :form->form->bool) (q :form))
                        (a0 :form))) (q :form))))))))
               ((FINITE :(form->bool)->bool)
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((SUBFORMULA) :form->form->bool) (q :form))
                       (a1 :form))) (q :form)))))))))
             ((FINITE :(form->bool)->bool)
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(q :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((SUBFORMULA) :form->form->bool) (q :form))
                     ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
                   (q :form)))))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a0 :form).
           (((!) :(form->bool)->bool)
            (\(a1 :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((FINITE :(form->bool)->bool)
                  ((GSPEC :(form->bool)->form->bool)
                   (\(v :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((SUBFORMULA) :form->form->bool) (q :form))
                         (a0 :form))) (q :form))))))))
                ((FINITE :(form->bool)->bool)
                 ((GSPEC :(form->bool)->form->bool)
                  (\(v :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((SUBFORMULA) :form->form->bool) (q :form))
                        (a1 :form))) (q :form)))))))))
              ((FINITE :(form->bool)->bool)
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((SUBFORMULA) :form->form->bool) (q :form))
                      ((((||) :form->form->form) (a0 :form))
                       (a1 :form)))) (q :form)))))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((FINITE :(form->bool)->bool)
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :(form->bool)->bool)
                      (\(q :form).
                       ((((SETSPEC :form->bool->form->bool) (v :form))
                         ((((SUBFORMULA) :form->form->bool) (q :form))
                          (a0 :form))) (q :form))))))))
                 ((FINITE :(form->bool)->bool)
                  ((GSPEC :(form->bool)->form->bool)
                   (\(v :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((SUBFORMULA) :form->form->bool) (q :form))
                         (a1 :form))) (q :form)))))))))
               ((FINITE :(form->bool)->bool)
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((SUBFORMULA) :form->form->bool) (q :form))
                       ((((-->) :form->form->form) (a0 :form))
                        (a1 :form)))) (q :form)))))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(form->bool)->bool)
                    ((GSPEC :(form->bool)->form->bool)
                     (\(v :form).
                      (((?) :(form->bool)->bool)
                       (\(q :form).
                        ((((SETSPEC :form->bool->form->bool) (v :form))
                          ((((SUBFORMULA) :form->form->bool) (q :form))
                           (a0 :form))) (q :form))))))))
                  ((FINITE :(form->bool)->bool)
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :(form->bool)->bool)
                      (\(q :form).
                       ((((SETSPEC :form->bool->form->bool) (v :form))
                         ((((SUBFORMULA) :form->form->bool) (q :form))
                          (a1 :form))) (q :form)))))))))
                ((FINITE :(form->bool)->bool)
                 ((GSPEC :(form->bool)->form->bool)
                  (\(v :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((SUBFORMULA) :form->form->bool) (q :form))
                        ((((<->) :form->form->form) (a0 :form))
                         (a1 :form)))) (q :form)))))))))))))
          (((!) :(form->bool)->bool)
           (\(a :form).
            ((((==>) :bool->bool->bool)
              ((FINITE :(form->bool)->bool)
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((SUBFORMULA) :form->form->bool) (q :form))
                      (a :form))) (q :form))))))))
             ((FINITE :(form->bool)->bool)
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(q :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((SUBFORMULA) :form->form->bool) (q :form))
                     (((Box) :form->form) (a :form)))) (q :form)))))))))))))))))) [30]
    by MIZ3_HOL_BRANCHES [] 9 (REPEAT STRIP_TAC),3,5,6,8,11,15,19,23,27;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),30;
|miz}));;

let FINITE_SUBSET_SUBFORMULAS_LEMMA = Miz3_inline.prove
 (`!p. FINITE {A | A SUBSET {q | q SUBFORMULA p} UNION
                            {Not q | q SUBFORMULA p}}`,
  ("@binding:GL/modal.ml:165:4:FINITE_SUBSET_SUBFORMULAS_LEMMA:0", {miz|!(p:form).
    (FINITE:((form->bool)->bool)->bool)
    {(A:form->bool) | (A:form->bool) SUBSET
                      {(q:form) | (q:form) SUBFORMULA (p:form)} UNION
                      {Not (q:form) | (q:form) SUBFORMULA (p:form)}} [1]
proof
  !(p:form).
      (FINITE:(form->bool)->bool)
      ((IMAGE:(form->form)->(form->bool)->form->bool)
       ((Not):form->form)
      {(q:form) | (q:form) SUBFORMULA (p:form)}) [2]
  proof
    let p be form;
    (FINITE:(form->bool)->bool) {(q:form) | (q:form) SUBFORMULA (p:form)} [3]
      by REWRITE_TAC [FINITE_SUBFORMULA];
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_IMAGE),3;
  !(p:form).
      (FINITE:(form->bool)->bool)
      {Not (q:form) | (q:form) SUBFORMULA (p:form)} [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term
        "{Not q | q SUBFORMULA p} =\n                        IMAGE (Not) {q | q SUBFORMULA p}")]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FINITE_POWERSET_EQ; FINITE_UNION; FINITE_SUBFORMULA]),4;
|miz}));;

let SUBFORMULA_INVERSION = Miz3_inline.prove
 (`(!p. p SUBFORMULA False <=> p = False) /\
   (!p. p SUBFORMULA True <=> p = True) /\
   (!p s. p SUBFORMULA (Atom s) <=> p = Atom s) /\
   (!p q. p SUBFORMULA (Not q) <=> p = Not q \/ p SUBFORMULA q) /\
   (!p q r. p SUBFORMULA (q && r) <=>
            p = q && r \/ p SUBFORMULA q \/ p SUBFORMULA r) /\
   (!p q r. p SUBFORMULA (q || r) <=>
            p = q || r \/ p SUBFORMULA q \/ p SUBFORMULA r) /\
   (!p q r. p SUBFORMULA (q --> r) <=>
            p = q --> r \/ p SUBFORMULA q \/ p SUBFORMULA r) /\
   (!p q r. p SUBFORMULA (q <-> r) <=>
            p = q <-> r \/ p SUBFORMULA q \/ p SUBFORMULA r) /\
   (!p q. p SUBFORMULA (Box q) <=> p = Box q \/ p SUBFORMULA q)`,
  ("@binding:GL/modal.ml:174:4:SUBFORMULA_INVERSION:0", {miz|(!(p:form).
     ((p:form) SUBFORMULA (False:form)) = (p:form) = (False:form)) /\
(!(p:form). ((p:form) SUBFORMULA (True:form)) = (p:form) = (True:form)) /\
(!(p:form) (s:(char)list).
     ((p:form) SUBFORMULA (Atom:(char)list->form) (s:(char)list)) =
     (p:form) =
     (Atom:(char)list->form) (s:(char)list)) /\
(!(p:form) (q:form).
     ((p:form) SUBFORMULA Not (q:form)) =
     ((p:form) = Not (q:form) \/ (p:form) SUBFORMULA (q:form))) /\
(!(p:form) (q:form) (r:form).
     ((p:form) SUBFORMULA (q:form) && (r:form)) =
     ((p:form) = (q:form) && (r:form) \/
      (p:form) SUBFORMULA (q:form) \/
      (p:form) SUBFORMULA (r:form))) /\
(!(p:form) (q:form) (r:form).
     ((p:form) SUBFORMULA (q:form) || (r:form)) =
     ((p:form) = (q:form) || (r:form) \/
      (p:form) SUBFORMULA (q:form) \/
      (p:form) SUBFORMULA (r:form))) /\
(!(p:form) (q:form) (r:form).
     ((p:form) SUBFORMULA (q:form) --> (r:form)) =
     ((p:form) = (q:form) --> (r:form) \/
      (p:form) SUBFORMULA (q:form) \/
      (p:form) SUBFORMULA (r:form))) /\
(!(p:form) (q:form) (r:form).
     ((p:form) SUBFORMULA (q:form) <-> (r:form)) =
     ((p:form) = (q:form) <-> (r:form) \/
      (p:form) SUBFORMULA (q:form) \/
      (p:form) SUBFORMULA (r:form))) /\
(!(p:form) (q:form).
     ((p:form) SUBFORMULA Box (q:form)) =
     ((p:form) = Box (q:form) \/ (p:form) SUBFORMULA (q:form))) [1]
proof
  !(p:form).
      ((p:form) SUBFORMULA (False:form)) = (p:form) = (False:form) [2]
  proof
    let p be form;
    ((p:form) = (False:form) \/
    (?(r:form).
      (p:form) SUBFORMULA (r:form) /\
      (r:form) IN (MINOR:form->form->bool) (False:form))) =
    (p:form) =
    (False:form) [3]
      by REWRITE_TAC [MINOR_CLAUSES; IN_INSERT; NOT_IN_EMPTY];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SUBFORMULA_CASES_L]),3;
  !(p:form). ((p:form) SUBFORMULA (True:form)) = (p:form) = (True:form) [4]
  proof
    let p be form;
    ((p:form) = (True:form) \/
    (?(r:form).
        (p:form) SUBFORMULA (r:form) /\
        (r:form) IN (MINOR:form->form->bool) (True:form))) =
    (p:form) =
    (True:form) [5]
      from REWRITE_TAC [MINOR_CLAUSES; IN_INSERT; NOT_IN_EMPTY];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SUBFORMULA_CASES_L]),5;
  !(p:form) (s:(char)list).
      ((p:form) SUBFORMULA (Atom:(char)list->form) (s:(char)list)) =
      (p:form) =
      (Atom:(char)list->form) (s:(char)list) [6]
  proof
    let p be form;
    let s be (char)list;
    ((p:form) = (Atom:(char)list->form) (s:(char)list) \/
    (?(r:form).
        (p:form) SUBFORMULA (r:form) /\
        (r:form) IN
        (MINOR:form->form->bool)
        ((Atom:(char)list->form) (s:(char)list)))) =
    (p:form) =
    (Atom:(char)list->form) (s:(char)list) [7]
      from REWRITE_TAC [MINOR_CLAUSES; IN_INSERT; NOT_IN_EMPTY];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SUBFORMULA_CASES_L]),7;
  !(p:form) (q:form).
      ((p:form) SUBFORMULA Not (q:form)) =
      ((p:form) = Not (q:form) \/ (p:form) SUBFORMULA (q:form)) [8]
  proof
    let p q be form;
    ((p:form) = Not (q:form) \/
    (?(r:form). (p:form) SUBFORMULA (r:form) /\ (r:form) = (q:form))) =
    ((p:form) = Not (q:form) \/ (p:form) SUBFORMULA (q:form)) [9]
      from MESON_TAC [SUBFORMULA_REFL];
    ((p:form) = Not (q:form) \/
     (?(r:form).
          (p:form) SUBFORMULA (r:form) /\
          (r:form) IN (MINOR:form->form->bool) (Not (q:form)))) =
    ((p:form) = Not (q:form) \/ (p:form) SUBFORMULA (q:form)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MINOR_CLAUSES; IN_INSERT; NOT_IN_EMPTY]),9;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SUBFORMULA_CASES_L]),10;
  !(q:form) (p:form) (r:form).
      ((p:form) SUBFORMULA (q:form) && (r:form)) =
      ((p:form) = (q:form) && (r:form) \/
       (p:form) SUBFORMULA (q:form) \/
       (p:form) SUBFORMULA (r:form)) [11]
  proof
    let q p r be form;
    ((p:form) = (q:form) && (r:form) \/
    (?(r':form).
        (p:form) SUBFORMULA (r':form) /\
        ((r':form) = (q:form) \/ (r':form) = (r:form)))) =
    ((p:form) = (q:form) && (r:form) \/
    (p:form) SUBFORMULA (q:form) \/
    (p:form) SUBFORMULA (r:form)) [12] from MESON_TAC [SUBFORMULA_REFL];
    ((p:form) = (q:form) && (r:form) \/
     (?(r':form).
          (p:form) SUBFORMULA (r':form) /\
          (r':form) IN (MINOR:form->form->bool) ((q:form) && (r:form)))) =
    ((p:form) = (q:form) && (r:form) \/
     (p:form) SUBFORMULA (q:form) \/
     (p:form) SUBFORMULA (r:form)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MINOR_CLAUSES; IN_INSERT; NOT_IN_EMPTY]),12;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SUBFORMULA_CASES_L]),13;
  !(p:form) (q:form) (r:form).
      ((p:form) SUBFORMULA (q:form) && (r:form)) =
      ((p:form) = (q:form) && (r:form) \/
       (p:form) SUBFORMULA (q:form) \/
       (p:form) SUBFORMULA (r:form)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),11;
  !(q:form) (p:form) (r:form).
      ((p:form) SUBFORMULA (q:form) || (r:form)) =
      ((p:form) = (q:form) || (r:form) \/
       (p:form) SUBFORMULA (q:form) \/
       (p:form) SUBFORMULA (r:form)) [15]
  proof
    let q p r be form;
    ((p:form) = (q:form) || (r:form) \/
    (?(r':form).
        (p:form) SUBFORMULA (r':form) /\
        ((r':form) = (q:form) \/ (r':form) = (r:form)))) =
    ((p:form) = (q:form) || (r:form) \/
    (p:form) SUBFORMULA (q:form) \/
    (p:form) SUBFORMULA (r:form)) [16] from MESON_TAC [SUBFORMULA_REFL];
    ((p:form) = (q:form) || (r:form) \/
     (?(r':form).
          (p:form) SUBFORMULA (r':form) /\
          (r':form) IN (MINOR:form->form->bool) ((q:form) || (r:form)))) =
    ((p:form) = (q:form) || (r:form) \/
     (p:form) SUBFORMULA (q:form) \/
     (p:form) SUBFORMULA (r:form)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MINOR_CLAUSES; IN_INSERT; NOT_IN_EMPTY]),16;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SUBFORMULA_CASES_L]),17;
  !(p:form) (q:form) (r:form).
      ((p:form) SUBFORMULA (q:form) || (r:form)) =
      ((p:form) = (q:form) || (r:form) \/
       (p:form) SUBFORMULA (q:form) \/
       (p:form) SUBFORMULA (r:form)) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),15;
  !(q:form) (p:form) (r:form).
      ((p:form) SUBFORMULA (q:form) --> (r:form)) =
      ((p:form) = (q:form) --> (r:form) \/
       (p:form) SUBFORMULA (q:form) \/
       (p:form) SUBFORMULA (r:form)) [19]
  proof
    let q p r be form;
    ((p:form) = (q:form) --> (r:form) \/
    (?(r':form).
        (p:form) SUBFORMULA (r':form) /\
        ((r':form) = (q:form) \/ (r':form) = (r:form)))) =
    ((p:form) = (q:form) --> (r:form) \/
    (p:form) SUBFORMULA (q:form) \/
    (p:form) SUBFORMULA (r:form)) [20] from MESON_TAC [SUBFORMULA_REFL];
    ((p:form) = (q:form) --> (r:form) \/
     (?(r':form).
          (p:form) SUBFORMULA (r':form) /\
          (r':form) IN (MINOR:form->form->bool) ((q:form) --> (r:form)))) =
    ((p:form) = (q:form) --> (r:form) \/
     (p:form) SUBFORMULA (q:form) \/
     (p:form) SUBFORMULA (r:form)) [21]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MINOR_CLAUSES; IN_INSERT; NOT_IN_EMPTY]),20;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SUBFORMULA_CASES_L]),21;
  !(p:form) (q:form) (r:form).
      ((p:form) SUBFORMULA (q:form) --> (r:form)) =
      ((p:form) = (q:form) --> (r:form) \/
       (p:form) SUBFORMULA (q:form) \/
       (p:form) SUBFORMULA (r:form)) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),19;
  !(q:form) (p:form) (r:form).
      ((p:form) SUBFORMULA (q:form) <-> (r:form)) =
      ((p:form) = (q:form) <-> (r:form) \/
       (p:form) SUBFORMULA (q:form) \/
       (p:form) SUBFORMULA (r:form)) [23]
  proof
    let q p r be form;
    ((p:form) = (q:form) <-> (r:form) \/
    (?(r':form).
        (p:form) SUBFORMULA (r':form) /\
        ((r':form) = (q:form) \/ (r':form) = (r:form)))) =
    ((p:form) = (q:form) <-> (r:form) \/
    (p:form) SUBFORMULA (q:form) \/
    (p:form) SUBFORMULA (r:form)) [24] from MESON_TAC [SUBFORMULA_REFL];
    ((p:form) = (q:form) <-> (r:form) \/
     (?(r':form).
          (p:form) SUBFORMULA (r':form) /\
          (r':form) IN (MINOR:form->form->bool) ((q:form) <-> (r:form)))) =
    ((p:form) = (q:form) <-> (r:form) \/
     (p:form) SUBFORMULA (q:form) \/
     (p:form) SUBFORMULA (r:form)) [25]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MINOR_CLAUSES; IN_INSERT; NOT_IN_EMPTY]),24;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SUBFORMULA_CASES_L]),25;
  !(p:form) (q:form) (r:form).
      ((p:form) SUBFORMULA (q:form) <-> (r:form)) =
      ((p:form) = (q:form) <-> (r:form) \/
       (p:form) SUBFORMULA (q:form) \/
       (p:form) SUBFORMULA (r:form)) [26]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),23;
  !(p:form) (q:form).
      ((p:form) SUBFORMULA Box (q:form)) =
      ((p:form) = Box (q:form) \/ (p:form) SUBFORMULA (q:form)) [27]
  proof
    let p q be form;
    ((p:form) = Box (q:form) \/
    (?(r:form). (p:form) SUBFORMULA (r:form) /\ (r:form) = (q:form))) =
    ((p:form) = Box (q:form) \/ (p:form) SUBFORMULA (q:form)) [28]
      from MESON_TAC [SUBFORMULA_REFL];
    ((p:form) = Box (q:form) \/
     (?(r:form).
          (p:form) SUBFORMULA (r:form) /\
          (r:form) IN (MINOR:form->form->bool) (Box (q:form)))) =
    ((p:form) = Box (q:form) \/ (p:form) SUBFORMULA (q:form)) [29]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MINOR_CLAUSES; IN_INSERT; NOT_IN_EMPTY]),28;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SUBFORMULA_CASES_L]),29;
qed by MIZ3_HOL_BRANCHES [] 9 (REPEAT CONJ_TAC),2,4,6,8,14,18,22,26,27;
|miz}));;

let SUBFORMULA_LIST = Miz3_inline.prove
 (`!p. ?X. NOREPETITION X /\ (!q. MEM q X <=> q SUBFORMULA p)`,
  ("@binding:GL/modal.ml:193:4:SUBFORMULA_LIST:0", {miz|!(p:form).
    ?(X:(form)list).
        (NOREPETITION:(form)list->bool) (X:(form)list) /\
        (!(q:form).
             (MEM:form->(form)list->bool) (q:form) (X:(form)list) =
             ((q:form) SUBFORMULA (p:form))) [1]
proof
  let p be form;
  (NOREPETITION:(form)list->bool)
  ((list_of_set:(form->bool)->(form)list)
  {(q:form) | (q:form) SUBFORMULA (p:form)}) [2]
    by SIMP_TAC [NOREPETITION_LIST_OF_SET; FINITE_SUBFORMULA];
  ((((/\) :bool->bool->bool)
    ((NOREPETITION :(form)list->bool)
     ((list_of_set :(form->bool)->(form)list)
      ((GSPEC :(form->bool)->form->bool)
       (\(v :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((SETSPEC :form->bool->form->bool) (v :form))
            ((((SUBFORMULA) :form->form->bool) (q :form)) (p :form)))
           (q :form)))))))))
   (((!) :(form->bool)->bool)
    (\(q :form).
     ((((=) :bool->bool->bool)
       (((MEM :form->(form)list->bool) (q :form))
        ((list_of_set :(form->bool)->(form)list)
         ((GSPEC :(form->bool)->form->bool)
          (\(v :form).
           (((?) :(form->bool)->bool)
            (\(q :form).
             ((((SETSPEC :form->bool->form->bool) (v :form))
               ((((SUBFORMULA) :form->form->bool) (q :form)) (p :form)))
              (q :form)))))))))
      ((((SUBFORMULA) :form->form->bool) (q :form)) (p :form)))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FINITE_SUBFORMULA; MEM_LIST_OF_SET; IN_ELIM_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "list_of_set {q | q SUBFORMULA p}")),3;
|miz}));;
  MATCH_MP_TAC NOREPETITION_LIST_OF_SET

(* ------------------------------------------------------------------------- *)
(* Cardinality of the type of formulae.                                      *)
(* ------------------------------------------------------------------------- *)

let COUNTABLE_FORM = Miz3_inline.prove
 (`COUNTABLE (:form)`,
  ("@binding:GL/modal.ml:204:4:COUNTABLE_FORM:0", {miz|(COUNTABLE:(form->bool)->bool) (:form) [1]
proof
  !(size:form->num).
      (size:form->num) (False:form) = 0 /\
      (size:form->num) (True:form) = 0 /\
      (!(a:(char)list).
           (size:form->num) ((Atom:(char)list->form) (a:(char)list)) =
           0) /\
      (!(p:form).
           (size:form->num) (Not (p:form)) =
           (size:form->num) (p:form) + 1) /\
      (!(p:form) (q:form).
           (size:form->num) ((p:form) && (q:form)) =
           (MAX:num->num->num) ((size:form->num) (p:form))
           ((size:form->num) (q:form)) +
           1) /\
      (!(p:form) (q:form).
           (size:form->num) ((p:form) || (q:form)) =
           (MAX:num->num->num) ((size:form->num) (p:form))
           ((size:form->num) (q:form)) +
           1) /\
      (!(p:form) (q:form).
           (size:form->num) ((p:form) --> (q:form)) =
           (MAX:num->num->num) ((size:form->num) (p:form))
           ((size:form->num) (q:form)) +
           1) /\
      (!(p:form) (q:form).
           (size:form->num) ((p:form) <-> (q:form)) =
           (MAX:num->num->num) ((size:form->num) (p:form))
           ((size:form->num) (q:form)) +
           1) /\
      (!(p:form).
           (size:form->num) (Box (p:form)) =
           (size:form->num) (p:form) + 1)
      ==> (COUNTABLE:(form->bool)->bool) (:form) [2]
  proof
    let size be form->num;
    assume (size:form->num) (False:form) = 0 /\
           (size:form->num) (True:form) = 0 /\
           (!(a:(char)list).
                (size:form->num)
                ((Atom:(char)list->form) (a:(char)list)) =
                0) /\
           (!(p:form).
                (size:form->num) (Not (p:form)) =
                (size:form->num) (p:form) + 1) /\
           (!(p:form) (q:form).
                (size:form->num) ((p:form) && (q:form)) =
                (MAX:num->num->num) ((size:form->num) (p:form))
                ((size:form->num) (q:form)) +
                1) /\
           (!(p:form) (q:form).
                (size:form->num) ((p:form) || (q:form)) =
                (MAX:num->num->num) ((size:form->num) (p:form))
                ((size:form->num) (q:form)) +
                1) /\
           (!(p:form) (q:form).
                (size:form->num) ((p:form) --> (q:form)) =
                (MAX:num->num->num) ((size:form->num) (p:form))
                ((size:form->num) (q:form)) +
                1) /\
           (!(p:form) (q:form).
                (size:form->num) ((p:form) <-> (q:form)) =
                (MAX:num->num->num) ((size:form->num) (p:form))
                ((size:form->num) (q:form)) +
                1) /\
           (!(p:form).
                (size:form->num) (Box (p:form)) =
                (size:form->num) (p:form) + 1) [3];
    !(u:num->form->bool).
        (!(n:num).
             {(p:form) | (size:form->num) (p:form) < (n:num)} =
             (u:num->form->bool) (n:num))
        ==> (COUNTABLE:(form->bool)->bool) (:form) [4]
    proof
      let u be num->form->bool;
      assume !(n:num).
                 {(p:form) | (size:form->num) (p:form) < (n:num)} =
                 (u:num->form->bool) (n:num) [5];
      !(p:form).
          ?(t:form->bool).
              (?(n:num).
                   !(x:form).
                       ((x:form) IN (t:form->bool)) =
                       ((x:form) IN (u:num->form->bool) (n:num))) /\
              (p:form) IN (t:form->bool) [6]
      proof
        let p be form;
        ?(n:num).
            !(x:form).
                ((size:form->num) (x:form) <
                 (size:form->num) (p:form) + 1) =
                ((size:form->num) (x:form) < (n:num)) [7]
          by MIZ3_HOL_CONTEXT ["size"] (MESON_TAC []),3;
        ((((/\) :bool->bool->bool)
          (((?) :(num->bool)->bool)
           (\(n :num).
            (((!) :(form->bool)->bool)
             (\(x :form).
              ((((=) :bool->bool->bool)
                ((((IN) :form->(form->bool)->bool) (x :form))
                 ((GSPEC :(form->bool)->form->bool)
                  (\(v :form).
                   (((?) :(form->bool)->bool)
                    (\(p' :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((<) :num->num->bool)
                         ((size :form->num) (p' :form)))
                        ((((+) :num->num->num)
                          ((size :form->num) (p :form)))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))) (p' :form))))))))
               ((((IN) :form->(form->bool)->bool) (x :form))
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((<) :num->num->bool)
                        ((size :form->num) (p :form))) (n :num)))
                     (p :form)))))))))))))
         ((((IN) :form->(form->bool)->bool) (p :form))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :(form->bool)->bool)
             (\(p' :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((<) :num->num->bool) ((size :form->num) (p' :form)))
                 ((((+) :num->num->num) ((size :form->num) (p :form)))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               (p' :form)))))))) [8]
          by MIZ3_HOL_BRANCHES ["size"] 1 (REWRITE_TAC [IN_ELIM_THM; ARITH_RULE (parse_term "m < m + 1")]),3,7;
        (?(n:num).
             !(x:form).
                 ((x:form) IN
                  (u:num->form->bool) ((size:form->num) (p:form) + 1)) =
                 ((x:form) IN (u:num->form->bool) (n:num))) /\
        (p:form) IN (u:num->form->bool) ((size:form->num) (p:form) + 1) [9]
          by MIZ3_HOL_BRANCHES ["size"; "u"] 1 (REMOVE_THEN "u" (fun th -> REWRITE_TAC [GSYM th])),3,5,8;
      qed
        by MIZ3_HOL_BRANCHES ["size"; "u"] 1 (EXISTS_TAC (parse_term "u (size (p:form)+1):form->bool")),3,5,9;
      !(x:form).
          ?(t:form->bool).
              (?(n:num).
                   !(x:form).
                       ((x:form) IN (t:form->bool)) =
                       ((x:form) IN (u:num->form->bool) (n:num))) /\
              (x:form) IN (t:form->bool) [10]
        by MIZ3_HOL_BRANCHES ["size"; "u"] 1 (X_GEN_TAC (parse_term "p:form")),3,5,6;
      (:form) =
      (UNIONS:((form->bool)->bool)->form->bool)
      {(u:num->form->bool) (n:num) | (n:num) IN (:num)} [11]
        by MIZ3_HOL_BRANCHES ["size"; "u"] 1 (REWRITE_TAC [EXTENSION; IN_UNIV; IN_UNIONS; IN_ELIM_THM]),3,5,10;
      !(n:num).
          ?(x:num).
              (u:num->form->bool) (n:num) = (u:num->form->bool) (x:num) [12]
        by MIZ3_HOL_CONTEXT ["size"; "u"] (MESON_TAC []),3,5;
      {(u:num->form->bool) (n:num) | (n:num) IN (:num)} SUBSET
      (IMAGE:(num->form->bool)->(num->bool)->(form->bool)->bool)
      (u:num->form->bool)
      (:num) [13]
        by MIZ3_HOL_BRANCHES ["size"; "u"] 1 (REWRITE_TAC [SUBSET; FORALL_IN_GSPEC; IN_IMAGE; IN_UNIV]),3,5,12;
      (COUNTABLE:((form->bool)->bool)->bool)
      ((IMAGE:(num->form->bool)->(num->bool)->(form->bool)->bool)
       (u:num->form->bool)
      (:num)) /\
      {(u:num->form->bool) (n:num) | (n:num) IN (:num)} SUBSET
      (IMAGE:(num->form->bool)->(num->bool)->(form->bool)->bool)
      (u:num->form->bool)
      (:num) [14]
        by MIZ3_HOL_BRANCHES ["size"; "u"] 1 (SIMP_TAC [NUM_COUNTABLE; COUNTABLE_IMAGE]),3,5,13;
      ?(t:(form->bool)->bool).
          (COUNTABLE:((form->bool)->bool)->bool) (t:(form->bool)->bool) /\
          {(u:num->form->bool) (n:num) | (n:num) IN (:num)} SUBSET
          (t:(form->bool)->bool) [15]
        by MIZ3_HOL_BRANCHES ["size"; "u"] 1 (EXISTS_TAC (parse_term "IMAGE u (:num):(form->bool)->bool")),3,5,14;
      (COUNTABLE:((form->bool)->bool)->bool)
      {(u:num->form->bool) (n:num) | (n:num) IN (:num)} [16]
        by MIZ3_HOL_BRANCHES ["size"; "u"] 1 (MATCH_MP_TAC COUNTABLE_SUBSET),3,5,15;
      (COUNTABLE:(form->bool)->bool)
      {(p:form) | (size:form->num) (p:form) < 0} [17]
        by MIZ3_HOL_CONTEXT ["size"] (REWRITE_TAC
  [ARITH_RULE (parse_term "!n. ~(n < 0)"); EMPTY_GSPEC; COUNTABLE_EMPTY]),3;
      (COUNTABLE:(form->bool)->bool) ((u:num->form->bool) 0) [18]
        by MIZ3_HOL_BRANCHES ["size"; "u"] 1 (REMOVE_THEN "u" (fun th -> REWRITE_TAC [GSYM th])),3,5,17;
      !(n:num).
          (COUNTABLE:(form->bool)->bool) ((u:num->form->bool) (n:num))
          ==> (COUNTABLE:(form->bool)->bool)
              ((u:num->form->bool) ((SUC:num->num) (n:num))) [19]
      proof
        let n be num;
        assume (COUNTABLE:(form->bool)->bool)
               ((u:num->form->bool) (n:num)) [20];
        (COUNTABLE:(form->bool)->bool)
        ((IMAGE:((char)list->form)->((char)list->bool)->form->bool)
         (Atom:(char)list->form)
        (:(char)list)) /\
        (COUNTABLE:(form->bool)->bool)
        ((IMAGE:(form->form)->(form->bool)->form->bool)
         ((Not):form->form)
        ((u:num->form->bool) (n:num))) /\
        (COUNTABLE:(form->bool)->bool)
        ((IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
         (\((op:form->form->form),(p:form),(q:form)).
              (op:form->form->form) (p:form) (q:form))
        ({((&&):form->form->form), ((||):form->form->form),
          ((-->):form->form->form), ((<->):form->form->form)} CROSS
         (u:num->form->bool) (n:num) CROSS
         (u:num->form->bool) (n:num))) /\
        (COUNTABLE:(form->bool)->bool)
        ((IMAGE:(form->form)->(form->bool)->form->bool)
         ((Box):form->form)
        ((u:num->form->bool) (n:num))) [21] by MIZ3_HOL_CONTEXT ["size"; "u"; "ind"] (ASM_SIMP_TAC
  [COUNTABLE_IMAGE;
  COUNTABLE_STRING;
  COUNTABLE_CROSS;
  COUNTABLE_INSERT;
  COUNTABLE_EMPTY]),3,5,20;
        (COUNTABLE:(form->bool)->bool)
        ((u:num->form->bool) (n:num) UNION
         {(True:form), (False:form)} UNION
         (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
         (Atom:(char)list->form)
         (:(char)list) UNION
         (IMAGE:(form->form)->(form->bool)->form->bool)
         ((Not):form->form)
         ((u:num->form->bool) (n:num)) UNION
         (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
         (\((op:form->form->form),(p:form),(q:form)).
              (op:form->form->form) (p:form) (q:form))
         ({((&&):form->form->form), ((||):form->form->form),
           ((-->):form->form->form), ((<->):form->form->form)} CROSS
          (u:num->form->bool) (n:num) CROSS
          (u:num->form->bool) (n:num)) UNION
         (IMAGE:(form->form)->(form->bool)->form->bool)
         ((Box):form->form)
         ((u:num->form->bool) (n:num))) [22]
          by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"] 1 (ASM_REWRITE_TAC [COUNTABLE_UNION; COUNTABLE_INSERT; COUNTABLE_EMPTY]),3,5,20,21;
        !(p:form) (n:num).
            ((size:form->num) (p:form) < (n:num)) =
            ((p:form) IN
             {(p:form) | (size:form->num) (p:form) < (n:num)}) [23]
          by MIZ3_HOL_CONTEXT ["size"; "u"; "ind"] (SET_TAC []),3,5,20;
        !(p:form) (n:num).
            ((size:form->num) (p:form) < (n:num)) =
            ((p:form) IN (u:num->form->bool) (n:num)) [24]
          by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"] 1 (USE_THEN "u" (fun th -> REWRITE_TAC [GSYM th])),3,5,20,23;
        (!(p:form) (n:num).
             ((size:form->num) (p:form) < (n:num)) =
             ((p:form) IN (u:num->form->bool) (n:num)))
        ==> (!(p:form).
                 (size:form->num) (p:form) < (SUC:num->num) (n:num)
                 ==> (p:form) IN
                     (u:num->form->bool) (n:num) UNION
                     {(True:form), (False:form)} UNION
                     (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                     (Atom:(char)list->form)
                     (:(char)list) UNION
                     (IMAGE:(form->form)->(form->bool)->form->bool)
                     ((Not):form->form)
                     ((u:num->form->bool) (n:num)) UNION
                     (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                     (\((op:form->form->form),(p:form),(q:form)).
                          (op:form->form->form) (p:form) (q:form))
                     ({((&&):form->form->form),
                       ((||):form->form->form),
                       ((-->):form->form->form),
                       ((<->):form->form->form)} CROSS
                      (u:num->form->bool) (n:num) CROSS
                      (u:num->form->bool) (n:num)) UNION
                     (IMAGE:(form->form)->(form->bool)->form->bool)
                     ((Box):form->form)
                     ((u:num->form->bool) (n:num))) [25]
        proof
          assume !(p:form) (n:num).
                     ((size:form->num) (p:form) < (n:num)) =
                     ((p:form) IN (u:num->form->bool) (n:num)) [26];
          (((!) :(form->bool)->bool)
           (\(p :form).
            (((!) :(form->bool)->bool)
             (\(q :form).
              (((!) :(num->bool)->bool)
               (\(n :num).
                ((((=) :bool->bool->bool)
                  ((((<) :num->num->bool)
                    (((MAX :num->num->num)
                      ((size :form->num) (p :form)))
                     ((size :form->num) (q :form)))) (n :num)))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    ((GSPEC :(form->bool)->form->bool)
                     (\(v :form).
                      (((?) :(form->bool)->bool)
                       (\(p :form).
                        ((((SETSPEC :form->bool->form->bool) (v :form))
                          ((((<) :num->num->bool)
                            ((size :form->num) (p :form))) (n :num)))
                         (p :form))))))))
                  ((((IN) :form->(form->bool)->bool) (q :form))
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :(form->bool)->bool)
                      (\(p :form).
                       ((((SETSPEC :form->bool->form->bool) (v :form))
                         ((((<) :num->num->bool)
                           ((size :form->num) (p :form))) (n :num)))
                        (p :form))))))))))))))) [27]
            by MIZ3_HOL_CONTEXT ["size"; "u"; "ind"; "u_alt"] (SET_TAC [ARITH_RULE (parse_term "!p q n. MAX p q < n <=> p < n /\\ q < n")]),3,5,20,26;
          !(p:form) (q:form) (n:num).
              ((MAX:num->num->num) ((size:form->num) (p:form))
               ((size:form->num) (q:form)) <
               (n:num)) =
              ((p:form) IN (u:num->form->bool) (n:num) /\
               (q:form) IN (u:num->form->bool) (n:num)) [28]
            by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"] 1 (USE_THEN "u" (fun th -> REWRITE_TAC [GSYM th])),3,5,20,26,27;
          (!(p:form) (q:form) (n:num).
               ((MAX:num->num->num) ((size:form->num) (p:form))
                ((size:form->num) (q:form)) <
                (n:num)) =
               ((p:form) IN (u:num->form->bool) (n:num) /\
                (q:form) IN (u:num->form->bool) (n:num)))
          ==> (!(p:form).
                   (size:form->num) (p:form) < (SUC:num->num) (n:num)
                   ==> (p:form) IN
                       (u:num->form->bool) (n:num) UNION
                       {(True:form), (False:form)} UNION
                       (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                       (Atom:(char)list->form)
                       (:(char)list) UNION
                       (IMAGE:(form->form)->(form->bool)->form->bool)
                       ((Not):form->form)
                       ((u:num->form->bool) (n:num)) UNION
                       (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                       (\((op:form->form->form),(p:form),(q:form)).
                            (op:form->form->form) (p:form) (q:form))
                       ({((&&):form->form->form),
                         ((||):form->form->form),
                         ((-->):form->form->form),
                         ((<->):form->form->form)} CROSS
                        (u:num->form->bool) (n:num) CROSS
                        (u:num->form->bool) (n:num)) UNION
                       (IMAGE:(form->form)->(form->bool)->form->bool)
                       ((Box):form->form)
                       ((u:num->form->bool) (n:num))) [29]
          proof
            assume !(p:form) (q:form) (n:num).
                   ((MAX:num->num->num) ((size:form->num) (p:form))
                   ((size:form->num) (q:form)) <
                   (n:num)) =
                   ((p:form) IN (u:num->form->bool) (n:num) /\
                   (q:form) IN (u:num->form->bool) (n:num)) [30];
            !(p:form).
                (size:form->num) (p:form) < (SUC:num->num) (n:num)
                ==> (p:form) IN
                    (u:num->form->bool) (n:num) UNION
                    {(True:form), (False:form)} UNION
                    (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                    (Atom:(char)list->form)
                    (:(char)list) UNION
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Not):form->form)
                    ((u:num->form->bool) (n:num)) UNION
                    (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                    (\((op:form->form->form),(p:form),(q:form)).
                         (op:form->form->form) (p:form) (q:form))
                    ({((&&):form->form->form), ((||):form->form->form),
                      ((-->):form->form->form),
                      ((<->):form->form->form)} CROSS
                     (u:num->form->bool) (n:num) CROSS
                     (u:num->form->bool) (n:num)) UNION
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Box):form->form)
                    ((u:num->form->bool) (n:num)) [31]
            proof
              let p be form;
              (size:form->num) (False:form) < (SUC:num->num) (n:num)
              ==> (False:form) IN
                  (u:num->form->bool) (n:num) UNION
                  {(True:form), (False:form)} UNION
                  (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                  (Atom:(char)list->form)
                  (:(char)list) UNION
                  (IMAGE:(form->form)->(form->bool)->form->bool)
                  ((Not):form->form)
                  ((u:num->form->bool) (n:num)) UNION
                  (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                  (\((op:form->form->form),(p:form),(q:form)).
                       (op:form->form->form) (p:form) (q:form))
                  ({((&&):form->form->form), ((||):form->form->form),
                    ((-->):form->form->form), ((<->):form->form->form)} CROSS
                   (u:num->form->bool) (n:num) CROSS
                   (u:num->form->bool) (n:num)) UNION
                  (IMAGE:(form->form)->(form->bool)->form->bool)
                  ((Box):form->form)
                  ((u:num->form->bool) (n:num)) [32] by MIZ3_HOL_CONTEXT ["size"; "u"; "ind"; "u_alt"; "max"] (HYP REWRITE_TAC "size"
  [LT_0;
  IN_UNION;
  IN_INSERT;
  NOT_IN_EMPTY;
  distinctness "form";
  GSYM ADD1;
  LT_SUC]),3,5,20,26,30;
              (size:form->num) (True:form) < (SUC:num->num) (n:num)
              ==> (True:form) IN
                  (u:num->form->bool) (n:num) UNION
                  {(True:form), (False:form)} UNION
                  (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                  (Atom:(char)list->form)
                  (:(char)list) UNION
                  (IMAGE:(form->form)->(form->bool)->form->bool)
                  ((Not):form->form)
                  ((u:num->form->bool) (n:num)) UNION
                  (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                  (\((op:form->form->form),(p:form),(q:form)).
                       (op:form->form->form) (p:form) (q:form))
                  ({((&&):form->form->form), ((||):form->form->form),
                    ((-->):form->form->form), ((<->):form->form->form)} CROSS
                   (u:num->form->bool) (n:num) CROSS
                   (u:num->form->bool) (n:num)) UNION
                  (IMAGE:(form->form)->(form->bool)->form->bool)
                  ((Box):form->form)
                  ((u:num->form->bool) (n:num)) [33] by MIZ3_HOL_CONTEXT ["size"; "u"; "ind"; "u_alt"; "max"] (HYP REWRITE_TAC "size"
  [LT_0;
  IN_UNION;
  IN_INSERT;
  NOT_IN_EMPTY;
  distinctness "form";
  GSYM ADD1;
  LT_SUC]),3,5,20,26,30;
              !(a:(char)list).
                  (size:form->num)
                  ((Atom:(char)list->form) (a:(char)list)) <
                  (SUC:num->num) (n:num)
                  ==> (Atom:(char)list->form) (a:(char)list) IN
                      (u:num->form->bool) (n:num) UNION
                      {(True:form), (False:form)} UNION
                      (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                      (Atom:(char)list->form)
                      (:(char)list) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Not):form->form)
                      ((u:num->form->bool) (n:num)) UNION
                      (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                      (\((op:form->form->form),(p:form),(q:form)).
                           (op:form->form->form) (p:form) (q:form))
                      ({((&&):form->form->form),
                        ((||):form->form->form),
                        ((-->):form->form->form),
                        ((<->):form->form->form)} CROSS
                       (u:num->form->bool) (n:num) CROSS
                       (u:num->form->bool) (n:num)) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Box):form->form)
                      ((u:num->form->bool) (n:num)) [34]
              proof
                let a be (char)list;
                (Atom:(char)list->form) (a:(char)list) IN
                (u:num->form->bool) (n:num) \/
                (Atom:(char)list->form) (a:(char)list) IN
                (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                (Atom:(char)list->form)
                (:(char)list) \/
                (Atom:(char)list->form) (a:(char)list) IN
                (IMAGE:(form->form)->(form->bool)->form->bool)
                ((Not):form->form)
                ((u:num->form->bool) (n:num)) \/
                (Atom:(char)list->form) (a:(char)list) IN
                (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                (\((op:form->form->form),(p:form),(q:form)).
                     (op:form->form->form) (p:form) (q:form))
                ({((&&):form->form->form), ((||):form->form->form),
                  ((-->):form->form->form), ((<->):form->form->form)} CROSS
                 (u:num->form->bool) (n:num) CROSS
                 (u:num->form->bool) (n:num)) \/
                (Atom:(char)list->form) (a:(char)list) IN
                (IMAGE:(form->form)->(form->bool)->form->bool)
                ((Box):form->form)
                ((u:num->form->bool) (n:num)) [35]
                  by MIZ3_HOL_CONTEXT ["size"; "u"; "ind"; "u_alt"; "max"] (ASM_SIMP_TAC [FUN_IN_IMAGE; IN_UNIV]),3,5,20,26,30;
              qed by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (HYP REWRITE_TAC "size"
  [LT_0;
  IN_UNION;
  IN_INSERT;
  NOT_IN_EMPTY;
  distinctness "form";
  GSYM ADD1;
  LT_SUC]),3,5,20,26,30,35;
              !(a:form).
                  (size:form->num) (Not (a:form)) <
                  (SUC:num->num) (n:num)
                  ==> Not (a:form) IN
                      (u:num->form->bool) (n:num) UNION
                      {(True:form), (False:form)} UNION
                      (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                      (Atom:(char)list->form)
                      (:(char)list) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Not):form->form)
                      ((u:num->form->bool) (n:num)) UNION
                      (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                      (\((op:form->form->form),(p:form),(q:form)).
                           (op:form->form->form) (p:form) (q:form))
                      ({((&&):form->form->form),
                        ((||):form->form->form),
                        ((-->):form->form->form),
                        ((<->):form->form->form)} CROSS
                       (u:num->form->bool) (n:num) CROSS
                       (u:num->form->bool) (n:num)) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Box):form->form)
                      ((u:num->form->bool) (n:num)) [36]
              proof
                let a be form;
                (a:form) IN (u:num->form->bool) (n:num)
                ==> Not (a:form) IN (u:num->form->bool) (n:num) \/
                    Not (a:form) IN
                    (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                    (Atom:(char)list->form)
                    (:(char)list) \/
                    Not (a:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Not):form->form)
                    ((u:num->form->bool) (n:num)) \/
                    Not (a:form) IN
                    (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                    (\((op:form->form->form),(p:form),(q:form)).
                         (op:form->form->form) (p:form) (q:form))
                    ({((&&):form->form->form), ((||):form->form->form),
                      ((-->):form->form->form),
                      ((<->):form->form->form)} CROSS
                     (u:num->form->bool) (n:num) CROSS
                     (u:num->form->bool) (n:num)) \/
                    Not (a:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Box):form->form)
                    ((u:num->form->bool) (n:num)) [37]
                  by MIZ3_HOL_CONTEXT ["size"; "u"; "ind"; "u_alt"; "max"] (ASM_SIMP_TAC [FUN_IN_IMAGE; IN_UNIV]),3,5,20,26,30;
                (size:form->num) (a:form) < (n:num)
                ==> Not (a:form) IN (u:num->form->bool) (n:num) \/
                    Not (a:form) IN
                    (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                    (Atom:(char)list->form)
                    (:(char)list) \/
                    Not (a:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Not):form->form)
                    ((u:num->form->bool) (n:num)) \/
                    Not (a:form) IN
                    (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                    (\((op:form->form->form),(p:form),(q:form)).
                         (op:form->form->form) (p:form) (q:form))
                    ({((&&):form->form->form), ((||):form->form->form),
                      ((-->):form->form->form),
                      ((<->):form->form->form)} CROSS
                     (u:num->form->bool) (n:num) CROSS
                     (u:num->form->bool) (n:num)) \/
                    Not (a:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Box):form->form)
                    ((u:num->form->bool) (n:num)) [38]
                  by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (HYP REWRITE_TAC "u_alt max" []),3,5,20,26,30,37;
              qed by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (HYP REWRITE_TAC "size"
  [LT_0;
  IN_UNION;
  IN_INSERT;
  NOT_IN_EMPTY;
  distinctness "form";
  GSYM ADD1;
  LT_SUC]),3,5,20,26,30,38;
              !(a0:form) (a1:form).
                  (size:form->num) ((a0:form) && (a1:form)) <
                  (SUC:num->num) (n:num)
                  ==> (a0:form) && (a1:form) IN
                      (u:num->form->bool) (n:num) UNION
                      {(True:form), (False:form)} UNION
                      (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                      (Atom:(char)list->form)
                      (:(char)list) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Not):form->form)
                      ((u:num->form->bool) (n:num)) UNION
                      (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                      (\((op:form->form->form),(p:form),(q:form)).
                           (op:form->form->form) (p:form) (q:form))
                      ({((&&):form->form->form),
                        ((||):form->form->form),
                        ((-->):form->form->form),
                        ((<->):form->form->form)} CROSS
                       (u:num->form->bool) (n:num) CROSS
                       (u:num->form->bool) (n:num)) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Box):form->form)
                      ((u:num->form->bool) (n:num)) [39]
              proof
                let a0 a1 be form;
                (a0:form) IN (u:num->form->bool) (n:num) /\
                (a1:form) IN (u:num->form->bool) (n:num)
                ==> (a0:form) && (a1:form) IN
                    (u:num->form->bool) (n:num) \/
                    (?(p1:form->form->form) (p1':form) (p2:form).
                         (a0:form) && (a1:form) =
                         (p1:form->form->form) (p1':form) (p2:form) /\
                         ((p1:form->form->form) =
                          ((&&):form->form->form) \/
                          (p1:form->form->form) =
                          ((||):form->form->form) \/
                          (p1:form->form->form) =
                          ((-->):form->form->form) \/
                          (p1:form->form->form) =
                          ((<->):form->form->form)) /\
                         (p1':form) IN (u:num->form->bool) (n:num) /\
                         (p2:form) IN (u:num->form->bool) (n:num)) [40]
                  by MIZ3_HOL_CONTEXT ["size"; "u"; "ind"; "u_alt"; "max"] (MESON_TAC []),3,5,20,26,30;
                (a0:form) IN (u:num->form->bool) (n:num) /\
                (a1:form) IN (u:num->form->bool) (n:num)
                ==> (a0:form) && (a1:form) IN
                    (u:num->form->bool) (n:num) \/
                    (a0:form) && (a1:form) IN
                    (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                    (Atom:(char)list->form)
                    (:(char)list) \/
                    (a0:form) && (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Not):form->form)
                    ((u:num->form->bool) (n:num)) \/
                    (a0:form) && (a1:form) IN
                    (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                    (\((op:form->form->form),(p:form),(q:form)).
                         (op:form->form->form) (p:form) (q:form))
                    ({((&&):form->form->form), ((||):form->form->form),
                      ((-->):form->form->form),
                      ((<->):form->form->form)} CROSS
                     (u:num->form->bool) (n:num) CROSS
                     (u:num->form->bool) (n:num)) \/
                    (a0:form) && (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Box):form->form)
                    ((u:num->form->bool) (n:num)) [41] by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (REWRITE_TAC
  [IN_IMAGE;
  EXISTS_PAIR_THM;
  IN_CROSS;
  IN_INSERT;
  NOT_IN_EMPTY;
  distinctness "form";
  injectivity "form"]),3,5,20,26,30,40;
                (MAX:num->num->num) ((size:form->num) (a0:form))
                ((size:form->num) (a1:form)) <
                (n:num)
                ==> (a0:form) && (a1:form) IN
                    (u:num->form->bool) (n:num) \/
                    (a0:form) && (a1:form) IN
                    (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                    (Atom:(char)list->form)
                    (:(char)list) \/
                    (a0:form) && (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Not):form->form)
                    ((u:num->form->bool) (n:num)) \/
                    (a0:form) && (a1:form) IN
                    (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                    (\((op:form->form->form),(p:form),(q:form)).
                         (op:form->form->form) (p:form) (q:form))
                    ({((&&):form->form->form), ((||):form->form->form),
                      ((-->):form->form->form),
                      ((<->):form->form->form)} CROSS
                     (u:num->form->bool) (n:num) CROSS
                     (u:num->form->bool) (n:num)) \/
                    (a0:form) && (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Box):form->form)
                    ((u:num->form->bool) (n:num)) [42]
                  by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (HYP REWRITE_TAC "u_alt max" []),3,5,20,26,30,41;
              qed by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (HYP REWRITE_TAC "size"
  [LT_0;
  IN_UNION;
  IN_INSERT;
  NOT_IN_EMPTY;
  distinctness "form";
  GSYM ADD1;
  LT_SUC]),3,5,20,26,30,42;
              !(a0:form) (a1:form).
                  (size:form->num) ((a0:form) || (a1:form)) <
                  (SUC:num->num) (n:num)
                  ==> (a0:form) || (a1:form) IN
                      (u:num->form->bool) (n:num) UNION
                      {(True:form), (False:form)} UNION
                      (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                      (Atom:(char)list->form)
                      (:(char)list) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Not):form->form)
                      ((u:num->form->bool) (n:num)) UNION
                      (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                      (\((op:form->form->form),(p:form),(q:form)).
                           (op:form->form->form) (p:form) (q:form))
                      ({((&&):form->form->form),
                        ((||):form->form->form),
                        ((-->):form->form->form),
                        ((<->):form->form->form)} CROSS
                       (u:num->form->bool) (n:num) CROSS
                       (u:num->form->bool) (n:num)) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Box):form->form)
                      ((u:num->form->bool) (n:num)) [43]
              proof
                let a0 a1 be form;
                (a0:form) IN (u:num->form->bool) (n:num) /\
                (a1:form) IN (u:num->form->bool) (n:num)
                ==> (a0:form) || (a1:form) IN
                    (u:num->form->bool) (n:num) \/
                    (?(p1:form->form->form) (p1':form) (p2:form).
                         (a0:form) || (a1:form) =
                         (p1:form->form->form) (p1':form) (p2:form) /\
                         ((p1:form->form->form) =
                          ((&&):form->form->form) \/
                          (p1:form->form->form) =
                          ((||):form->form->form) \/
                          (p1:form->form->form) =
                          ((-->):form->form->form) \/
                          (p1:form->form->form) =
                          ((<->):form->form->form)) /\
                         (p1':form) IN (u:num->form->bool) (n:num) /\
                         (p2:form) IN (u:num->form->bool) (n:num)) [44]
                  by MIZ3_HOL_CONTEXT ["size"; "u"; "ind"; "u_alt"; "max"] (MESON_TAC []),3,5,20,26,30;
                (a0:form) IN (u:num->form->bool) (n:num) /\
                (a1:form) IN (u:num->form->bool) (n:num)
                ==> (a0:form) || (a1:form) IN
                    (u:num->form->bool) (n:num) \/
                    (a0:form) || (a1:form) IN
                    (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                    (Atom:(char)list->form)
                    (:(char)list) \/
                    (a0:form) || (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Not):form->form)
                    ((u:num->form->bool) (n:num)) \/
                    (a0:form) || (a1:form) IN
                    (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                    (\((op:form->form->form),(p:form),(q:form)).
                         (op:form->form->form) (p:form) (q:form))
                    ({((&&):form->form->form), ((||):form->form->form),
                      ((-->):form->form->form),
                      ((<->):form->form->form)} CROSS
                     (u:num->form->bool) (n:num) CROSS
                     (u:num->form->bool) (n:num)) \/
                    (a0:form) || (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Box):form->form)
                    ((u:num->form->bool) (n:num)) [45] by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (REWRITE_TAC
  [IN_IMAGE;
  EXISTS_PAIR_THM;
  IN_CROSS;
  IN_INSERT;
  NOT_IN_EMPTY;
  distinctness "form";
  injectivity "form"]),3,5,20,26,30,44;
                (MAX:num->num->num) ((size:form->num) (a0:form))
                ((size:form->num) (a1:form)) <
                (n:num)
                ==> (a0:form) || (a1:form) IN
                    (u:num->form->bool) (n:num) \/
                    (a0:form) || (a1:form) IN
                    (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                    (Atom:(char)list->form)
                    (:(char)list) \/
                    (a0:form) || (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Not):form->form)
                    ((u:num->form->bool) (n:num)) \/
                    (a0:form) || (a1:form) IN
                    (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                    (\((op:form->form->form),(p:form),(q:form)).
                         (op:form->form->form) (p:form) (q:form))
                    ({((&&):form->form->form), ((||):form->form->form),
                      ((-->):form->form->form),
                      ((<->):form->form->form)} CROSS
                     (u:num->form->bool) (n:num) CROSS
                     (u:num->form->bool) (n:num)) \/
                    (a0:form) || (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Box):form->form)
                    ((u:num->form->bool) (n:num)) [46]
                  by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (HYP REWRITE_TAC "u_alt max" []),3,5,20,26,30,45;
              qed by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (HYP REWRITE_TAC "size"
  [LT_0;
  IN_UNION;
  IN_INSERT;
  NOT_IN_EMPTY;
  distinctness "form";
  GSYM ADD1;
  LT_SUC]),3,5,20,26,30,46;
              !(a0:form) (a1:form).
                  (size:form->num) ((a0:form) --> (a1:form)) <
                  (SUC:num->num) (n:num)
                  ==> (a0:form) --> (a1:form) IN
                      (u:num->form->bool) (n:num) UNION
                      {(True:form), (False:form)} UNION
                      (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                      (Atom:(char)list->form)
                      (:(char)list) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Not):form->form)
                      ((u:num->form->bool) (n:num)) UNION
                      (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                      (\((op:form->form->form),(p:form),(q:form)).
                           (op:form->form->form) (p:form) (q:form))
                      ({((&&):form->form->form),
                        ((||):form->form->form),
                        ((-->):form->form->form),
                        ((<->):form->form->form)} CROSS
                       (u:num->form->bool) (n:num) CROSS
                       (u:num->form->bool) (n:num)) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Box):form->form)
                      ((u:num->form->bool) (n:num)) [47]
              proof
                let a0 a1 be form;
                (a0:form) IN (u:num->form->bool) (n:num) /\
                (a1:form) IN (u:num->form->bool) (n:num)
                ==> (a0:form) --> (a1:form) IN
                    (u:num->form->bool) (n:num) \/
                    (?(p1:form->form->form) (p1':form) (p2:form).
                         (a0:form) --> (a1:form) =
                         (p1:form->form->form) (p1':form) (p2:form) /\
                         ((p1:form->form->form) =
                          ((&&):form->form->form) \/
                          (p1:form->form->form) =
                          ((||):form->form->form) \/
                          (p1:form->form->form) =
                          ((-->):form->form->form) \/
                          (p1:form->form->form) =
                          ((<->):form->form->form)) /\
                         (p1':form) IN (u:num->form->bool) (n:num) /\
                         (p2:form) IN (u:num->form->bool) (n:num)) [48]
                  by MIZ3_HOL_CONTEXT ["size"; "u"; "ind"; "u_alt"; "max"] (MESON_TAC []),3,5,20,26,30;
                (a0:form) IN (u:num->form->bool) (n:num) /\
                (a1:form) IN (u:num->form->bool) (n:num)
                ==> (a0:form) --> (a1:form) IN
                    (u:num->form->bool) (n:num) \/
                    (a0:form) --> (a1:form) IN
                    (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                    (Atom:(char)list->form)
                    (:(char)list) \/
                    (a0:form) --> (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Not):form->form)
                    ((u:num->form->bool) (n:num)) \/
                    (a0:form) --> (a1:form) IN
                    (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                    (\((op:form->form->form),(p:form),(q:form)).
                         (op:form->form->form) (p:form) (q:form))
                    ({((&&):form->form->form), ((||):form->form->form),
                      ((-->):form->form->form),
                      ((<->):form->form->form)} CROSS
                     (u:num->form->bool) (n:num) CROSS
                     (u:num->form->bool) (n:num)) \/
                    (a0:form) --> (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Box):form->form)
                    ((u:num->form->bool) (n:num)) [49] by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (REWRITE_TAC
  [IN_IMAGE;
  EXISTS_PAIR_THM;
  IN_CROSS;
  IN_INSERT;
  NOT_IN_EMPTY;
  distinctness "form";
  injectivity "form"]),3,5,20,26,30,48;
                (MAX:num->num->num) ((size:form->num) (a0:form))
                ((size:form->num) (a1:form)) <
                (n:num)
                ==> (a0:form) --> (a1:form) IN
                    (u:num->form->bool) (n:num) \/
                    (a0:form) --> (a1:form) IN
                    (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                    (Atom:(char)list->form)
                    (:(char)list) \/
                    (a0:form) --> (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Not):form->form)
                    ((u:num->form->bool) (n:num)) \/
                    (a0:form) --> (a1:form) IN
                    (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                    (\((op:form->form->form),(p:form),(q:form)).
                         (op:form->form->form) (p:form) (q:form))
                    ({((&&):form->form->form), ((||):form->form->form),
                      ((-->):form->form->form),
                      ((<->):form->form->form)} CROSS
                     (u:num->form->bool) (n:num) CROSS
                     (u:num->form->bool) (n:num)) \/
                    (a0:form) --> (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Box):form->form)
                    ((u:num->form->bool) (n:num)) [50]
                  by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (HYP REWRITE_TAC "u_alt max" []),3,5,20,26,30,49;
              qed by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (HYP REWRITE_TAC "size"
  [LT_0;
  IN_UNION;
  IN_INSERT;
  NOT_IN_EMPTY;
  distinctness "form";
  GSYM ADD1;
  LT_SUC]),3,5,20,26,30,50;
              !(a0:form) (a1:form).
                  (size:form->num) ((a0:form) <-> (a1:form)) <
                  (SUC:num->num) (n:num)
                  ==> (a0:form) <-> (a1:form) IN
                      (u:num->form->bool) (n:num) UNION
                      {(True:form), (False:form)} UNION
                      (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                      (Atom:(char)list->form)
                      (:(char)list) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Not):form->form)
                      ((u:num->form->bool) (n:num)) UNION
                      (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                      (\((op:form->form->form),(p:form),(q:form)).
                           (op:form->form->form) (p:form) (q:form))
                      ({((&&):form->form->form),
                        ((||):form->form->form),
                        ((-->):form->form->form),
                        ((<->):form->form->form)} CROSS
                       (u:num->form->bool) (n:num) CROSS
                       (u:num->form->bool) (n:num)) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Box):form->form)
                      ((u:num->form->bool) (n:num)) [51]
              proof
                let a0 a1 be form;
                (a0:form) IN (u:num->form->bool) (n:num) /\
                (a1:form) IN (u:num->form->bool) (n:num)
                ==> (a0:form) <-> (a1:form) IN
                    (u:num->form->bool) (n:num) \/
                    (?(p1:form->form->form) (p1':form) (p2:form).
                         (a0:form) <-> (a1:form) =
                         (p1:form->form->form) (p1':form) (p2:form) /\
                         ((p1:form->form->form) =
                          ((&&):form->form->form) \/
                          (p1:form->form->form) =
                          ((||):form->form->form) \/
                          (p1:form->form->form) =
                          ((-->):form->form->form) \/
                          (p1:form->form->form) =
                          ((<->):form->form->form)) /\
                         (p1':form) IN (u:num->form->bool) (n:num) /\
                         (p2:form) IN (u:num->form->bool) (n:num)) [52]
                  by MIZ3_HOL_CONTEXT ["size"; "u"; "ind"; "u_alt"; "max"] (MESON_TAC []),3,5,20,26,30;
                (a0:form) IN (u:num->form->bool) (n:num) /\
                (a1:form) IN (u:num->form->bool) (n:num)
                ==> (a0:form) <-> (a1:form) IN
                    (u:num->form->bool) (n:num) \/
                    (a0:form) <-> (a1:form) IN
                    (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                    (Atom:(char)list->form)
                    (:(char)list) \/
                    (a0:form) <-> (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Not):form->form)
                    ((u:num->form->bool) (n:num)) \/
                    (a0:form) <-> (a1:form) IN
                    (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                    (\((op:form->form->form),(p:form),(q:form)).
                         (op:form->form->form) (p:form) (q:form))
                    ({((&&):form->form->form), ((||):form->form->form),
                      ((-->):form->form->form),
                      ((<->):form->form->form)} CROSS
                     (u:num->form->bool) (n:num) CROSS
                     (u:num->form->bool) (n:num)) \/
                    (a0:form) <-> (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Box):form->form)
                    ((u:num->form->bool) (n:num)) [53] by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (REWRITE_TAC
  [IN_IMAGE;
  EXISTS_PAIR_THM;
  IN_CROSS;
  IN_INSERT;
  NOT_IN_EMPTY;
  distinctness "form";
  injectivity "form"]),3,5,20,26,30,52;
                (MAX:num->num->num) ((size:form->num) (a0:form))
                ((size:form->num) (a1:form)) <
                (n:num)
                ==> (a0:form) <-> (a1:form) IN
                    (u:num->form->bool) (n:num) \/
                    (a0:form) <-> (a1:form) IN
                    (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                    (Atom:(char)list->form)
                    (:(char)list) \/
                    (a0:form) <-> (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Not):form->form)
                    ((u:num->form->bool) (n:num)) \/
                    (a0:form) <-> (a1:form) IN
                    (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                    (\((op:form->form->form),(p:form),(q:form)).
                         (op:form->form->form) (p:form) (q:form))
                    ({((&&):form->form->form), ((||):form->form->form),
                      ((-->):form->form->form),
                      ((<->):form->form->form)} CROSS
                     (u:num->form->bool) (n:num) CROSS
                     (u:num->form->bool) (n:num)) \/
                    (a0:form) <-> (a1:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Box):form->form)
                    ((u:num->form->bool) (n:num)) [54]
                  by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (HYP REWRITE_TAC "u_alt max" []),3,5,20,26,30,53;
              qed by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (HYP REWRITE_TAC "size"
  [LT_0;
  IN_UNION;
  IN_INSERT;
  NOT_IN_EMPTY;
  distinctness "form";
  GSYM ADD1;
  LT_SUC]),3,5,20,26,30,54;
              !(a:form).
                  (size:form->num) (Box (a:form)) <
                  (SUC:num->num) (n:num)
                  ==> Box (a:form) IN
                      (u:num->form->bool) (n:num) UNION
                      {(True:form), (False:form)} UNION
                      (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                      (Atom:(char)list->form)
                      (:(char)list) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Not):form->form)
                      ((u:num->form->bool) (n:num)) UNION
                      (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                      (\((op:form->form->form),(p:form),(q:form)).
                           (op:form->form->form) (p:form) (q:form))
                      ({((&&):form->form->form),
                        ((||):form->form->form),
                        ((-->):form->form->form),
                        ((<->):form->form->form)} CROSS
                       (u:num->form->bool) (n:num) CROSS
                       (u:num->form->bool) (n:num)) UNION
                      (IMAGE:(form->form)->(form->bool)->form->bool)
                      ((Box):form->form)
                      ((u:num->form->bool) (n:num)) [55]
              proof
                let a be form;
                (a:form) IN (u:num->form->bool) (n:num)
                ==> Box (a:form) IN (u:num->form->bool) (n:num) \/
                    Box (a:form) IN
                    (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                    (Atom:(char)list->form)
                    (:(char)list) \/
                    Box (a:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Not):form->form)
                    ((u:num->form->bool) (n:num)) \/
                    Box (a:form) IN
                    (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                    (\((op:form->form->form),(p:form),(q:form)).
                         (op:form->form->form) (p:form) (q:form))
                    ({((&&):form->form->form), ((||):form->form->form),
                      ((-->):form->form->form),
                      ((<->):form->form->form)} CROSS
                     (u:num->form->bool) (n:num) CROSS
                     (u:num->form->bool) (n:num)) \/
                    Box (a:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Box):form->form)
                    ((u:num->form->bool) (n:num)) [56]
                  by MIZ3_HOL_CONTEXT ["size"; "u"; "ind"; "u_alt"; "max"] (ASM_SIMP_TAC [FUN_IN_IMAGE; IN_UNIV]),3,5,20,26,30;
                (size:form->num) (a:form) < (n:num)
                ==> Box (a:form) IN (u:num->form->bool) (n:num) \/
                    Box (a:form) IN
                    (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                    (Atom:(char)list->form)
                    (:(char)list) \/
                    Box (a:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Not):form->form)
                    ((u:num->form->bool) (n:num)) \/
                    Box (a:form) IN
                    (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                    (\((op:form->form->form),(p:form),(q:form)).
                         (op:form->form->form) (p:form) (q:form))
                    ({((&&):form->form->form), ((||):form->form->form),
                      ((-->):form->form->form),
                      ((<->):form->form->form)} CROSS
                     (u:num->form->bool) (n:num) CROSS
                     (u:num->form->bool) (n:num)) \/
                    Box (a:form) IN
                    (IMAGE:(form->form)->(form->bool)->form->bool)
                    ((Box):form->form)
                    ((u:num->form->bool) (n:num)) [57]
                  by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (HYP REWRITE_TAC "u_alt max" []),3,5,20,26,30,56;
              qed by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (HYP REWRITE_TAC "size"
  [LT_0;
  IN_UNION;
  IN_INSERT;
  NOT_IN_EMPTY;
  distinctness "form";
  GSYM ADD1;
  LT_SUC]),3,5,20,26,30,57;
            qed
              by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 9 (exec_tactic "STRUCT_CASES_TAC (SPEC (parse_term \"p:form\") (cases \"form\"))"),3,5,20,26,30,32,33,34,36,39,43,47,51,55;
          qed
            by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"; "max"] 1 (ALL_TAC),3,5,20,26,30,31;
          !(p:form).
              (size:form->num) (p:form) < (SUC:num->num) (n:num)
              ==> (p:form) IN
                  (u:num->form->bool) (n:num) UNION
                  {(True:form), (False:form)} UNION
                  (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                  (Atom:(char)list->form)
                  (:(char)list) UNION
                  (IMAGE:(form->form)->(form->bool)->form->bool)
                  ((Not):form->form)
                  ((u:num->form->bool) (n:num)) UNION
                  (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                  (\((op:form->form->form),(p:form),(q:form)).
                       (op:form->form->form) (p:form) (q:form))
                  ({((&&):form->form->form), ((||):form->form->form),
                    ((-->):form->form->form), ((<->):form->form->form)} CROSS
                   (u:num->form->bool) (n:num) CROSS
                   (u:num->form->bool) (n:num)) UNION
                  (IMAGE:(form->form)->(form->bool)->form->bool)
                  ((Box):form->form)
                  ((u:num->form->bool) (n:num)) [58]
            by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"] 2 (CLAIM_TAC "max"
  (parse_term
     "!p q:form n:num. MAX (size p) (size q) < n <=> p IN u n /\\ q IN u n")),3,5,20,26,28,29;
        qed
          by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"; "u_alt"] 1 (ALL_TAC),3,5,20,26,58;
        !(p:form).
            (size:form->num) (p:form) < (SUC:num->num) (n:num)
            ==> (p:form) IN
                (u:num->form->bool) (n:num) UNION
                {(True:form), (False:form)} UNION
                (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
                (Atom:(char)list->form)
                (:(char)list) UNION
                (IMAGE:(form->form)->(form->bool)->form->bool)
                ((Not):form->form)
                ((u:num->form->bool) (n:num)) UNION
                (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
                (\((op:form->form->form),(p:form),(q:form)).
                     (op:form->form->form) (p:form) (q:form))
                ({((&&):form->form->form), ((||):form->form->form),
                  ((-->):form->form->form), ((<->):form->form->form)} CROSS
                 (u:num->form->bool) (n:num) CROSS
                 (u:num->form->bool) (n:num)) UNION
                (IMAGE:(form->form)->(form->bool)->form->bool)
                ((Box):form->form)
                ((u:num->form->bool) (n:num)) [59]
          by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"] 2 (CLAIM_TAC "u_alt" (parse_term "!p:form n:num. size p < n <=> p IN u n")),3,5,20,24,25;
        {(p:form) | (size:form->num) (p:form) < (SUC:num->num) (n:num)} SUBSET
        (u:num->form->bool) (n:num) UNION
        {(True:form), (False:form)} UNION
        (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
        (Atom:(char)list->form)
        (:(char)list) UNION
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((Not):form->form)
        ((u:num->form->bool) (n:num)) UNION
        (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
        (\((op:form->form->form),(p:form),(q:form)).
             (op:form->form->form) (p:form) (q:form))
        ({((&&):form->form->form), ((||):form->form->form),
          ((-->):form->form->form), ((<->):form->form->form)} CROSS
         (u:num->form->bool) (n:num) CROSS
         (u:num->form->bool) (n:num)) UNION
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((Box):form->form)
        ((u:num->form->bool) (n:num)) [60]
          by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"] 1 (REWRITE_TAC [SUBSET; FORALL_IN_GSPEC]),3,5,20,59;
        (u:num->form->bool) ((SUC:num->num) (n:num)) SUBSET
        (u:num->form->bool) (n:num) UNION
        {(True:form), (False:form)} UNION
        (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
        (Atom:(char)list->form)
        (:(char)list) UNION
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((Not):form->form)
        ((u:num->form->bool) (n:num)) UNION
        (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
        (\((op:form->form->form),(p:form),(q:form)).
             (op:form->form->form) (p:form) (q:form))
        ({((&&):form->form->form), ((||):form->form->form),
          ((-->):form->form->form), ((<->):form->form->form)} CROSS
         (u:num->form->bool) (n:num) CROSS
         (u:num->form->bool) (n:num)) UNION
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((Box):form->form)
        ((u:num->form->bool) (n:num)) [61]
          by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"] 1 (USE_THEN "u" ((o) ((o) SUBST1_TAC GSYM) (SPEC (parse_term "SUC n")))),3,5,20,60;
        (COUNTABLE:(form->bool)->bool)
        ((u:num->form->bool) (n:num) UNION
         {(True:form), (False:form)} UNION
         (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
         (Atom:(char)list->form)
         (:(char)list) UNION
         (IMAGE:(form->form)->(form->bool)->form->bool)
         ((Not):form->form)
         ((u:num->form->bool) (n:num)) UNION
         (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
         (\((op:form->form->form),(p:form),(q:form)).
              (op:form->form->form) (p:form) (q:form))
         ({((&&):form->form->form), ((||):form->form->form),
           ((-->):form->form->form), ((<->):form->form->form)} CROSS
          (u:num->form->bool) (n:num) CROSS
          (u:num->form->bool) (n:num)) UNION
         (IMAGE:(form->form)->(form->bool)->form->bool)
         ((Box):form->form)
         ((u:num->form->bool) (n:num))) /\
        (u:num->form->bool) ((SUC:num->num) (n:num)) SUBSET
        (u:num->form->bool) (n:num) UNION
        {(True:form), (False:form)} UNION
        (IMAGE:((char)list->form)->((char)list->bool)->form->bool)
        (Atom:(char)list->form)
        (:(char)list) UNION
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((Not):form->form)
        ((u:num->form->bool) (n:num)) UNION
        (IMAGE:((form->form->form)#form#form->form)->((form->form->form)#form#form->bool)->form->bool)
        (\((op:form->form->form),(p:form),(q:form)).
             (op:form->form->form) (p:form) (q:form))
        ({((&&):form->form->form), ((||):form->form->form),
          ((-->):form->form->form), ((<->):form->form->form)} CROSS
         (u:num->form->bool) (n:num) CROSS
         (u:num->form->bool) (n:num)) UNION
        (IMAGE:(form->form)->(form->bool)->form->bool)
        ((Box):form->form)
        ((u:num->form->bool) (n:num)) [62]
          by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"] 2 (CONJ_TAC),3,5,20,22,61;
        ?(t:form->bool).
            (COUNTABLE:(form->bool)->bool) (t:form->bool) /\
            (u:num->form->bool) ((SUC:num->num) (n:num)) SUBSET
            (t:form->bool) [63]
          by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"] 1 (EXISTS_TAC
  (parse_term
     "u (n:num) UNION\n     {True, False} UNION\n     IMAGE Atom (:string) UNION\n     IMAGE (Not) (u n) UNION\n     IMAGE (\\(op,p,q). op p q)\n           ({(&&),(||),(-->),(<->)} CROSS (u n) CROSS (u n)) UNION\n     IMAGE (Box) (u n)")),3,5,20,62;
        (COUNTABLE:(form->bool)->bool)
        ((u:num->form->bool) ((SUC:num->num) (n:num))) [64]
          by MIZ3_HOL_BRANCHES ["size"; "u"; "ind"] 1 (MATCH_MP_TAC COUNTABLE_SUBSET),3,5,20,63;
      qed
        by MIZ3_HOL_BRANCHES ["size"; "u"; ""] 1 (POP_ASSUM (LABEL_TAC "ind")),3,5,20,64;
      !(n:num).
          (COUNTABLE:(form->bool)->bool) ((u:num->form->bool) (n:num)) [65]
        by MIZ3_HOL_BRANCHES ["size"; "u"] 2 (INDUCT_TAC),3,5,18,19;
      !(s:form->bool).
          (s:form->bool) IN
          {(u:num->form->bool) (n:num) | (n:num) IN (:num)}
          ==> (COUNTABLE:(form->bool)->bool) (s:form->bool) [66]
        by MIZ3_HOL_BRANCHES ["size"; "u"] 1 (REWRITE_TAC [FORALL_IN_GSPEC; IN_UNIV]),3,5,65;
      ((((/\) :bool->bool->bool)
        ((COUNTABLE :((form->bool)->bool)->bool)
         ((GSPEC :((form->bool)->bool)->(form->bool)->bool)
          (\(v :form->bool).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :(form->bool)->bool->(form->bool)->bool)
                (v :form->bool))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool))) ((u :num->form->bool) (n :num)))))))))
       (((!) :((form->bool)->bool)->bool)
        (\(s :form->bool).
         ((((==>) :bool->bool->bool)
           ((((IN) :(form->bool)->((form->bool)->bool)->bool)
             (s :form->bool))
            ((GSPEC :((form->bool)->bool)->(form->bool)->bool)
             (\(v :form->bool).
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((SETSPEC :(form->bool)->bool->(form->bool)->bool)
                   (v :form->bool))
                  ((((IN) :num->(num->bool)->bool) (n :num))
                   (UNIV :num->bool))) ((u :num->form->bool) (n :num)))))))))
          ((COUNTABLE :(form->bool)->bool) (s :form->bool)))))) [67]
        by MIZ3_HOL_BRANCHES ["size"; "u"] 2 (CONJ_TAC),3,5,16,66;
      (COUNTABLE:(form->bool)->bool)
      ((UNIONS:((form->bool)->bool)->form->bool)
      {(u:num->form->bool) (n:num) | (n:num) IN (:num)}) [68]
        by MIZ3_HOL_BRANCHES ["size"; "u"] 1 (MATCH_MP_TAC COUNTABLE_UNIONS),3,5,67;
      (COUNTABLE:(form->bool)->bool) (:form) [69] by MIZ3_HOL_BRANCHES ["size"; "u"] 2 (SUBGOAL_THEN (parse_term "(:form) = UNIONS {u n | n | n IN (:num)}")
  SUBST1_TAC),3,5,11,68;
    qed
      by MIZ3_HOL_BRANCHES ["size"; ""] 1 (POP_ASSUM (LABEL_TAC "u")),3,5,69;
  qed
    by MIZ3_HOL_BRANCHES ["size"] 1 (ABBREV_TAC (parse_term "u n = {p:form | p | size p < n}")),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 ((o) (DESTRUCT_TAC "@size. size") prove_general_recursive_function_exists
  (parse_term
     "?depth.\n       depth False = 0 /\\\n       depth True = 0 /\\\n       (!a. depth (Atom a) = 0) /\\\n       (!p. depth (Not p) = depth p + 1) /\\\n       (!p q. depth (p && q) = MAX (depth p) (depth q) + 1) /\\\n       (!p q. depth (p || q) = MAX (depth p) (depth q) + 1) /\\\n       (!p q. depth (p --> q) = MAX (depth p) (depth q) + 1) /\\\n       (!p q. depth (p <-> q) = MAX (depth p) (depth q) + 1) /\\\n       (!p. depth (Box p) = depth p + 1)")),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Bisimulation.                                                             *)
(* ------------------------------------------------------------------------- *)

let BISIMIMULATION = new_definition
  `BISIMIMULATION (W1,R1,V1) (W2,R2,V2) Z <=>
   (!w1:A w2:B.
      Z w1 w2
      ==> w1 IN W1 /\ w2 IN W2 /\
          (!a:string. V1 a w1 <=> V2 a w2) /\
          (!w1'. R1 w1 w1' ==> ?w2'. w2' IN W2 /\ Z w1' w2' /\ R2 w2 w2') /\
          (!w2'. R2 w2 w2' ==> ?w1'. w1' IN W1 /\ Z w1' w2' /\ R1 w1 w1'))`;;

let BISIMIMULATION_HOLDS = Miz3_inline.prove
 (`!W1 R1 V1 W2 R2 V2 Z p w1:A w2:B.
     BISIMIMULATION (W1,R1,V1) (W2,R2,V2) Z /\
     Z w1 w2
     ==> (holds (W1,R1) V1 p w1 <=> holds (W2,R2) V2 p w2)`,
  ("@binding:GL/modal.ml:283:4:BISIMIMULATION_HOLDS:0", {miz|!(W1:A->bool) (R1:A->A->bool) (V1:(char)list->A->bool) 
    (W2:B->bool) (R2:B->B->bool) (V2:(char)list->B->bool) 
    (Z:A->B->bool) (p:form) (w1:A) (w2:B).
    (BISIMIMULATION:(A->bool)#(A->A->bool)#((char)list->A->bool)->(B->bool)#(B->B->bool)#((char)list->B->bool)->(A->B->bool)->bool)
    ((W1:A->bool),(R1:A->A->bool),(V1:(char)list->A->bool))
    ((W2:B->bool),(R2:B->B->bool),(V2:(char)list->B->bool))
    (Z:A->B->bool) /\
    (Z:A->B->bool) (w1:A) (w2:B)
    ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
        ((W1:A->bool),(R1:A->A->bool))
        (V1:(char)list->A->bool)
        (p:form)
        (w1:A) =
        (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
        ((W2:B->bool),(R2:B->B->bool))
        (V2:(char)list->B->bool)
        (p:form)
        (w2:B) [1]
proof
  !(Z:A->B->bool) (W1:A->bool) (R1:A->A->bool) (V1:(char)list->A->bool) 
      (W2:B->bool) (R2:B->B->bool) (V2:(char)list->B->bool).
      (BISIMIMULATION:(A->bool)#(A->A->bool)#((char)list->A->bool)->(B->bool)#(B->B->bool)#((char)list->B->bool)->(A->B->bool)->bool)
      ((W1:A->bool),(R1:A->A->bool),(V1:(char)list->A->bool))
      ((W2:B->bool),(R2:B->B->bool),(V2:(char)list->B->bool))
      (Z:A->B->bool)
      ==> (!(p:form) (w1:A) (w2:B).
               (Z:A->B->bool) (w1:A) (w2:B)
               ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                   ((W1:A->bool),(R1:A->A->bool))
                   (V1:(char)list->A->bool)
                   (p:form)
                   (w1:A) =
                   (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                   ((W2:B->bool),(R2:B->B->bool))
                   (V2:(char)list->B->bool)
                   (p:form)
                   (w2:B)) [2]
  proof
    let Z be A->B->bool;
    let W1 be A->bool;
    let R1 be A->A->bool;
    let V1 be (char)list->A->bool;
    let W2 be B->bool;
    let R2 be B->B->bool;
    let V2 be (char)list->B->bool;
    (!(w1:A) (w2:B).
         (Z:A->B->bool) (w1:A) (w2:B)
         ==> (w1:A) IN (W1:A->bool) /\
             (w2:B) IN (W2:B->bool) /\
             (!(a:(char)list).
                  (V1:(char)list->A->bool) (a:(char)list) (w1:A) =
                  (V2:(char)list->B->bool) (a:(char)list) (w2:B)) /\
             (!(w1':A).
                  (R1:A->A->bool) (w1:A) (w1':A)
                  ==> (?(w2':B).
                           (w2':B) IN (W2:B->bool) /\
                           (Z:A->B->bool) (w1':A) (w2':B) /\
                           (R2:B->B->bool) (w2:B) (w2':B))) /\
             (!(w2':B).
                  (R2:B->B->bool) (w2:B) (w2':B)
                  ==> (?(w1':A).
                           (w1':A) IN (W1:A->bool) /\
                           (Z:A->B->bool) (w1':A) (w2':B) /\
                           (R1:A->A->bool) (w1:A) (w1':A))))
    ==> (!(p:form) (w1:A) (w2:B).
             (Z:A->B->bool) (w1:A) (w2:B)
             ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                 ((W1:A->bool),(R1:A->A->bool))
                 (V1:(char)list->A->bool)
                 (p:form)
                 (w1:A) =
                 (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                 ((W2:B->bool),(R2:B->B->bool))
                 (V2:(char)list->B->bool)
                 (p:form)
                 (w2:B)) [3]
    proof
      assume !(w1:A) (w2:B).
                 (Z:A->B->bool) (w1:A) (w2:B)
                 ==> (w1:A) IN (W1:A->bool) /\
                     (w2:B) IN (W2:B->bool) /\
                     (!(a:(char)list).
                          (V1:(char)list->A->bool) (a:(char)list)
                          (w1:A) =
                          (V2:(char)list->B->bool) (a:(char)list)
                          (w2:B)) /\
                     (!(w1':A).
                          (R1:A->A->bool) (w1:A) (w1':A)
                          ==> (?(w2':B).
                                   (w2':B) IN (W2:B->bool) /\
                                   (Z:A->B->bool) (w1':A) (w2':B) /\
                                   (R2:B->B->bool) (w2:B) (w2':B))) /\
                     (!(w2':B).
                          (R2:B->B->bool) (w2:B) (w2':B)
                          ==> (?(w1':A).
                                   (w1':A) IN (W1:A->bool) /\
                                   (Z:A->B->bool) (w1':A) (w2':B) /\
                                   (R1:A->A->bool) (w1:A) (w1':A))) [4];
      (!(a:(char)list) (w1:A) (w2:B).
           (Z:A->B->bool) (w1:A) (w2:B)
           ==> (V1:(char)list->A->bool) (a:(char)list) (w1:A) =
               (V2:(char)list->B->bool) (a:(char)list) (w2:B)) /\
      (!(a:form).
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a:form)
                    (w2:B))
           ==> (!(w1:A) (w2:B).
                    (Z:A->B->bool) (w1:A) (w2:B)
                    ==> ~(holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                         ((W1:A->bool),(R1:A->A->bool))
                         (V1:(char)list->A->bool)
                         (a:form)
                         (w1:A) =
                        ~(holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                         ((W2:B->bool),(R2:B->B->bool))
                         (V2:(char)list->B->bool)
                         (a:form)
                         (w2:B))) /\
      (!(a0:form) (a1:form).
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a0:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a0:form)
                    (w2:B)) /\
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a1:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a1:form)
                    (w2:B))
           ==> (!(w1:A) (w2:B).
                    (Z:A->B->bool) (w1:A) (w2:B)
                    ==> ((holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                         ((W1:A->bool),(R1:A->A->bool))
                         (V1:(char)list->A->bool)
                         (a0:form)
                         (w1:A) /\
                         (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                         ((W1:A->bool),(R1:A->A->bool))
                         (V1:(char)list->A->bool)
                         (a1:form)
                         (w1:A)) =
                        ((holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                         ((W2:B->bool),(R2:B->B->bool))
                         (V2:(char)list->B->bool)
                         (a0:form)
                         (w2:B) /\
                         (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                         ((W2:B->bool),(R2:B->B->bool))
                         (V2:(char)list->B->bool)
                         (a1:form)
                         (w2:B)))) /\
      (!(a0:form) (a1:form).
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a0:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a0:form)
                    (w2:B)) /\
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a1:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a1:form)
                    (w2:B))
           ==> (!(w1:A) (w2:B).
                    (Z:A->B->bool) (w1:A) (w2:B)
                    ==> ((holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                         ((W1:A->bool),(R1:A->A->bool))
                         (V1:(char)list->A->bool)
                         (a0:form)
                         (w1:A) \/
                         (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                         ((W1:A->bool),(R1:A->A->bool))
                         (V1:(char)list->A->bool)
                         (a1:form)
                         (w1:A)) =
                        ((holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                         ((W2:B->bool),(R2:B->B->bool))
                         (V2:(char)list->B->bool)
                         (a0:form)
                         (w2:B) \/
                         (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                         ((W2:B->bool),(R2:B->B->bool))
                         (V2:(char)list->B->bool)
                         (a1:form)
                         (w2:B)))) /\
      (!(a0:form) (a1:form).
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a0:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a0:form)
                    (w2:B)) /\
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a1:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a1:form)
                    (w2:B))
           ==> (!(w1:A) (w2:B).
                    (Z:A->B->bool) (w1:A) (w2:B)
                    ==> ((holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                         ((W1:A->bool),(R1:A->A->bool))
                         (V1:(char)list->A->bool)
                         (a0:form)
                         (w1:A)
                         ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                             ((W1:A->bool),(R1:A->A->bool))
                             (V1:(char)list->A->bool)
                             (a1:form)
                             (w1:A)) =
                        ((holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                         ((W2:B->bool),(R2:B->B->bool))
                         (V2:(char)list->B->bool)
                         (a0:form)
                         (w2:B)
                         ==> (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                             ((W2:B->bool),(R2:B->B->bool))
                             (V2:(char)list->B->bool)
                             (a1:form)
                             (w2:B)))) /\
      (!(a0:form) (a1:form).
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a0:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a0:form)
                    (w2:B)) /\
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a1:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a1:form)
                    (w2:B))
           ==> (!(w1:A) (w2:B).
                    (Z:A->B->bool) (w1:A) (w2:B)
                    ==> ((holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                         ((W1:A->bool),(R1:A->A->bool))
                         (V1:(char)list->A->bool)
                         (a0:form)
                         (w1:A) =
                         (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                         ((W1:A->bool),(R1:A->A->bool))
                         (V1:(char)list->A->bool)
                         (a1:form)
                         (w1:A)) =
                        (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                        ((W2:B->bool),(R2:B->B->bool))
                        (V2:(char)list->B->bool)
                        (a0:form)
                        (w2:B) =
                        (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                        ((W2:B->bool),(R2:B->B->bool))
                        (V2:(char)list->B->bool)
                        (a1:form)
                        (w2:B))) /\
      (!(a:form).
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a:form)
                    (w2:B))
           ==> (!(w1:A) (w2:B).
                    (Z:A->B->bool) (w1:A) (w2:B)
                    ==> (!(w':A).
                             (w':A) IN (W1:A->bool) /\
                             (R1:A->A->bool) (w1:A) (w':A)
                             ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                                 ((W1:A->bool),(R1:A->A->bool))
                                 (V1:(char)list->A->bool)
                                 (a:form)
                                 (w':A)) =
                        (!(w':B).
                             (w':B) IN (W2:B->bool) /\
                             (R2:B->B->bool) (w2:B) (w':B)
                             ==> (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                                 ((W2:B->bool),(R2:B->B->bool))
                                 (V2:(char)list->B->bool)
                                 (a:form)
                                 (w':B)))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
      (!(w1:A) (w2:B).
           (Z:A->B->bool) (w1:A) (w2:B)
           ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
               ((W1:A->bool),(R1:A->A->bool))
               (V1:(char)list->A->bool)
               (False:form)
               (w1:A) =
               (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
               ((W2:B->bool),(R2:B->B->bool))
               (V2:(char)list->B->bool)
               (False:form)
               (w2:B)) /\
      (!(w1:A) (w2:B).
           (Z:A->B->bool) (w1:A) (w2:B)
           ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
               ((W1:A->bool),(R1:A->A->bool))
               (V1:(char)list->A->bool)
               (True:form)
               (w1:A) =
               (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
               ((W2:B->bool),(R2:B->B->bool))
               (V2:(char)list->B->bool)
               (True:form)
               (w2:B)) /\
      (!(a:(char)list) (w1:A) (w2:B).
           (Z:A->B->bool) (w1:A) (w2:B)
           ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
               ((W1:A->bool),(R1:A->A->bool))
               (V1:(char)list->A->bool)
               ((Atom:(char)list->form) (a:(char)list))
               (w1:A) =
               (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
               ((W2:B->bool),(R2:B->B->bool))
               (V2:(char)list->B->bool)
               ((Atom:(char)list->form) (a:(char)list))
               (w2:B)) /\
      (!(a:form).
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a:form)
                    (w2:B))
           ==> (!(w1:A) (w2:B).
                    (Z:A->B->bool) (w1:A) (w2:B)
                    ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                        ((W1:A->bool),(R1:A->A->bool))
                        (V1:(char)list->A->bool)
                        (Not (a:form))
                        (w1:A) =
                        (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                        ((W2:B->bool),(R2:B->B->bool))
                        (V2:(char)list->B->bool)
                        (Not (a:form))
                        (w2:B))) /\
      (!(a0:form) (a1:form).
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a0:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a0:form)
                    (w2:B)) /\
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a1:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a1:form)
                    (w2:B))
           ==> (!(w1:A) (w2:B).
                    (Z:A->B->bool) (w1:A) (w2:B)
                    ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                        ((W1:A->bool),(R1:A->A->bool))
                        (V1:(char)list->A->bool)
                        ((a0:form) && (a1:form))
                        (w1:A) =
                        (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                        ((W2:B->bool),(R2:B->B->bool))
                        (V2:(char)list->B->bool)
                        ((a0:form) && (a1:form))
                        (w2:B))) /\
      (!(a0:form) (a1:form).
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a0:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a0:form)
                    (w2:B)) /\
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a1:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a1:form)
                    (w2:B))
           ==> (!(w1:A) (w2:B).
                    (Z:A->B->bool) (w1:A) (w2:B)
                    ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                        ((W1:A->bool),(R1:A->A->bool))
                        (V1:(char)list->A->bool)
                        ((a0:form) || (a1:form))
                        (w1:A) =
                        (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                        ((W2:B->bool),(R2:B->B->bool))
                        (V2:(char)list->B->bool)
                        ((a0:form) || (a1:form))
                        (w2:B))) /\
      (!(a0:form) (a1:form).
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a0:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a0:form)
                    (w2:B)) /\
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a1:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a1:form)
                    (w2:B))
           ==> (!(w1:A) (w2:B).
                    (Z:A->B->bool) (w1:A) (w2:B)
                    ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                        ((W1:A->bool),(R1:A->A->bool))
                        (V1:(char)list->A->bool)
                        ((a0:form) --> (a1:form))
                        (w1:A) =
                        (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                        ((W2:B->bool),(R2:B->B->bool))
                        (V2:(char)list->B->bool)
                        ((a0:form) --> (a1:form))
                        (w2:B))) /\
      (!(a0:form) (a1:form).
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a0:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a0:form)
                    (w2:B)) /\
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a1:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a1:form)
                    (w2:B))
           ==> (!(w1:A) (w2:B).
                    (Z:A->B->bool) (w1:A) (w2:B)
                    ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                        ((W1:A->bool),(R1:A->A->bool))
                        (V1:(char)list->A->bool)
                        ((a0:form) <-> (a1:form))
                        (w1:A) =
                        (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                        ((W2:B->bool),(R2:B->B->bool))
                        (V2:(char)list->B->bool)
                        ((a0:form) <-> (a1:form))
                        (w2:B))) /\
      (!(a:form).
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                    ((W1:A->bool),(R1:A->A->bool))
                    (V1:(char)list->A->bool)
                    (a:form)
                    (w1:A) =
                    (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                    ((W2:B->bool),(R2:B->B->bool))
                    (V2:(char)list->B->bool)
                    (a:form)
                    (w2:B))
           ==> (!(w1:A) (w2:B).
                    (Z:A->B->bool) (w1:A) (w2:B)
                    ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                        ((W1:A->bool),(R1:A->A->bool))
                        (V1:(char)list->A->bool)
                        (Box (a:form))
                        (w1:A) =
                        (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                        ((W2:B->bool),(R2:B->B->bool))
                        (V2:(char)list->B->bool)
                        (Box (a:form))
                        (w2:B))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [holds]),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC form_INDUCT),4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BISIMIMULATION]),3;
  !(W1:A->bool) (R1:A->A->bool) (V1:(char)list->A->bool) 
      (W2:B->bool) (R2:B->B->bool) (V2:(char)list->B->bool) 
      (Z:A->B->bool).
      (BISIMIMULATION:(A->bool)#(A->A->bool)#((char)list->A->bool)->(B->bool)#(B->B->bool)#((char)list->B->bool)->(A->B->bool)->bool)
      ((W1:A->bool),(R1:A->A->bool),(V1:(char)list->A->bool))
      ((W2:B->bool),(R2:B->B->bool),(V2:(char)list->B->bool))
      (Z:A->B->bool)
      ==> (!(p:form) (w1:A) (w2:B).
               (Z:A->B->bool) (w1:A) (w2:B)
               ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                   ((W1:A->bool),(R1:A->A->bool))
                   (V1:(char)list->A->bool)
                   (p:form)
                   (w1:A) =
                   (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                   ((W2:B->bool),(R2:B->B->bool))
                   (V2:(char)list->B->bool)
                   (p:form)
                   (w2:B)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!W1 R1 V1 W2 R2 V2 Z.\n       BISIMIMULATION (W1,R1,V1) (W2,R2,V2) Z\n       ==> !p w1:A w2:B.\n             Z w1 w2\n             ==> (holds (W1,R1) V1 p w1 <=> holds (W2,R2) V2 p w2)")
  (fun th -> MESON_TAC [th])),7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Bisimilarity.                                                             *)
(* ------------------------------------------------------------------------- *)

let BISIMILAR = new_definition
  `BISIMILAR (W1,R1,V1) (W2,R2,V2) (w1:A) (w2:B) <=>
   ?Z. BISIMIMULATION (W1,R1,V1) (W2,R2,V2) Z /\ Z w1 w2`;;

let BISIMILAR_IN = Miz3_inline.prove
 (`!W1 R1 V1 W2 R2 V2 w1:A w2:B.
     BISIMILAR (W1,R1,V1) (W2,R2,V2) w1 w2 ==> w1 IN W1 /\ w2 IN W2`,
  ("@binding:GL/modal.ml:306:4:BISIMILAR_IN:0", {miz|!(W1:A->bool) (R1:A->A->bool) (V1:(char)list->A->bool) (W2:B->bool) (R2:B->B->bool) 
    (V2:(char)list->B->bool) (w1:A) (w2:B).
    (BISIMILAR:(A->bool)#(A->A->bool)#((char)list->A->bool)->(B->bool)#(B->B->bool)#((char)list->B->bool)->A->B->bool)
    ((W1:A->bool),(R1:A->A->bool),(V1:(char)list->A->bool))
    ((W2:B->bool),(R2:B->B->bool),(V2:(char)list->B->bool))
    (w1:A)
    (w2:B)
    ==> (w1:A) IN (W1:A->bool) /\ (w2:B) IN (W2:B->bool) [1]
proof
  !(W1:A->bool) (R1:A->A->bool) (V1:(char)list->A->bool) (W2:B->bool) (R2:B->B->bool) 
      (V2:(char)list->B->bool) (w1:A) (w2:B).
      (?(Z:A->B->bool).
           (!(w1:A) (w2:B).
                (Z:A->B->bool) (w1:A) (w2:B)
                ==> (w1:A) IN (W1:A->bool) /\
                    (w2:B) IN (W2:B->bool) /\
                    (!(a:(char)list).
                         (V1:(char)list->A->bool) (a:(char)list) (w1:A) =
                         (V2:(char)list->B->bool) (a:(char)list) (w2:B)) /\
                    (!(w1':A).
                         (R1:A->A->bool) (w1:A) (w1':A)
                         ==> (?(w2':B).
                                  (w2':B) IN (W2:B->bool) /\
                                  (Z:A->B->bool) (w1':A) (w2':B) /\
                                  (R2:B->B->bool) (w2:B) (w2':B))) /\
                    (!(w2':B).
                         (R2:B->B->bool) (w2:B) (w2':B)
                         ==> (?(w1':A).
                                  (w1':A) IN (W1:A->bool) /\
                                  (Z:A->B->bool) (w1':A) (w2':B) /\
                                  (R1:A->A->bool) (w1:A) (w1':A)))) /\
           (Z:A->B->bool) (w1:A) (w2:B))
      ==> (w1:A) IN (W1:A->bool) /\ (w2:B) IN (W2:B->bool) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BISIMILAR; BISIMIMULATION]),2;
|miz}));;

let BISIMILAR_HOLDS = Miz3_inline.prove
 (`!W1 R1 V1 W2 R2 V2 w1:A w2:B.
     BISIMILAR (W1,R1,V1) (W2,R2,V2) w1 w2
     ==> (!p. holds (W1,R1) V1 p w1 <=> holds (W2,R2) V2 p w2)`,
  ("@binding:GL/modal.ml:311:4:BISIMILAR_HOLDS:0", {miz|!(W1:A->bool) (R1:A->A->bool) (V1:(char)list->A->bool) (W2:B->bool) (R2:B->B->bool) 
    (V2:(char)list->B->bool) (w1:A) (w2:B).
    (BISIMILAR:(A->bool)#(A->A->bool)#((char)list->A->bool)->(B->bool)#(B->B->bool)#((char)list->B->bool)->A->B->bool)
    ((W1:A->bool),(R1:A->A->bool),(V1:(char)list->A->bool))
    ((W2:B->bool),(R2:B->B->bool),(V2:(char)list->B->bool))
    (w1:A)
    (w2:B)
    ==> (!(p:form).
             (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
             ((W1:A->bool),(R1:A->A->bool))
             (V1:(char)list->A->bool)
             (p:form)
             (w1:A) =
             (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
             ((W2:B->bool),(R2:B->B->bool))
             (V2:(char)list->B->bool)
             (p:form)
             (w2:B)) [1]
proof
  !(W1:A->bool) (R1:A->A->bool) (V1:(char)list->A->bool) (W2:B->bool) (R2:B->B->bool) 
      (V2:(char)list->B->bool) (w1:A) (w2:B).
      (?(Z:A->B->bool).
           (BISIMIMULATION:(A->bool)#(A->A->bool)#((char)list->A->bool)->(B->bool)#(B->B->bool)#((char)list->B->bool)->(A->B->bool)->bool)
           ((W1:A->bool),(R1:A->A->bool),(V1:(char)list->A->bool))
           ((W2:B->bool),(R2:B->B->bool),(V2:(char)list->B->bool))
           (Z:A->B->bool) /\
           (Z:A->B->bool) (w1:A) (w2:B))
      ==> (!(p:form).
               (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
               ((W1:A->bool),(R1:A->A->bool))
               (V1:(char)list->A->bool)
               (p:form)
               (w1:A) =
               (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
               ((W2:B->bool),(R2:B->B->bool))
               (V2:(char)list->B->bool)
               (p:form)
               (w2:B)) [2] by MESON_TAC [BISIMIMULATION_HOLDS];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BISIMILAR]),2;
|miz}));;

let BISIMILAR_HOLDS_IN = Miz3_inline.prove
 (`!W1 R1 W2 R2.
     (!V1 w1:A. ?V2 w2:B. BISIMILAR (W1,R1,V1) (W2,R2,V2) w1 w2)
     ==> (!p. holds_in (W2,R2) p ==> holds_in (W1,R1) p)`,
  ("@binding:GL/modal.ml:317:4:BISIMILAR_HOLDS_IN:0", {miz|!(W1:A->bool) (R1:A->A->bool) (W2:B->bool) (R2:B->B->bool).
    (!(V1:(char)list->A->bool) (w1:A).
         ?(V2:(char)list->B->bool) (w2:B).
             (BISIMILAR:(A->bool)#(A->A->bool)#((char)list->A->bool)->(B->bool)#(B->B->bool)#((char)list->B->bool)->A->B->bool)
             ((W1:A->bool),(R1:A->A->bool),(V1:(char)list->A->bool))
             ((W2:B->bool),(R2:B->B->bool),(V2:(char)list->B->bool))
             (w1:A)
             (w2:B))
    ==> (!(p:form).
             (holds_in:(B->bool)#(B->B->bool)->form->bool)
             ((W2:B->bool),(R2:B->B->bool))
             (p:form)
             ==> (holds_in:(A->bool)#(A->A->bool)->form->bool)
                 ((W1:A->bool),(R1:A->A->bool))
                 (p:form)) [1]
proof
  !(W1:A->bool) (R1:A->A->bool) (W2:B->bool) (R2:B->B->bool).
      (!(V1:(char)list->A->bool) (w1:A).
           ?(V2:(char)list->B->bool) (w2:B).
               (BISIMILAR:(A->bool)#(A->A->bool)#((char)list->A->bool)->(B->bool)#(B->B->bool)#((char)list->B->bool)->A->B->bool)
               ((W1:A->bool),(R1:A->A->bool),(V1:(char)list->A->bool))
               ((W2:B->bool),(R2:B->B->bool),(V2:(char)list->B->bool))
               (w1:A)
               (w2:B))
      ==> (!(p:form).
               (!(V:(char)list->B->bool) (w:B).
                    (w:B) IN (W2:B->bool)
                    ==> (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                        ((W2:B->bool),(R2:B->B->bool))
                        (V:(char)list->B->bool)
                        (p:form)
                        (w:B))
               ==> (!(V:(char)list->A->bool) (w:A).
                        (w:A) IN (W1:A->bool)
                        ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                            ((W1:A->bool),(R1:A->A->bool))
                            (V:(char)list->A->bool)
                            (p:form)
                            (w:A))) [2]
    by MESON_TAC [BISIMILAR_HOLDS; BISIMILAR_IN];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds_in]),2;
|miz}));;

let BISIMILAR_VALID = Miz3_inline.prove
 (`!L1 L2 .
    (!W1 R1 V1 w1:A.
       L1 (W1,R1) /\ w1 IN W1
       ==> ?W2 R2 V2 w2:B.
             L2 (W2,R2) /\
             BISIMILAR (W1,R1,V1) (W2,R2,V2) w1 w2)
    ==> (!p. L2 |= p ==> L1 |= p)`,
  ("@binding:GL/modal.ml:323:4:BISIMILAR_VALID:0", {miz|!(L1:(A->bool)#(A->A->bool)->bool) (L2:(B->bool)#(B->B->bool)->bool).
    (!(W1:A->bool) (R1:A->A->bool) (V1:(char)list->A->bool) (w1:A).
         (L1:(A->bool)#(A->A->bool)->bool)
         ((W1:A->bool),(R1:A->A->bool)) /\
         (w1:A) IN (W1:A->bool)
         ==> (?(W2:B->bool) (R2:B->B->bool) (V2:(char)list->B->bool) 
                  (w2:B).
                  (L2:(B->bool)#(B->B->bool)->bool)
                  ((W2:B->bool),(R2:B->B->bool)) /\
                  (BISIMILAR:(A->bool)#(A->A->bool)#((char)list->A->bool)->(B->bool)#(B->B->bool)#((char)list->B->bool)->A->B->bool)
                  ((W1:A->bool),
                   (R1:A->A->bool),
                   (V1:(char)list->A->bool))
                  ((W2:B->bool),
                   (R2:B->B->bool),
                   (V2:(char)list->B->bool))
                  (w1:A)
                  (w2:B)))
    ==> (!(p:form).
             (L2:(B->bool)#(B->B->bool)->bool) |= (p:form)
             ==> (L1:(A->bool)#(A->A->bool)->bool) |= (p:form)) [1]
proof
  !(L1:(A->bool)#(A->A->bool)->bool) (L2:(B->bool)#(B->B->bool)->bool).
      (!(W1:A->bool) (R1:A->A->bool) (V1:(char)list->A->bool) (w1:A).
           (L1:(A->bool)#(A->A->bool)->bool)
           ((W1:A->bool),(R1:A->A->bool)) /\
           (w1:A) IN (W1:A->bool)
           ==> (?(W2:B->bool) (R2:B->B->bool) (V2:(char)list->B->bool) 
                    (w2:B).
                    (L2:(B->bool)#(B->B->bool)->bool)
                    ((W2:B->bool),(R2:B->B->bool)) /\
                    (BISIMILAR:(A->bool)#(A->A->bool)#((char)list->A->bool)->(B->bool)#(B->B->bool)#((char)list->B->bool)->A->B->bool)
                    ((W1:A->bool),
                     (R1:A->A->bool),
                     (V1:(char)list->A->bool))
                    ((W2:B->bool),
                     (R2:B->B->bool),
                     (V2:(char)list->B->bool))
                    (w1:A)
                    (w2:B)))
      ==> (!(p:form).
               (!(p1:B->bool) (p2:B->B->bool).
                    (L2:(B->bool)#(B->B->bool)->bool)
                    ((p1:B->bool),(p2:B->B->bool))
                    ==> (!(V:(char)list->B->bool) (w:B).
                             (w:B) IN (p1:B->bool)
                             ==> (holds:(B->bool)#(B->B->bool)->((char)list->B->bool)->form->B->bool)
                                 ((p1:B->bool),(p2:B->B->bool))
                                 (V:(char)list->B->bool)
                                 (p:form)
                                 (w:B)))
               ==> (!(p1:A->bool) (p2:A->A->bool).
                        (L1:(A->bool)#(A->A->bool)->bool)
                        ((p1:A->bool),(p2:A->A->bool))
                        ==> (!(V:(char)list->A->bool) (w:A).
                                 (w:A) IN (p1:A->bool)
                                 ==> (holds:(A->bool)#(A->A->bool)->((char)list->A->bool)->form->A->bool)
                                     ((p1:A->bool),(p2:A->A->bool))
                                     (V:(char)list->A->bool)
                                     (p:form)
                                     (w:A)))) [2]
    by MESON_TAC [BISIMILAR_HOLDS; BISIMILAR_IN];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valid; holds_in; FORALL_PAIR_THM]),2;
|miz}));;

(* ----------------------------------------------------------------------- *)
(* Further operators.                                                      *)
(* ----------------------------------------------------------------------- *)

parse_as_prefix "Diam";;
parse_as_prefix "Dotbox";;

let diam_DEF = new_definition
  `Diam p = Not Box Not p`;;

let dotbox_DEF = new_definition
  `Dotbox p = (Box p && p)`;;

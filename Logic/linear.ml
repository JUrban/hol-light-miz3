(* ========================================================================= *)
(* Linear refutations.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Some clause-preservation lemmas.                                          *)
(* ------------------------------------------------------------------------- *)

let RESOLVE_CLAUSE = Miz3_inline.prove
 (`!c1 c2 p. clause c1 /\ clause c2 ==> clause(resolve p c1 c2)`,
  ("@binding:Logic/linear.ml:9:4:RESOLVE_CLAUSE:0", {miz|!(c1:form->bool) (c2:form->bool) (p:form).
    (clause:(form->bool)->bool) (c1:form->bool) /\
    (clause:(form->bool)->bool) (c2:form->bool)
    ==> (clause:(form->bool)->bool)
        ((resolve:form->(form->bool)->(form->bool)->form->bool)
         (p:form)
         (c1:form->bool)
        (c2:form->bool)) [1]
proof
  !(c1:form->bool) (c2:form->bool) (p:form).
      ((FINITE:(form->bool)->bool) (c1:form->bool) /\
       (!(p:form).
            (p:form) IN (c1:form->bool)
            ==> (literal:form->bool) (p:form))) /\
      (FINITE:(form->bool)->bool) (c2:form->bool) /\
      (!(p:form).
           (p:form) IN (c2:form->bool)
           ==> (literal:form->bool) (p:form))
      ==> ((FINITE:(form->bool)->bool)
           ((c1:form->bool) DELETE (p:form)) /\
           (FINITE:(form->bool)->bool)
           ((c2:form->bool) DELETE (~~ :form->form) (p:form))) /\
          (!(p':form).
               (p':form) IN (c1:form->bool) /\ ~((p':form) = (p:form)) \/
               (p':form) IN (c2:form->bool) /\
               ~((p':form) = (~~ :form->form) (p:form))
               ==> (literal:form->bool) (p':form)) [2]
    by MESON_TAC [DELETE_SUBSET; FINITE_SUBSET];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [clause; resolve; FINITE_UNION; IN_UNION; IN_DELETE]),2;
|miz}));;

let PRESPROOF_CLAUSE = Miz3_inline.prove
 (`!hyps cl. (!c. c IN hyps ==> clause c) /\ presproof hyps cl ==> clause cl`,
  ("@binding:Logic/linear.ml:14:4:PRESPROOF_CLAUSE:0", {miz|forall hyps cl.
    (forall c. c IN hyps ==> clause c) /\ presproof hyps cl
    ==> clause cl
proof
  forall hyps cl.
      (forall c. c IN hyps ==> clause c)
      ==> presproof hyps cl
      ==> clause cl [sufficient]
  proof
    let hyps be (form->bool)->bool;
    (forall c. c IN hyps ==> clause c)
    ==> (forall cl. presproof hyps cl ==> clause cl) [sufficient2]
    proof
      assume forall c. c IN hyps ==> clause c [hyp];
      (forall cl. cl IN hyps ==> clause cl) /\
      (forall p cl1 cl2.
           clause cl1 /\ clause cl2 /\ p IN cl1 /\ ~~ p IN cl2
           ==> clause (resolve p cl1 cl2)) [sufficient3] by ASM_MESON_TAC
        [Miz3_import_facts.get "@binding:Logic/linear.ml:9:4:RESOLVE_CLAUSE:0"], hyp;
    qed by MATCH_MP_TAC presproof_INDUCT, sufficient3;
  qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let RESOLVE_MONO = Miz3_inline.prove
 (`!c1 c2 c1' c2' p.
        c1 SUBSET c1' /\ c2 SUBSET c2'
        ==> (resolve p c1 c2) SUBSET (resolve p c1' c2')`,
  ("@binding:Logic/linear.ml:20:4:RESOLVE_MONO:0", {miz|!(c1:form->bool) (c2:form->bool) (c1':form->bool) (c2':form->bool) (p:form).
    (c1:form->bool) SUBSET (c1':form->bool) /\
    (c2:form->bool) SUBSET (c2':form->bool)
    ==> (resolve:form->(form->bool)->(form->bool)->form->bool) (p:form)
        (c1:form->bool)
        (c2:form->bool) SUBSET
        (resolve:form->(form->bool)->(form->bool)->form->bool) (p:form)
        (c1':form->bool)
        (c2':form->bool) [1]
proof
  !(c1:form->bool) (c2:form->bool) (c1':form->bool) (c2':form->bool) (p:form).
      (!(x:form).
           (x:form) IN (c1:form->bool) ==> (x:form) IN (c1':form->bool)) /\
      (!(x:form).
           (x:form) IN (c2:form->bool) ==> (x:form) IN (c2':form->bool))
      ==> (!(x:form).
               (x:form) IN (c1:form->bool) /\ ~((x:form) = (p:form)) \/
               (x:form) IN (c2:form->bool) /\
               ~((x:form) = (~~ :form->form) (p:form))
               ==> (x:form) IN (c1':form->bool) /\
                   ~((x:form) = (p:form)) \/
                   (x:form) IN (c2':form->bool) /\
                   ~((x:form) = (~~ :form->form) (p:form))) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; resolve; IN_UNION; IN_DELETE]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More refined provability predicate, tracking participating hypotheses.    *)
(* ------------------------------------------------------------------------- *)

let ppresproof_RULES,ppresproof_INDUCT,ppresproof_CASES =
  new_inductive_definition
   `(!c. clause(c) ==> ppresproof {c} c) /\
    (!p asm1 asm2 c1 c2.
            ppresproof asm1 c1 /\ ppresproof asm2 c2 /\
            p IN c1 /\ ~~ p IN c2
                ==> ppresproof (asm1 UNION asm2) (resolve p c1 c2))`;;

let PPRESPROOF = Miz3_inline.prove
 (`!hyps. (!c. c IN hyps ==> clause c)
          ==> !c. presproof hyps c <=>
                        ?asm. asm SUBSET hyps /\ ppresproof asm c`,
  ("@binding:Logic/linear.ml:38:4:PPRESPROOF:0", {miz|forall hyps.
    (forall c. c IN hyps ==> clause c)
    ==> (forall c.
             presproof hyps c <=>
             (exists asm. asm SUBSET hyps /\ ppresproof asm c))
proof
  let hyps be (form->bool)->bool;
  assume forall c. c IN hyps ==> clause c [hyp];
  let c be form->bool;
  presproof hyps c ==> (exists asm. asm SUBSET hyps /\ ppresproof asm c) [forward]
  proof
    (forall cl.
         cl IN hyps ==> (exists asm. asm SUBSET hyps /\ ppresproof asm cl)) /\
    (forall p cl1 cl2.
         (exists asm. asm SUBSET hyps /\ ppresproof asm cl1) /\
         (exists asm. asm SUBSET hyps /\ ppresproof asm cl2) /\
         p IN cl1 /\
         ~~ p IN cl2
         ==> (exists asm.
                  asm SUBSET hyps /\ ppresproof asm (resolve p cl1 cl2))) [sufficient2]
    proof
      thus forall cl.
          cl IN hyps ==> (exists asm. asm SUBSET hyps /\ ppresproof asm cl)
      proof
        now [sufficient3]
          let c be form->bool;
          thus c IN hyps ==> (exists asm. asm SUBSET hyps /\ ppresproof asm c)
          proof
            assume c IN hyps [hyp2];
            take {c};
            {c} SUBSET hyps [sufficient4] by SET_TAC, hyp2;
          qed by ASM_SIMP_TAC [ppresproof_RULES], hyp, hyp2, sufficient4;
        end;
      qed by X_GEN_TAC `c:form->bool`, hyp, sufficient3;
      thus forall p cl1 cl2.
          (exists asm. asm SUBSET hyps /\ ppresproof asm cl1) /\
          (exists asm. asm SUBSET hyps /\ ppresproof asm cl2) /\
          p IN cl1 /\
          ~~ p IN cl2
          ==> (exists asm.
                   asm SUBSET hyps /\ ppresproof asm (resolve p cl1 cl2)) by (REWRITE_TAC [SUBSET] THEN MESON_TAC [ppresproof_RULES; IN_UNION]), hyp;
    end;
    forall c.
        presproof hyps c
        ==> (exists asm. asm SUBSET hyps /\ ppresproof asm c) [sufficient] by MATCH_MP_TAC presproof_INDUCT, sufficient2;
  qed by SPEC_TAC (`c:form->bool`, `c:form->bool`), hyp, sufficient;
  (exists asm. asm SUBSET hyps /\ ppresproof asm c) ==> presproof hyps c [backward]
  proof
    now [sufficient5]
      let asm be (form->bool)->bool;
      thus asm SUBSET hyps /\ ppresproof asm c ==> presproof hyps c
      proof
        (forall c. clause c ==> {c} SUBSET hyps ==> presproof hyps c) /\
        (forall p asm1 asm2 c1 c2.
             (asm1 SUBSET hyps ==> presproof hyps c1) /\
             (asm2 SUBSET hyps ==> presproof hyps c2) /\
             p IN c1 /\
             ~~ p IN c2
             ==> asm1 UNION asm2 SUBSET hyps
             ==> presproof hyps (resolve p c1 c2)) [sufficient8] by (REWRITE_TAC [SUBSET; IN_INSERT; IN_UNION; NOT_IN_EMPTY] THEN MESON_TAC [presproof_RULES]), hyp;
        forall asm c. ppresproof asm c ==> asm SUBSET hyps ==> presproof hyps c [sufficient7] by MATCH_MP_TAC ppresproof_INDUCT, sufficient8;
        ppresproof asm c ==> asm SUBSET hyps ==> presproof hyps c [sufficient6] by MAP_EVERY (fun s -> SPEC_TAC (s, s))
          [`c:form->bool`; `asm:(form->bool)->bool`], hyp, sufficient7;
      qed by ONCE_REWRITE_TAC [IMP_CONJ_ALT], sufficient6;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `asm:(form->bool)->bool` MP_TAC), hyp, sufficient5;
qed by EQ_TAC, forward, backward;
|miz}));;

let PPRESPROOF_CLAUSE = Miz3_inline.prove
 (`!asm cl. ppresproof asm cl ==> clause cl /\ (!c. c IN asm ==> clause c)`,
  ("@binding:Logic/linear.ml:59:4:PPRESPROOF_CLAUSE:0", {miz|forall asm cl.
    ppresproof asm cl
    ==> clause cl /\ (forall c. c IN asm ==> clause c)
proof
  forall p asm1 asm2 c1 c2.
      (clause c1 /\ (forall c. c IN asm1 ==> clause c)) /\
      (clause c2 /\ (forall c. c IN asm2 ==> clause c)) /\
      p IN c1 /\
      ~~ p IN c2
      ==> clause (resolve p c1 c2) /\
          (forall c. c IN asm1 UNION asm2 ==> clause c) [sufficient2] by (SIMP_TAC
    [IN_UNION;
    Miz3_import_facts.get "@binding:Logic/linear.ml:9:4:RESOLVE_CLAUSE:0"] THEN MESON_TAC []);
  (forall c.
       clause c ==> clause c /\ (forall c'. c' IN {c} ==> clause c')) /\
  (forall p asm1 asm2 c1 c2.
       (clause c1 /\ (forall c. c IN asm1 ==> clause c)) /\
       (clause c2 /\ (forall c. c IN asm2 ==> clause c)) /\
       p IN c1 /\
       ~~ p IN c2
       ==> clause (resolve p c1 c2) /\
           (forall c. c IN asm1 UNION asm2 ==> clause c)) [sufficient] by SIMP_TAC [IN_INSERT; NOT_IN_EMPTY], sufficient2;
qed by MATCH_MP_TAC ppresproof_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A kind of soundness used later to pick the set-of-support.                *)
(* ------------------------------------------------------------------------- *)

let PPRESPROOF_CONSEQUENCE = Miz3_inline.prove
 (`!asm cl. ppresproof asm cl
            ==> !d. d psatisfies (IMAGE interp asm) ==> pholds d (interp cl)`,
  ("@binding:Logic/linear.ml:68:4:PPRESPROOF_CONSEQUENCE:0", {miz|!asm cl.
    ppresproof asm cl
    ==> (!d. d psatisfies IMAGE interp asm ==> pholds d (interp cl)) [1]
proof
  !c.
      clause c
      ==> (!d.
               (!c'. c' = c ==> (?p. p IN c' /\ pholds d p))
               ==> (?p. p IN c /\ pholds d p)) [2] by MESON_TAC [];
  !c.
      clause c
      ==> (!d.
               (!c'. c' IN {c} ==> (?p. p IN c' /\ pholds d p))
               ==> (?p. p IN c /\ pholds d p)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMAGE; IN_INSERT; NOT_IN_EMPTY; psatisfies; IN_ELIM_THM]),2;
  !asm1 asm2 p c1 c2.
      (!d.
           (!c. c IN asm1 ==> (?p. p IN c /\ pholds d p))
           ==> (?p. p IN c1 /\ pholds d p)) /\
      (!d.
           (!c. c IN asm2 ==> (?p. p IN c /\ pholds d p))
           ==> (?p. p IN c2 /\ pholds d p)) /\
      p IN c1 /\
      ~~ p IN c2
      ==> (!d.
               (!c.
                    c IN asm1 UNION asm2 ==> (?p. p IN c /\ pholds d p))
               ==> (?p'. p' IN resolve p c1 c2 /\ pholds d p')) [4]
  proof
    let asm1 asm2 be (form->bool)->bool;
    let p be form;
    let c1 c2 be form->bool;
    !d.
    (!c. c IN asm1 \/ c IN asm2 ==> (?p. p IN c /\ pholds d p))
    ==> (!d.
       (!c. c IN asm1 ==> (?p. p IN c /\ pholds d p))
       ==> (?p. p IN c1 /\ pholds d p)) /\
    (!d.
       (!c. c IN asm2 ==> (?p. p IN c /\ pholds d p))
       ==> (?p. p IN c2 /\ pholds d p)) /\
    p IN c1 /\
    ~~ p IN c2
    ==> (?p'. p' IN resolve p c1 c2 /\ pholds d p') [5]
    proof
      let d be form->bool;
      assume !c. c IN asm1 \/ c IN asm2 ==> (?p. p IN c /\ pholds d p) [6];
      ~~ p IN c2
      ==> p IN c1
      ==> ((!c. c IN asm1 ==> (?p. p IN c /\ pholds d p))
           ==> (?p. p IN c1 /\ pholds d p)) /\
          ((!c. c IN asm2 ==> (?p. p IN c /\ pholds d p))
           ==> (?p. p IN c2 /\ pholds d p))
      ==> (?p'. p' IN resolve p c1 c2 /\ pholds d p') [7]
      proof
        assume ~~ p IN c2 [8];
        assume p IN c1 [9];
        !r q.
            pholds d r
            ==> r IN c2
            ==> pholds d q
            ==> q IN c1
            ==> (?p'. p' IN resolve p c1 c2 /\ pholds d p') [10]
        proof
          let r q be form;
          assume pholds d r [11];
          assume r IN c2 [12];
          assume pholds d q [13];
          assume q IN c1 [14];
          ?p'.
              (p' IN c1 /\ ~(p' = p) \/ p' IN c2 /\ ~(p' = ~~ p)) /\
              pholds d p' [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PHOLDS_NEGATE]),6,9,8,14,13,12,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; IN_UNION; IN_DELETE]),6,9,8,14,13,12,11,15;
        (?p. p IN c1 /\ pholds d p) /\ (?p. p IN c2 /\ pholds d p)
        ==> (?p'. p' IN resolve p c1 c2 /\ pholds d p') [16] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "q:form") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "r:form") STRIP_ASSUME_TAC))),6,9,8,10;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC []),6,9,8,16;
      p IN c1 /\ ~~ p IN c2
      ==> ((!c. c IN asm1 ==> (?p. p IN c /\ pholds d p))
           ==> (?p. p IN c1 /\ pholds d p)) /\
          ((!c. c IN asm2 ==> (?p. p IN c /\ pholds d p))
           ==> (?p. p IN c2 /\ pholds d p))
      ==> (?p'. p' IN resolve p c1 c2 /\ pholds d p') [17]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
      (!d.
           ((!c. c IN asm1 ==> (?p. p IN c /\ pholds d p))
            ==> (?p. p IN c1 /\ pholds d p)) /\
           ((!c. c IN asm2 ==> (?p. p IN c /\ pholds d p))
            ==> (?p. p IN c2 /\ pholds d p))) /\
      p IN c1 /\
      ~~ p IN c2
      ==> (?p'. p' IN resolve p c1 c2 /\ pholds d p') [18]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ((o) MP_TAC (SPEC (parse_term "d:form->bool"))) MP_TAC)),6,17;
      ((!d.
            ((!c. c IN asm1 ==> (?p. p IN c /\ pholds d p))
             ==> (?p. p IN c1 /\ pholds d p)) /\
            ((!c. c IN asm2 ==> (?p. p IN c /\ pholds d p))
             ==> (?p. p IN c2 /\ pholds d p))) /\
       p IN c1) /\
      ~~ p IN c2
      ==> (?p'. p' IN resolve p c1 c2 /\ pholds d p') [19]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC]),6,18;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJ_ASSOC; AND_FORALL_THM]),6,19;
    (!d.
    (!c. c IN asm1 ==> (?p. p IN c /\ pholds d p))
    ==> (?p. p IN c1 /\ pholds d p)) /\
    (!d.
    (!c. c IN asm2 ==> (?p. p IN c /\ pholds d p))
    ==> (?p. p IN c2 /\ pholds d p)) /\
    p IN c1 /\
    ~~ p IN c2
    ==> (!d.
    (!c. c IN asm1 \/ c IN asm2 ==> (?p. p IN c /\ pholds d p))
    ==> (?p'. p' IN resolve p c1 c2 /\ pholds d p')) [20]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (then_ GEN_TAC DISCH_TAC) (MP_TAC th))),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psatisfies; IN_UNION]),20;
  !p asm1 asm2 c1 c2.
      (!d.
           (!c. c IN asm1 ==> (?p. p IN c /\ pholds d p))
           ==> (?p. p IN c1 /\ pholds d p)) /\
      (!d.
           (!c. c IN asm2 ==> (?p. p IN c /\ pholds d p))
           ==> (?p. p IN c2 /\ pholds d p)) /\
      p IN c1 /\
      ~~ p IN c2
      ==> (!d.
               (!c.
                    c IN asm1 UNION asm2 ==> (?p. p IN c /\ pholds d p))
               ==> (?p'. p' IN resolve p c1 c2 /\ pholds d p')) [21] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "p:form";
  parse_term "asm1:(form->bool)->bool";
  parse_term "asm2:(form->bool)->bool";
  parse_term "c1:form->bool";
  parse_term "c2:form->bool"]),4;
  (!c.
       clause c
       ==> (!d.
                (!c'. c' IN {c} ==> (?p. p IN c' /\ pholds d p))
                ==> (?p. p IN c /\ pholds d p))) /\
  (!p asm1 asm2 c1 c2.
       (!d.
            (!c. c IN asm1 ==> (?p. p IN c /\ pholds d p))
            ==> (?p. p IN c1 /\ pholds d p)) /\
       (!d.
            (!c. c IN asm2 ==> (?p. p IN c /\ pholds d p))
            ==> (?p. p IN c2 /\ pholds d p)) /\
       p IN c1 /\
       ~~ p IN c2
       ==> (!d.
                (!c.
                     c IN asm1 UNION asm2
                     ==> (?p. p IN c /\ pholds d p))
                ==> (?p'. p' IN resolve p c1 c2 /\ pholds d p'))) [22]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,21;
  !asm cl.
      ppresproof asm cl
      ==> (!d.
               (!c. c IN asm ==> (?p. p IN c /\ pholds d p))
               ==> (?p. p IN cl /\ pholds d p)) [23]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ppresproof_INDUCT),22;
  !asm.
      (!cl.
           ppresproof asm cl
           ==> (!d.
                    (!c. c IN asm ==> (?p. p IN c /\ pholds d p))
                    ==> (?p. p IN cl /\ pholds d p)))
      ==> (!cl.
               ppresproof asm cl
               ==> (!d.
                        d psatisfies IMAGE interp asm
                        ==> pholds d (interp cl))) [24]
  proof
    let asm be (form->bool)->bool;
    !cl.
    (ppresproof asm cl
    ==> (!d.
        (!c. c IN asm ==> (?p. p IN c /\ pholds d p))
        ==> (?p. p IN cl /\ pholds d p)))
    ==> ppresproof asm cl
    ==> (!d. d psatisfies IMAGE interp asm ==> pholds d (interp cl)) [25]
    proof
      let cl be form->bool;
      ppresproof asm cl
      ==> (ppresproof asm cl
           ==> (!d.
                    (!c. c IN asm ==> (?p. p IN c /\ pholds d p))
                    ==> (?p. p IN cl /\ pholds d p)))
      ==> ppresproof asm cl
      ==> (!d. d psatisfies IMAGE interp asm ==> pholds d (interp cl)) [26]
      proof
        assume ppresproof asm cl [27];
        !d.
            ((!c. c IN asm ==> (?p. p IN c /\ pholds d p))
             ==> (?p. p IN cl /\ pholds d p))
            ==> (!p. p IN IMAGE interp asm ==> pholds d p)
            ==> pholds d (interp cl) [28]
        proof
          let d be form->bool;
          ((!c. c IN asm ==> (?p. p IN c /\ pholds d p))
           ==> (?p. p IN cl /\ pholds d p))
          ==> (!p x. p = interp x /\ x IN asm ==> pholds d (interp x))
          ==> pholds d (interp cl) [29]
            by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [PHOLDS_INTERP; clause; PPRESPROOF_CLAUSE]),27;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [IN_IMAGE; LEFT_IMP_EXISTS_THM]),27,29;
        (!d.
             (!c. c IN asm ==> (?p. p IN c /\ pholds d p))
             ==> (?p. p IN cl /\ pholds d p))
        ==> (!d.
                 (!p. p IN IMAGE interp asm ==> pholds d p)
                 ==> pholds d (interp cl)) [30]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_FORALL),27,28;
        (!d.
             (!c. c IN asm ==> (?p. p IN c /\ pholds d p))
             ==> (?p. p IN cl /\ pholds d p))
        ==> (!d.
                 d psatisfies IMAGE interp asm ==> pholds d (interp cl)) [31]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [psatisfies]),27,30;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),27,31;
      ~ppresproof asm cl
      ==> (ppresproof asm cl
           ==> (!d.
                    (!c. c IN asm ==> (?p. p IN c /\ pholds d p))
                    ==> (?p. p IN cl /\ pholds d p)))
      ==> ppresproof asm cl
      ==> (!d. d psatisfies IMAGE interp asm ==> pholds d (interp cl)) [32]
      proof
        assume ~ppresproof asm cl [33];
      qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),33;
    qed
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "ppresproof asm cl")),26,32;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_FORALL),25;
  (!asm cl.
       ppresproof asm cl
       ==> (!d.
                (!c. c IN asm ==> (?p. p IN c /\ pholds d p))
                ==> (?p. p IN cl /\ pholds d p)))
  ==> (!asm cl.
           ppresproof asm cl
           ==> (!d.
                    d psatisfies IMAGE interp asm
                    ==> pholds d (interp cl))) [34]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_FORALL),24;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!asm cl. ppresproof asm cl\n            ==> !d. (!c. c IN asm ==> ?p. p IN c /\\ pholds d p)\n                    ==> ?p. p IN cl /\\ pholds d p")
  MP_TAC),23,34;
|miz}));;

let PPRESPROOF_SOUND = Miz3_inline.prove
 (`!asm. ppresproof asm {} ==> ~(psatisfiable (IMAGE interp asm))`,
  ("@binding:Logic/linear.ml:102:4:PPRESPROOF_SOUND:0", {miz|forall asm. ppresproof asm {} ==> ~psatisfiable (IMAGE interp asm)
proof
  let asm be (form->bool)->bool;
  (forall d. ~(d psatisfies IMAGE interp asm))
  ==> ~(exists v. forall p. p IN IMAGE interp asm ==> pholds v p) [sufficient3] by (REWRITE_TAC [psatisfies] THEN MESON_TAC []);
  (forall d. d psatisfies IMAGE interp asm ==> pholds d (interp {}))
  ==> ~(exists v. forall p. p IN IMAGE interp asm ==> pholds v p) [sufficient2] by SIMP_TAC [PHOLDS_INTERP; FINITE_RULES; NOT_IN_EMPTY], sufficient3;
  (forall d. d psatisfies IMAGE interp asm ==> pholds d (interp {}))
  ==> ~psatisfiable (IMAGE interp asm) [sufficient] by REWRITE_TAC [psatisfiable], sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP PPRESPROOF_CONSEQUENCE)), sufficient;
|miz}));;

let PPRESPROOF_ALLNEGATIVE = Miz3_inline.prove
 (`!asm. ppresproof asm {} ==> ?c. c IN asm /\ !p. p IN c ==> negative p`,
  ("@binding:Logic/linear.ml:109:4:PPRESPROOF_ALLNEGATIVE:0", {miz|forall asm.
    ppresproof asm {}
    ==> (exists c. c IN asm /\ (forall p. p IN c ==> negative p))
proof
  let asm be (form->bool)->bool;
  assume ppresproof asm {} [hyp];
  ~psatisfiable (IMAGE interp asm) [fact] by MATCH_MP PPRESPROOF_SOUND, hyp;
  (forall c. ~(c IN asm /\ (forall p. p IN c ==> negative p)))
  ==> (exists v. forall p. p IN IMAGE interp asm ==> pholds v p) [sufficient4]
  proof
    assume forall c. ~(c IN asm /\ (forall p. p IN c ==> negative p)) [hyp2];
    take \(x :form). true;
    forall p x. p = interp x /\ x IN asm ==> pholds (\x. true) (interp x) [sufficient5]
    proof
      let p be form;
      now [sufficient6]
        let c be form->bool;
        thus p = interp c /\ c IN asm ==> pholds (\x. true) (interp c)
        proof
          now [sufficient7]
            assume c IN asm [hyp3];
            thus pholds (\x. true) (interp c)
            proof
              FINITE c [first] by ASM_MESON_TAC [PPRESPROOF_CLAUSE; clause], hyp, hyp2, hyp3;
              exists p. p IN c /\ pholds (\x. true) p [second]
              proof
                ~(c IN asm /\ (forall p. p IN c ==> negative p)) [fact2] by SPEC `c:form->bool`, hyp2;
                now [sufficient12]
                  let q be form;
                  thus q IN c /\ ~negative q ==> q IN c /\ pholds (\x. true) q
                  proof
                    q IN c /\ ~negative q ==> pholds (\x. true) q [sufficient13]
                    proof
                      assume q IN c /\ ~negative q [hyp4];
                      q IN c [part] by MESON_TAC, hyp4;
                      ~negative q [part2] by MESON_TAC, hyp4;
                      literal q [first2] by ASM_MESON_TAC [PPRESPROOF_CLAUSE; clause], hyp, hyp3, part, part2;
                      literal q ==> pholds (\x. true) q [second2]
                      proof
                        now [first3]
                          let q' be num;
                          let l be (term)list;
                          assume q = Atom q' l [hyp5];
                          thus pholds (\x. true) q
                          proof
                            ~negative q ==> pholds (\x. true) q [sufficient15] by ASM_REWRITE_TAC [pholds], hyp5;
                          qed by MATCH_MP_TAC, sufficient15, part2;
                        end;
                        now [second3]
                          let q' be form;
                          let q'' be num;
                          let l be (term)list;
                          assume q' = Atom q'' l [hyp6];
                          assume q = Not q' [hyp7];
                          thus pholds (\x. true) q
                          proof
                            ~negative (Not (Atom q'' l)) ==> pholds (\x. true) (Not (Atom q'' l)) [sufficient17] by (REWRITE_TAC [negative; Not_DEF; form_INJ] THEN MESON_TAC []), hyp, hyp3, part, hyp6, hyp7;
                            ~negative q ==> pholds (\x. true) q [sufficient16] by ASM_REWRITE_TAC [pholds], hyp, hyp3, part, hyp6, hyp7, sufficient17;
                          qed by MATCH_MP_TAC, sufficient16, part2;
                        end;
                        (exists q' l. q = Atom q' l) \/
                        (exists q'. (exists q l. q' = Atom q l) /\ q = Not q')
                        ==> pholds (\x. true) q [sufficient14] by REPEAT STRIP_TAC, hyp, hyp3, part, part2, first3, second3;
                      qed by REWRITE_TAC [literal; ATOM], sufficient14;
                    qed by SUBGOAL_THEN `literal q` MP_TAC, hyp, hyp3, part, part2, first2, second2;
                  qed by SIMP_TAC [], hyp, hyp3, sufficient13;
                end;
                forall p. p IN c /\ ~negative p ==> p IN c /\ pholds (\x. true) p [sufficient11] by X_GEN_TAC `q:form`, hyp, hyp3, sufficient12;
                (exists p. p IN c /\ ~negative p)
                ==> (exists p. p IN c /\ pholds (\x. true) p) [sufficient10] by MATCH_MP_TAC MONO_EXISTS, sufficient11;
                ~(forall p. p IN c ==> negative p)
                ==> (exists p. p IN c /\ pholds (\x. true) p) [sufficient9] by REWRITE_TAC [NOT_FORALL_THM; NOT_IMP], sufficient10;
                ~(c IN asm /\ (forall p. p IN c ==> negative p))
                ==> (exists p. p IN c /\ pholds (\x. true) p) [sufficient8] by ASM_REWRITE_TAC [], hyp, hyp3, sufficient9;
              qed by MATCH_MP_TAC, sufficient8, fact2;
            qed by SUBGOAL_THEN `FINITE(c:form->bool)`
              (fun th -> SIMP_TAC [th; PHOLDS_INTERP]), hyp, hyp2, hyp3, first, second;
          end;
        qed by DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC), hyp, hyp2, sufficient7;
      end;
    qed by X_GEN_TAC `c:form->bool`, hyp, hyp2, sufficient6;
  qed by SIMP_TAC [IN_IMAGE; LEFT_IMP_EXISTS_THM], hyp, hyp2, sufficient5;
  ~(exists c. c IN asm /\ (forall p. p IN c ==> negative p))
  ==> (exists v. forall p. p IN IMAGE interp asm ==> pholds v p) [sufficient3] by REWRITE_TAC [NOT_EXISTS_THM], sufficient4;
  ~(exists c. c IN asm /\ (forall p. p IN c ==> negative p))
  ==> ~ ~psatisfiable (IMAGE interp asm) [sufficient2] by REWRITE_TAC [psatisfiable], sufficient3;
  ~psatisfiable (IMAGE interp asm)
  ==> (exists c. c IN asm /\ (forall p. p IN c ==> negative p)) [sufficient] by CONV_TAC CONTRAPOS_CONV, hyp, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Linear propositional proof.                                               *)
(* ------------------------------------------------------------------------- *)

let lpresproof_RULES,lpresproof_INDUCT,lpresproof_CASES =
  new_inductive_definition
   `(!cl. cl IN hyps ==> lpresproof hyps [cl]) /\
    (!c1 c2 lis p.
        lpresproof hyps (CONS c1 lis) /\
        (c2 IN hyps \/ MEM c2 lis) /\
        p IN c1 /\ ~~p IN c2
        ==> lpresproof hyps (CONS (resolve p c1 c2) (CONS c1 lis)))`;;

let LPRESPROOF_MONO = Miz3_inline.prove
 (`!hyps hyps' c.
        hyps SUBSET hyps' /\ lpresproof hyps c ==> lpresproof hyps' c`,
  ("@binding:Logic/linear.ml:146:4:LPRESPROOF_MONO:0", {miz|forall hyps hyps' c.
    hyps SUBSET hyps' /\ lpresproof hyps c ==> lpresproof hyps' c
proof
  let hyps hyps' be (form->bool)->bool;
  let c be (form->bool)list;
  now [sufficient]
    assume hyps SUBSET hyps' [hyp];
    thus lpresproof hyps c ==> lpresproof hyps' c
    proof
      (forall cl. cl IN hyps ==> lpresproof hyps' [cl]) /\
      (forall c1 c2 lis p.
           lpresproof hyps' (CONS c1 lis) /\
           (c2 IN hyps \/ MEM c2 lis) /\
           p IN c1 /\
           ~~ p IN c2
           ==> lpresproof hyps' (CONS (resolve p c1 c2) (CONS c1 lis))) [sufficient3] by ASM_MESON_TAC [lpresproof_RULES; SUBSET], hyp;
      forall c. lpresproof hyps c ==> lpresproof hyps' c [sufficient2] by MATCH_MP_TAC lpresproof_INDUCT, sufficient3;
    qed by SPEC_TAC
      (`c:(form->bool)list`, `c:(form->bool)list`), hyp, sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Resolution where one argument is a tautology.                             *)
(* ------------------------------------------------------------------------- *)

let RESOLVE_SYM = Miz3_inline.prove
 (`!c1 c2 p. literal p ==> (resolve (~~p) c1 c2 = resolve p c2 c1)`,
  ("@binding:Logic/linear.ml:158:4:RESOLVE_SYM:0", {miz|forall c1 c2 p. literal p ==> resolve (~~ p) c1 c2 = resolve p c2 c1 by SIMP_TAC [resolve; NEGATE_NEGATE; UNION_ACI];
|miz}));;

let RESOLVE_TAUT_L = Miz3_inline.prove
 (`!c1 c2 p. clause c1 /\ tautologous c1
             ==> tautologous(resolve p c1 c2) \/ c2 SUBSET (resolve p c1 c2)`,
  ("@binding:Logic/linear.ml:162:4:RESOLVE_TAUT_L:0", {miz|!c1 c2 p.
    clause c1 /\ tautologous c1
    ==> tautologous (resolve p c1 c2) \/ c2 SUBSET resolve p c1 c2 [1]
proof
  !c1 c2 p.
      (FINITE c1 /\ (!p. p IN c1 ==> literal p)) /\
      (?p. p IN c1 /\ ~~ p IN c1)
      ==> (?p'.
               (p' IN c1 /\ ~(p' = p) \/ p' IN c2 /\ ~(p' = ~~ p)) /\
               (~~ p' IN c1 /\ ~(~~ p' = p) \/
                ~~ p' IN c2 /\ ~(~~ p' = ~~ p))) \/
          (!x.
               x IN c2
               ==> x IN c1 /\ ~(x = p) \/ x IN c2 /\ ~(x = ~~ p)) [2]
  proof
    let c1 c2 be form->bool;
    let p be form;
    FINITE c1 /\ (!p. p IN c1 ==> literal p)
    ==> (?p. p IN c1 /\ ~~ p IN c1)
    ==> (?p'.
    (p' IN c1 /\ ~(p' = p) \/ p' IN c2 /\ ~(p' = ~~ p)) /\
    (~~ p' IN c1 /\ ~(~~ p' = p) \/ ~~ p' IN c2 /\ ~(~~ p' = ~~ p))) \/
    (!x. x IN c2 ==> x IN c1 /\ ~(x = p) \/ x IN c2 /\ ~(x = ~~ p)) [3]
    proof
      assume FINITE c1 /\ (!p. p IN c1 ==> literal p) [4];
      !q.
          ~~ q IN c1
          ==> q IN c1
          ==> (?p'.
                   (p' IN c1 /\ ~(p' = p) \/ p' IN c2 /\ ~(p' = ~~ p)) /\
                   (~~ p' IN c1 /\ ~(~~ p' = p) \/
                    ~~ p' IN c2 /\ ~(~~ p' = ~~ p))) \/
              (!x.
                   x IN c2
                   ==> x IN c1 /\ ~(x = p) \/ x IN c2 /\ ~(x = ~~ p)) [5]
      proof
        let q be form;
        assume ~~ q IN c1 [6];
        assume q IN c1 [7];
        p = q \/ p = ~~ q
        ==> (?p'.
                 (p' IN c1 /\ ~(p' = p) \/ p' IN c2 /\ ~(p' = ~~ p)) /\
                 (~~ p' IN c1 /\ ~(~~ p' = p) \/
                  ~~ p' IN c2 /\ ~(~~ p' = ~~ p))) \/
            (!x.
                 x IN c2
                 ==> x IN c1 /\ ~(x = p) \/ x IN c2 /\ ~(x = ~~ p)) [8]
        proof
          assume p = q \/ p = ~~ q [9];
          (?p'.
               (p' IN c1 /\ ~(p' = q) \/ p' IN c2 /\ ~(p' = ~~ q)) /\
               (~~ p' IN c1 /\ ~(~~ p' = q) \/
                ~~ p' IN c2 /\ ~(~~ p' = ~~ q))) \/
          (!x.
               x IN c2
               ==> x IN c1 /\ ~(x = q) \/ x IN c2 /\ ~(x = ~~ q)) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [NEGATE_REFL; NEGATE_NEGATE]),4,7,6;
          (?p'.
               (p' IN c1 /\ ~(p' = ~~ q) \/
                p' IN c2 /\ ~(p' = ~~ (~~ q))) /\
               (~~ p' IN c1 /\ ~(~~ p' = ~~ q) \/
                ~~ p' IN c2 /\ ~(~~ p' = ~~ (~~ q)))) \/
          (!x.
               x IN c2
               ==> x IN c1 /\ ~(x = ~~ q) \/
                   x IN c2 /\ ~(x = ~~ (~~ q))) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [NEGATE_REFL; NEGATE_NEGATE]),4,7,6;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (FIRST_X_ASSUM (DISJ_CASES_THEN SUBST_ALL_TAC)),4,7,6,9,10,11;
        ~(p = q \/ p = ~~ q)
        ==> (?p'.
                 (p' IN c1 /\ ~(p' = p) \/ p' IN c2 /\ ~(p' = ~~ p)) /\
                 (~~ p' IN c1 /\ ~(~~ p' = p) \/
                  ~~ p' IN c2 /\ ~(~~ p' = ~~ p))) \/
            (!x.
                 x IN c2
                 ==> x IN c1 /\ ~(x = p) \/ x IN c2 /\ ~(x = ~~ p)) [12]
        proof
          assume ~(p = q \/ p = ~~ q) [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_REFL; NEGATE_NEGATE]),4,7,6,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(p = q) \\/ (p = ~~q)")),4,7,6,8,12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:form") STRIP_ASSUME_TAC)),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [tautologous; SUBSET; resolve; IN_DELETE; IN_UNION; clause]),2;
|miz}));;

let RESOLVE_TAUT_R = Miz3_inline.prove
 (`!c1 c2 p. clause c2 /\ tautologous c2 /\ literal p
             ==> tautologous(resolve p c1 c2) \/ c1 SUBSET (resolve p c1 c2)`,
  ("@binding:Logic/linear.ml:172:4:RESOLVE_TAUT_R:0", {miz|!c1 c2 p.
    clause c2 /\ tautologous c2 /\ literal p
    ==> tautologous (resolve p c1 c2) \/ c1 SUBSET resolve p c1 c2 [1]
proof
  !c1 c2 p.
      (FINITE c2 /\ (!p. p IN c2 ==> literal p)) /\
      (?p. p IN c2 /\ ~~ p IN c2) /\
      literal p
      ==> (?p'.
               (p' IN c1 /\ ~(p' = p) \/ p' IN c2 /\ ~(p' = ~~ p)) /\
               (~~ p' IN c1 /\ ~(~~ p' = p) \/
                ~~ p' IN c2 /\ ~(~~ p' = ~~ p))) \/
          (!x.
               x IN c1
               ==> x IN c1 /\ ~(x = p) \/ x IN c2 /\ ~(x = ~~ p)) [2]
  proof
    let c1 c2 be form->bool;
    let p be form;
    FINITE c2 /\ (!p. p IN c2 ==> literal p)
    ==> (?p. p IN c2 /\ ~~ p IN c2) /\ literal p
    ==> (?p'.
    (p' IN c1 /\ ~(p' = p) \/ p' IN c2 /\ ~(p' = ~~ p)) /\
    (~~ p' IN c1 /\ ~(~~ p' = p) \/ ~~ p' IN c2 /\ ~(~~ p' = ~~ p))) \/
    (!x. x IN c1 ==> x IN c1 /\ ~(x = p) \/ x IN c2 /\ ~(x = ~~ p)) [3]
    proof
      assume FINITE c2 /\ (!p. p IN c2 ==> literal p) [4];
      literal p
      ==> (?p. p IN c2 /\ ~~ p IN c2)
      ==> (?p'.
               (p' IN c1 /\ ~(p' = p) \/ p' IN c2 /\ ~(p' = ~~ p)) /\
               (~~ p' IN c1 /\ ~(~~ p' = p) \/
                ~~ p' IN c2 /\ ~(~~ p' = ~~ p))) \/
          (!x.
               x IN c1
               ==> x IN c1 /\ ~(x = p) \/ x IN c2 /\ ~(x = ~~ p)) [5]
      proof
        assume literal p [6];
        !q.
            ~~ q IN c2
            ==> q IN c2
            ==> (?p'.
                     (p' IN c1 /\ ~(p' = p) \/
                      p' IN c2 /\ ~(p' = ~~ p)) /\
                     (~~ p' IN c1 /\ ~(~~ p' = p) \/
                      ~~ p' IN c2 /\ ~(~~ p' = ~~ p))) \/
                (!x.
                     x IN c1
                     ==> x IN c1 /\ ~(x = p) \/ x IN c2 /\ ~(x = ~~ p)) [7]
        proof
          let q be form;
          assume ~~ q IN c2 [8];
          assume q IN c2 [9];
          p = q \/ p = ~~ q
          ==> (?p'.
                   (p' IN c1 /\ ~(p' = p) \/ p' IN c2 /\ ~(p' = ~~ p)) /\
                   (~~ p' IN c1 /\ ~(~~ p' = p) \/
                    ~~ p' IN c2 /\ ~(~~ p' = ~~ p))) \/
              (!x.
                   x IN c1
                   ==> x IN c1 /\ ~(x = p) \/ x IN c2 /\ ~(x = ~~ p)) [10]
          proof
            assume p = q \/ p = ~~ q [11];
            ~~ q IN c2
            ==> q IN c2
            ==> literal q
            ==> (?p'.
                     (p' IN c1 /\ ~(p' = q) \/
                      p' IN c2 /\ ~(p' = ~~ q)) /\
                     (~~ p' IN c1 /\ ~(~~ p' = q) \/
                      ~~ p' IN c2 /\ ~(~~ p' = ~~ q))) \/
                (!x.
                     x IN c1
                     ==> x IN c1 /\ ~(x = q) \/ x IN c2 /\ ~(x = ~~ q)) [12]
            proof
              assume ~~ q IN c2 [13];
              assume q IN c2 [14];
              assume literal q [15];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_REFL; NEGATE_NEGATE]),4,15,14,13;
            ~~ q IN c2
            ==> q IN c2
            ==> literal (~~ q)
            ==> (?p'.
                     (p' IN c1 /\ ~(p' = ~~ q) \/
                      p' IN c2 /\ ~(p' = ~~ (~~ q))) /\
                     (~~ p' IN c1 /\ ~(~~ p' = ~~ q) \/
                      ~~ p' IN c2 /\ ~(~~ p' = ~~ (~~ q)))) \/
                (!x.
                     x IN c1
                     ==> x IN c1 /\ ~(x = ~~ q) \/
                         x IN c2 /\ ~(x = ~~ (~~ q))) [16]
            proof
              assume ~~ q IN c2 [17];
              assume q IN c2 [18];
              assume literal (~~ q) [19];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_REFL; NEGATE_NEGATE]),4,19,18,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM (DISJ_CASES_THEN SUBST_ALL_TAC)),4,6,9,8,11,12,16;
          ~(p = q \/ p = ~~ q)
          ==> (?p'.
                   (p' IN c1 /\ ~(p' = p) \/ p' IN c2 /\ ~(p' = ~~ p)) /\
                   (~~ p' IN c1 /\ ~(~~ p' = p) \/
                    ~~ p' IN c2 /\ ~(~~ p' = ~~ p))) \/
              (!x.
                   x IN c1
                   ==> x IN c1 /\ ~(x = p) \/ x IN c2 /\ ~(x = ~~ p)) [20]
          proof
            assume ~(p = q \/ p = ~~ q) [21];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_REFL; NEGATE_NEGATE]),4,6,9,8,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(p = q) \\/ (p = ~~q)")),4,6,9,8,10,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:form") STRIP_ASSUME_TAC)),4,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [tautologous; SUBSET; resolve; IN_DELETE; IN_UNION; clause]),2;
|miz}));;

let SUBSET_TAUT = Miz3_inline.prove
 (`!c1 c2. tautologous c1 /\ c1 SUBSET c2 ==> tautologous c2`,
  ("@binding:Logic/linear.ml:183:4:SUBSET_TAUT:0", {miz|!(c1:form->bool) (c2:form->bool).
    (tautologous:(form->bool)->bool) (c1:form->bool) /\
    (c1:form->bool) SUBSET (c2:form->bool)
    ==> (tautologous:(form->bool)->bool) (c2:form->bool) [1]
proof
  !(c1:form->bool) (c2:form->bool).
      (?(p:form).
           (p:form) IN (c1:form->bool) /\
           (~~ :form->form) (p:form) IN (c1:form->bool)) /\
      (!(x:form).
           (x:form) IN (c1:form->bool) ==> (x:form) IN (c2:form->bool))
      ==> (?(p:form).
               (p:form) IN (c2:form->bool) /\
               (~~ :form->form) (p:form) IN (c2:form->bool)) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [tautologous; SUBSET]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Auxiliary concept about preserving the branch.                            *)
(* ------------------------------------------------------------------------- *)

let suffix = new_recursive_definition list_RECURSION
  `(suffix lis [] <=> (lis = [])) /\
   (suffix lis (CONS s cs) <=> (lis = CONS s cs) \/ suffix lis cs)`;;

let SUFFIX_REFL = Miz3_inline.prove
 (`!lis. suffix lis lis`,
  ("@binding:Logic/linear.ml:195:4:SUFFIX_REFL:0", {miz|(!(lis :(?225314)list). suffix lis lis) [1]
proof
  suffix ([] :(?225314)list) ([] :(?225314)list) [2]
    by ASM_REWRITE_TAC [suffix];
  !h (t :(?225314)list).
      suffix (t :(?225314)list) (t :(?225314)list)
      ==> suffix (CONS h (t :(?225314)list))
          (CONS h (t :(?225314)list)) [3]
  proof
    let h be ?225314;
    let t be (?225314)list;
    assume suffix t t [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [suffix]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let SUFFIX_BUTLAST = Miz3_inline.prove
 (`!l1 l2. suffix l1 l2 /\ ~(l1 = []) ==> (LAST l1 :A = LAST l2)`,
  ("@binding:Logic/linear.ml:199:4:SUFFIX_BUTLAST:0", {miz|(!(l1 :(A)list). !l2. suffix l1 l2 /\ ~(l1 = []) ==> LAST l1 = LAST l2) [1]
proof
  let l1 be (A)list;
  l1 = [] ==> (!l2. suffix l1 l2 /\ ~(l1 = []) ==> LAST l1 = LAST l2) [2]
  proof
    assume (l1 = []) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  ~(l1 = [])
  ==> (!l2. suffix l1 l2 /\ ~(l1 = []) ==> LAST l1 = LAST l2) [4]
  proof
    assume ~(l1 = []) [5];
    (suffix l1 [] ==> LAST l1 = LAST []) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [suffix; LAST]),5;
    !h t.
    (suffix l1 t ==> LAST l1 = LAST t)
    ==> suffix l1 (CONS h t)
    ==> LAST l1 = LAST (CONS h t) [7]
    proof
      let h be A;
      let t be (A)list;
      assume suffix l1 t ==> LAST l1 = LAST t [8];
      l1 = CONS h t ==> LAST l1 = (if t = [] then h else LAST t) [9]
      proof
        assume l1 = CONS h t [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LAST]),5,8,10;
      suffix l1 t ==> LAST l1 = (if t = [] then h else LAST t) [11]
      proof
        assume suffix l1 t [12];
        t = [] ==> LAST l1 = h [13]
        proof
          assume (t = []) [14];
          LAST [] = h [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [suffix]),5,8,12,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC []),5,8,12,14,15;
        ~(t = []) ==> LAST l1 = LAST t [16]
        proof
          assume ~(t = []) [17];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),5,8,12,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),5,8,12,13,16;
      l1 = CONS h t \/ suffix l1 t
      ==> LAST l1 = (if t = [] then h else LAST t) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),5,8,9,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [suffix; LAST]),5,8,18;
    !l2. suffix l1 l2 ==> LAST l1 = LAST l2 [19]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),5,6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,19;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "l1:(A)list = []")),2,4;
|miz}));;

let SUFFIX_TRANS = Miz3_inline.prove
 (`!l1 l2 l3. suffix l1 l2 /\ suffix l2 l3 ==> suffix l1 l3`,
  ("@binding:Logic/linear.ml:206:4:SUFFIX_TRANS:0", {miz|(!(l1 :(?225367)list).
 !l2 l3. suffix l1 l2 /\ suffix l2 l3 ==> suffix l1 l3) [1]
proof
  let l1 be (?225367)list;
  !l2 l3. suffix l1 l2 /\ suffix l2 l3 ==> suffix l1 l3 [2]
  proof
    let l2 be (?225367)list;
    (suffix l1 l2 /\ l2 = [] ==> l1 = []) [3] by ASM_MESON_TAC [suffix];
    (suffix l1 l2 /\ suffix l2 [] ==> suffix l1 []) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [suffix]),3;
    !h t.
    (suffix l1 l2 /\ suffix l2 t ==> suffix l1 t)
    ==> suffix l1 l2 /\ suffix l2 (CONS h t)
    ==> suffix l1 (CONS h t) [5]
    proof
      let h be ?225367;
      let t be (?225367)list;
      assume suffix l1 l2 /\ suffix l2 t ==> suffix l1 t [6];
      suffix l1 l2 /\ (l2 = CONS h t \/ suffix l2 t)
      ==> l1 = CONS h t \/ suffix l1 t [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [suffix]),6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [suffix]),6,7;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let SUFFIX_MEM = Miz3_inline.prove
 (`!x:A l lis. suffix (CONS x l) lis ==> MEM x lis`,
  ("@binding:Logic/linear.ml:211:4:SUFFIX_MEM:0", {miz|(!(x :A). !l lis. suffix (CONS x l) lis ==> MEM x lis) [1]
proof
  let x be A;
  !l lis. suffix (CONS x l) lis ==> MEM x lis [2]
  proof
    let l be (A)list;
    (suffix (CONS x l) [] ==> MEM x []) [3]
      by REWRITE_TAC [MEM; suffix; NOT_CONS_NIL; CONS_11];
    !h t.
    (suffix (CONS x l) t ==> MEM x t)
    ==> suffix (CONS x l) (CONS h t)
    ==> MEM x (CONS h t) [4]
    proof
      let h be A;
      let t be (A)list;
      assume suffix (CONS x l) t ==> MEM x t [5];
      x = h /\ l = t \/ suffix (CONS x l) t ==> x = h \/ MEM x t [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; suffix; NOT_CONS_NIL; CONS_11]),5,6;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let SUFFIX_CONS = Miz3_inline.prove
 (`!x l1 l2. suffix l1 l2 ==> suffix l1 (CONS x l2)`,
  ("@binding:Logic/linear.ml:216:4:SUFFIX_CONS:0", {miz|!(x:?225420) l1 l2. (suffix l1 l2 ==> suffix l1 (CONS x l2)) by MESON_TAC [suffix];
|miz}));;

let SUFFIX_LENGTH = Miz3_inline.prove
 (`!l1 l2. suffix l1 l2 ==> LENGTH l1 <= LENGTH l2`,
  ("@binding:Logic/linear.ml:220:4:SUFFIX_LENGTH:0", {miz|(!(l1 :(?225445)list). !l2. suffix l1 l2 ==> LENGTH l1 <= LENGTH l2) [1]
proof
  !l1.
      suffix l1 ([] :(?225445)list)
      ==> LENGTH l1 <= LENGTH ([] :(?225445)list) [2]
    by ASM_SIMP_TAC [suffix; LENGTH; NOT_CONS_NIL; LE_0];
  !h t.
      (!(l1 :(?225445)list). suffix l1 t ==> LENGTH l1 <= LENGTH t)
      ==> (!(l1 :(?225445)list).
           suffix l1 (CONS h t) ==> LENGTH l1 <= LENGTH (CONS h t)) [3]
  proof
    let h be ?225445;
    let t be (?225445)list;
    assume !l1. suffix l1 t ==> LENGTH l1 <= LENGTH t [4];
    !l1. l1 = CONS h t ==> LENGTH l1 <= SUC (LENGTH t) [5]
    proof
      let l1 be (?225445)list;
      assume l1 = CONS h t [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LENGTH; LE_SUC; LE_REFL]),4,6;
    !l1. suffix l1 t ==> LENGTH l1 <= SUC (LENGTH t) [7]
    proof
      let l1 be (?225445)list;
      assume suffix l1 t [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "x <= y ==> x <= SUC y")]),4,8;
    !l1. l1 = CONS h t \/ suffix l1 t ==> LENGTH l1 <= SUC (LENGTH t) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),4,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [suffix; LENGTH; NOT_CONS_NIL; LE_0]),4,9;
  !l2 (l1 :(?225445)list).
      suffix (l1 :(?225445)list) l2
      ==> LENGTH (l1 :(?225445)list) <= LENGTH l2 [10]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),10;
|miz}));;

let NOT_SUFFIX_TAIL = Miz3_inline.prove
 (`!x l. ~(suffix (CONS x l) l)`,
  ("@binding:Logic/linear.ml:227:4:NOT_SUFFIX_TAIL:0", {miz|!(x:?225473) l. (~suffix (CONS x l) l) by MESON_TAC [SUFFIX_LENGTH; LENGTH; ARITH_RULE `~(SUC n <= n)`];
|miz}));;

let SUFFIX_ANTISYM = Miz3_inline.prove
 (`!l1 l2. suffix l1 l2 /\ suffix l2 l1 ==> (l1 = l2)`,
  ("@binding:Logic/linear.ml:231:4:SUFFIX_ANTISYM:0", {miz|(!(l1 :(?225490)list). !l2. suffix l1 l2 /\ suffix l2 l1 ==> l1 = l2) [1]
proof
  suffix ([] :(?225490)list) ([] :(?225490)list) /\
  suffix ([] :(?225490)list) ([] :(?225490)list)
  ==> ([] :(?225490)list) = ([] :(?225490)list) [2]
    by REWRITE_TAC [suffix; NOT_CONS_NIL; CONS_11];
  !h (t :(?225490)list).
      (suffix [] (t :(?225490)list) /\ suffix (t :(?225490)list) []
       ==> [] = (t :(?225490)list))
      ==> suffix [] (CONS h (t :(?225490)list)) /\
          suffix (CONS h (t :(?225490)list)) []
      ==> [] = CONS h (t :(?225490)list) [3]
  proof
    let h be ?225490;
    let t be (?225490)list;
    assume suffix [] t /\ suffix t [] ==> [] = t [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [suffix; NOT_CONS_NIL; CONS_11]),4;
  (!(l2 :(?225490)list). suffix [] l2 /\ suffix l2 [] ==> [] = l2) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !h (t :(?225490)list).
      (!l2.
           suffix (t :(?225490)list) l2 /\ suffix l2 (t :(?225490)list)
           ==> (t :(?225490)list) = l2)
      ==> (!l2.
               suffix (CONS h (t :(?225490)list)) l2 /\
               suffix l2 (CONS h (t :(?225490)list))
               ==> CONS h (t :(?225490)list) = l2) [6]
  proof
    let h be ?225490;
    let t be (?225490)list;
    assume !l2. suffix t l2 /\ suffix l2 t ==> t = l2 [7];
    (suffix (CONS h t) [] /\ suffix [] (CONS h t) ==> CONS h t = []) [8]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [suffix; NOT_CONS_NIL; CONS_11]),7;
    !h' t'.
    (suffix (CONS h t) t' /\ suffix t' (CONS h t) ==> CONS h t = t')
    ==> suffix (CONS h t) (CONS h' t') /\ suffix (CONS h' t') (CONS h t)
    ==> CONS h t = CONS h' t' [9]
    proof
      let h' be ?225490;
      let t' be (?225490)list;
      assume suffix (CONS h t) t' /\ suffix t' (CONS h t)
             ==> CONS h t = t' [10];
      (h = h' /\ t = t' \/ suffix (CONS h t) t') /\
      (h' = h /\ t' = t \/ suffix (CONS h' t') t)
      ==> h = h' /\ t = t' [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [NOT_SUFFIX_TAIL; SUFFIX_TRANS; SUFFIX_CONS]),7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [suffix; NOT_CONS_NIL; CONS_11]),7,10,11;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Main linearization theorem.                                               *)
(* ------------------------------------------------------------------------- *)

let NEGATE_LITERAL = Miz3_inline.prove
 (`!q. literal q ==> literal(~~q)`,
  ("@binding:Logic/linear.ml:241:4:NEGATE_LITERAL:0", {miz|forall q. literal q ==> literal (~~ q)
proof
  now [first]
    let q' be num;
    let l be (term)list;
    let q be form;
    assume q = Atom q' l [hyp];
    thus (exists q' l. ~~ q = Atom q' l) \/
    (exists q'. (exists q l. q' = Atom q l) /\ ~~ q = Not q') by (ASM_SIMP_TAC [] THEN ASM_MESON_TAC [ATOM; NEGATE_ATOM; NEGATE_NEG]), hyp;
  end;
  now [second]
    let q' q be form;
    let q'' be num;
    let l be (term)list;
    assume q' = Atom q'' l [hyp2];
    assume q = Not q' [hyp3];
    thus (exists q' l. ~~ q = Atom q' l) \/
    (exists q'. (exists q l. q' = Atom q l) /\ ~~ q = Not q') by (ASM_SIMP_TAC [] THEN ASM_MESON_TAC [ATOM; NEGATE_ATOM; NEGATE_NEG]), hyp2, hyp3;
  end;
  forall q.
      (exists q' l. q = Atom q' l) \/
      (exists q'. (exists q l. q' = Atom q l) /\ q = Not q')
      ==> (exists q' l. ~~ q = Atom q' l) \/
          (exists q'. (exists q l. q' = Atom q l) /\ ~~ q = Not q') [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [literal; ATOM], sufficient;
|miz}));;

let SYMMETRY_LEMMA_1 = Miz3_inline.prove
  (`(!q basm B casm C c.
        literal q
        ==> (P q basm B casm C c = P (~~q) casm C basm B c)) /\
    (!q basm B casm C. literal q
        ==> (Q q basm B casm C = Q (~~q) casm C basm B)) /\
    (!q basm B casm C.
        Q q basm B casm C
        ==> literal q ==> !c. c IN basm ==> P q basm B casm C c)
    ==> !q basm B casm C.
        Q q basm B casm C
        ==> literal q ==> !c. c IN basm UNION casm ==> P q basm B casm C c`,
  ("@binding:Logic/linear.ml:246:4:SYMMETRY_LEMMA_1:0", {miz|parameter Q be form->(?225681->bool)->?225682->(?225681->bool)->?225682->bool;
parameter P be form->(?225681->bool)->?225682->(?225681->bool)->?225682->?225681->bool;
(!(q:form) (basm:?225681->bool) (B:?225682) (casm:?225681->bool) (C:?225682) 
     (c:?225681).
     (literal:form->bool) (q:form)
     ==> (P:form->(?225681->bool)->?225682->(?225681->bool)->?225682->?225681->bool)
         (q:form)
         (basm:?225681->bool)
         (B:?225682)
         (casm:?225681->bool)
         (C:?225682)
         (c:?225681) =
         (P:form->(?225681->bool)->?225682->(?225681->bool)->?225682->?225681->bool)
         ((~~ :form->form) (q:form))
         (casm:?225681->bool)
         (C:?225682)
         (basm:?225681->bool)
         (B:?225682)
         (c:?225681)) /\
(!(q:form) (basm:?225681->bool) (B:?225682) (casm:?225681->bool) (C:?225682).
     (literal:form->bool) (q:form)
     ==> (Q:form->(?225681->bool)->?225682->(?225681->bool)->?225682->bool)
         (q:form)
         (basm:?225681->bool)
         (B:?225682)
         (casm:?225681->bool)
         (C:?225682) =
         (Q:form->(?225681->bool)->?225682->(?225681->bool)->?225682->bool)
         ((~~ :form->form) (q:form))
         (casm:?225681->bool)
         (C:?225682)
         (basm:?225681->bool)
         (B:?225682)) /\
(!(q:form) (basm:?225681->bool) (B:?225682) (casm:?225681->bool) (C:?225682).
     (Q:form->(?225681->bool)->?225682->(?225681->bool)->?225682->bool)
     (q:form)
     (basm:?225681->bool)
     (B:?225682)
     (casm:?225681->bool)
     (C:?225682)
     ==> (literal:form->bool) (q:form)
     ==> (!(c:?225681).
              (c:?225681) IN (basm:?225681->bool)
              ==> (P:form->(?225681->bool)->?225682->(?225681->bool)->?225682->?225681->bool)
                  (q:form)
                  (basm:?225681->bool)
                  (B:?225682)
                  (casm:?225681->bool)
                  (C:?225682)
                  (c:?225681)))
==> (!(q:form) (basm:?225681->bool) (B:?225682) (casm:?225681->bool) 
         (C:?225682).
         (Q:form->(?225681->bool)->?225682->(?225681->bool)->?225682->bool)
         (q:form)
         (basm:?225681->bool)
         (B:?225682)
         (casm:?225681->bool)
         (C:?225682)
         ==> (literal:form->bool) (q:form)
         ==> (!(c:?225681).
                  (c:?225681) IN
                  (basm:?225681->bool) UNION (casm:?225681->bool)
                  ==> (P:form->(?225681->bool)->?225682->(?225681->bool)->?225682->?225681->bool)
                      (q:form)
                      (basm:?225681->bool)
                      (B:?225682)
                      (casm:?225681->bool)
                      (C:?225682)
                      (c:?225681))) [1]
proof
  (!(q:form) (basm:?225681->bool) (B:?225682) (casm:?225681->bool) (C:?225682) 
       (c:?225681).
       (literal:form->bool) (q:form)
       ==> (P:form->(?225681->bool)->?225682->(?225681->bool)->?225682->?225681->bool)
           (q:form)
           (basm:?225681->bool)
           (B:?225682)
           (casm:?225681->bool)
           (C:?225682)
           (c:?225681) =
           (P:form->(?225681->bool)->?225682->(?225681->bool)->?225682->?225681->bool)
           ((~~ :form->form) (q:form))
           (casm:?225681->bool)
           (C:?225682)
           (basm:?225681->bool)
           (B:?225682)
           (c:?225681)) /\
  (!(q:form) (basm:?225681->bool) (B:?225682) (casm:?225681->bool) (C:?225682).
       (literal:form->bool) (q:form)
       ==> (Q:form->(?225681->bool)->?225682->(?225681->bool)->?225682->bool)
           (q:form)
           (basm:?225681->bool)
           (B:?225682)
           (casm:?225681->bool)
           (C:?225682) =
           (Q:form->(?225681->bool)->?225682->(?225681->bool)->?225682->bool)
           ((~~ :form->form) (q:form))
           (casm:?225681->bool)
           (C:?225682)
           (basm:?225681->bool)
           (B:?225682)) /\
  (!(q:form) (basm:?225681->bool) (B:?225682) (casm:?225681->bool) (C:?225682).
       (Q:form->(?225681->bool)->?225682->(?225681->bool)->?225682->bool)
       (q:form)
       (basm:?225681->bool)
       (B:?225682)
       (casm:?225681->bool)
       (C:?225682)
       ==> (literal:form->bool) (q:form)
       ==> (!(c:?225681).
                (c:?225681) IN (basm:?225681->bool)
                ==> (P:form->(?225681->bool)->?225682->(?225681->bool)->?225682->?225681->bool)
                    (q:form)
                    (basm:?225681->bool)
                    (B:?225682)
                    (casm:?225681->bool)
                    (C:?225682)
                    (c:?225681)))
  ==> (!(q:form) (basm:?225681->bool) (B:?225682) (casm:?225681->bool) 
           (C:?225682).
           (Q:form->(?225681->bool)->?225682->(?225681->bool)->?225682->bool)
           (q:form)
           (basm:?225681->bool)
           (B:?225682)
           (casm:?225681->bool)
           (C:?225682)
           ==> (literal:form->bool) (q:form)
           ==> (!(c:?225681).
                    (c:?225681) IN (basm:?225681->bool) \/
                    (c:?225681) IN (casm:?225681->bool)
                    ==> (P:form->(?225681->bool)->?225682->(?225681->bool)->?225682->?225681->bool)
                        (q:form)
                        (basm:?225681->bool)
                        (B:?225682)
                        (casm:?225681->bool)
                        (C:?225682)
                        (c:?225681))) [2] by MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/linear.ml:241:4:NEGATE_LITERAL:0";
  NEGATE_NEGATE];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_UNION]),2;
|miz}));;

let SYMMETRY_LEMMA_2 = Miz3_inline.prove
  (`(!p q basm B casm C main aasm A.
        literal q
        ==> (P p q basm B casm C main aasm A =
             P p (~~q) casm C basm B main aasm A)) /\
    (!p q basm B casm C main aasm A.
        ~~p IN B ==> literal q ==> P p q basm B casm C main aasm A)
    ==> !p q basm B casm C main aasm A.
            ~~p IN B \/ ~~p IN C ==> literal q
            ==> P p q basm B casm C main aasm A`,
  ("@binding:Logic/linear.ml:260:4:SYMMETRY_LEMMA_2:0", {miz|parameter P be form->form->?225862->(form->bool)->?225862->(form->bool)->?225860->?225859->?225858->bool;
(forall p q basm B casm C main aasm A.
     literal q
     ==> (P p q basm B casm C main aasm A <=>
          P p (~~ q) casm C basm B main aasm A)) /\
(forall p q basm B casm C main aasm A.
     ~~ p IN B ==> literal q ==> P p q basm B casm C main aasm A)
==> (forall p q basm B casm C main aasm A.
         ~~ p IN B \/ ~~ p IN C
         ==> literal q
         ==> P p q basm B casm C main aasm A) by MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/linear.ml:241:4:NEGATE_LITERAL:0";
  NEGATE_NEGATE];
|miz}));;

let LINEARIZATION = Miz3_inline.prove
 (`!asm cl. ppresproof asm cl
            ==> !c. c IN asm
                    ==> ?cl' lis. lpresproof asm (CONS cl' lis) /\
                                  cl' SUBSET cl /\
                                  (LAST (CONS cl' lis) = c)`,
  ("@binding:Logic/linear.ml:272:4:LINEARIZATION:0", {miz|!asm cl.
    ppresproof asm cl
    ==> (!c.
             c IN asm
             ==> (?cl' lis.
                      lpresproof asm (CONS cl' lis) /\
                      cl' SUBSET cl /\
                      LAST (CONS cl' lis) = c)) [1]
proof
  !cl.
      clause cl
      ==> (!c'. c' IN {cl} ==> clause c') /\
          clause cl /\
          (!c'.
               c' IN {cl}
               ==> (?cl' lis.
                        lpresproof {cl} (CONS cl' lis) /\
                        cl' SUBSET cl /\
                        LAST (CONS cl' lis) = c')) /\
          (!c' lis p asm'.
               clause c' /\
               lpresproof asm' (CONS c' lis) /\
               p IN c' /\
               ~~ p IN cl
               ==> (?c'' lis'.
                        suffix (CONS c' lis) (CONS c'' lis') /\
                        lpresproof ({cl} UNION asm') (CONS c'' lis') /\
                        c'' SUBSET resolve p c' cl)) [2]
  proof
    let cl be form->bool;
    clause cl
    ==> (!c'. c' IN {cl} ==> clause c') /\
    clause cl /\
    (!c'.
    c' IN {cl}
    ==> (?cl' lis.
            lpresproof {cl} (CONS cl' lis) /\
            cl' SUBSET cl /\
            LAST (CONS cl' lis) = c')) /\
    (!c' lis p asm'.
    clause c' /\ lpresproof asm' (CONS c' lis) /\ p IN c' /\ ~~ p IN cl
    ==> (?c'' lis'.
            suffix (CONS c' lis) (CONS c'' lis') /\
            lpresproof ({cl} UNION asm') (CONS c'' lis') /\
            c'' SUBSET resolve p c' cl)) [3]
    proof
      assume clause cl [4];
      !c'.
          c' = cl
          ==> (?cl' lis.
                   lpresproof {cl} (CONS cl' lis) /\
                   cl' SUBSET cl /\
                   LAST (CONS cl' lis) = cl) [5]
      proof
        let c' be form->bool;
        (lpresproof {cl} [cl]) [6]
          by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [lpresproof_RULES; IN_INSERT; NOT_IN_EMPTY]),4;
        lpresproof {cl} [cl] /\ cl SUBSET cl /\ LAST [cl] = cl [7]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LAST; SUBSET_REFL]),4,6;
        ?cl' lis.
            lpresproof {cl} (CONS cl' lis) /\
            cl' SUBSET cl /\
            LAST (CONS cl' lis) = cl [8] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "cl:form->bool"; parse_term "[]:(form->bool)list"]),4,7;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (K ALL_TAC)),4,8;
      !lis hyp p c.
          clause c /\
          lpresproof hyp (CONS c lis) /\
          p IN c /\
          ~~ p IN cl
          ==> (?c'' lis'.
                   suffix (CONS c lis) (CONS c'' lis') /\
                   lpresproof ({cl} UNION hyp) (CONS c'' lis') /\
                   c'' SUBSET resolve p c cl) [9]
      proof
        let lis be (form->bool)list;
        let hyp be (form->bool)->bool;
        let p be form;
        let c be form->bool;
        ~~ p IN cl
        ==> p IN c
        ==> lpresproof hyp (CONS c lis)
        ==> clause c
        ==> (?c'' lis'.
                 suffix (CONS c lis) (CONS c'' lis') /\
                 lpresproof ({cl} UNION hyp) (CONS c'' lis') /\
                 c'' SUBSET resolve p c cl) [10]
        proof
          assume ~~ p IN cl [11];
          assume p IN c [12];
          assume lpresproof hyp (CONS c lis) [13];
          assume clause c [14];
          lpresproof ({cl} UNION hyp) (CONS c lis) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_UNION; SUBSET; LPRESPROOF_MONO]),4,14,13,12,11;
          lpresproof ({cl} UNION hyp) (CONS c lis) /\
          (cl IN {cl} UNION hyp \/ MEM cl lis) /\
          p IN c /\
          ~~ p IN cl [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_UNION; IN_INSERT]),4,14,13,12,11,15;
          lpresproof ({cl} UNION hyp)
          (CONS (resolve p c cl) (CONS c lis)) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL lpresproof_RULES))),4,14,13,12,11,16;
          suffix (CONS c lis) (CONS (resolve p c cl) (CONS c lis)) /\
          lpresproof ({cl} UNION hyp)
          (CONS (resolve p c cl) (CONS c lis)) /\
          resolve p c cl SUBSET resolve p c cl [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET_REFL; suffix; SUFFIX_REFL]),4,14,13,12,11,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "resolve p c cl"; parse_term "CONS (c:form->bool) lis"]),4,14,13,12,11,18;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,10;
      !c' lis p asm'.
          clause c' /\
          lpresproof asm' (CONS c' lis) /\
          p IN c' /\
          ~~ p IN cl
          ==> (?c'' lis'.
                   suffix (CONS c' lis) (CONS c'' lis') /\
                   lpresproof ({cl} UNION asm') (CONS c'' lis') /\
                   c'' SUBSET resolve p c' cl) [19] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "c:form->bool";
  parse_term "lis:(form->bool)list";
  parse_term "p:form";
  parse_term "hyp:(form->bool)->bool"]),4,9;
      (!c'.
           c' = cl
           ==> (?cl' lis.
                    lpresproof {cl} (CONS cl' lis) /\
                    cl' SUBSET cl /\
                    LAST (CONS cl' lis) = cl)) /\
      (!c' lis p asm'.
           clause c' /\
           lpresproof asm' (CONS c' lis) /\
           p IN c' /\
           ~~ p IN cl
           ==> (?c'' lis'.
                    suffix (CONS c' lis) (CONS c'' lis') /\
                    lpresproof ({cl} UNION asm') (CONS c'' lis') /\
                    c'' SUBSET resolve p c' cl)) [20]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,5,19;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [IN_INSERT; NOT_IN_EMPTY]),4,20;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !c.
      clause c
      ==> (!c'. c' IN {c} ==> clause c') /\
          clause c /\
          (!c'.
               c' IN {c}
               ==> (?cl' lis.
                        lpresproof {c} (CONS cl' lis) /\
                        cl' SUBSET c /\
                        LAST (CONS cl' lis) = c')) /\
          (!c' lis p asm'.
               clause c' /\
               lpresproof asm' (CONS c' lis) /\
               p IN c' /\
               ~~ p IN c
               ==> (?c'' lis'.
                        suffix (CONS c' lis) (CONS c'' lis') /\
                        lpresproof ({c} UNION asm') (CONS c'' lis') /\
                        c'' SUBSET resolve p c' c)) [21]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "cl:form->bool")),2;
  !basm casm q B C.
      ((!c. c IN basm ==> clause c) /\
       clause B /\
       (!c.
            c IN basm
            ==> (?cl' lis.
                     lpresproof basm (CONS cl' lis) /\
                     cl' SUBSET B /\
                     LAST (CONS cl' lis) = c)) /\
       (!c lis p asm'.
            clause c /\
            lpresproof asm' (CONS c lis) /\
            p IN c /\
            ~~ p IN B
            ==> (?c' lis'.
                     suffix (CONS c lis) (CONS c' lis') /\
                     lpresproof (basm UNION asm') (CONS c' lis') /\
                     c' SUBSET resolve p c B))) /\
      ((!c. c IN casm ==> clause c) /\
       clause C /\
       (!c.
            c IN casm
            ==> (?cl' lis.
                     lpresproof casm (CONS cl' lis) /\
                     cl' SUBSET C /\
                     LAST (CONS cl' lis) = c)) /\
       (!c lis p asm'.
            clause c /\
            lpresproof asm' (CONS c lis) /\
            p IN c /\
            ~~ p IN C
            ==> (?c' lis'.
                     suffix (CONS c lis) (CONS c' lis') /\
                     lpresproof (casm UNION asm') (CONS c' lis') /\
                     c' SUBSET resolve p c C))) /\
      q IN B /\
      ~~ q IN C
      ==> (!c. c IN basm UNION casm ==> clause c) /\
          clause (resolve q B C) /\
          (!c.
               c IN basm UNION casm
               ==> (?cl' lis.
                        lpresproof (basm UNION casm) (CONS cl' lis) /\
                        cl' SUBSET resolve q B C /\
                        LAST (CONS cl' lis) = c)) /\
          (!c lis p' asm'.
               clause c /\
               lpresproof asm' (CONS c lis) /\
               p' IN c /\
               ~~ p' IN resolve q B C
               ==> (?c' lis'.
                        suffix (CONS c lis) (CONS c' lis') /\
                        lpresproof ((basm UNION casm) UNION asm')
                        (CONS c' lis') /\
                        c' SUBSET resolve p' c (resolve q B C))) [22]
  proof
    let basm casm be (form->bool)->bool;
    let q be form;
    let B C be form->bool;
    ~~ q IN C
    ==> q IN B
    ==> (!c lis p asm'.
    clause c /\ lpresproof asm' (CONS c lis) /\ p IN c /\ ~~ p IN C
    ==> (?c' lis'.
            suffix (CONS c lis) (CONS c' lis') /\
            lpresproof (casm UNION asm') (CONS c' lis') /\
            c' SUBSET resolve p c C))
    ==> (!c.
    c IN casm
    ==> (?cl' lis.
            lpresproof casm (CONS cl' lis) /\
            cl' SUBSET C /\
            LAST (CONS cl' lis) = c))
    ==> clause C
    ==> (!c. c IN casm ==> clause c)
    ==> (!c lis p asm'.
    clause c /\ lpresproof asm' (CONS c lis) /\ p IN c /\ ~~ p IN B
    ==> (?c' lis'.
            suffix (CONS c lis) (CONS c' lis') /\
            lpresproof (basm UNION asm') (CONS c' lis') /\
            c' SUBSET resolve p c B))
    ==> (!c.
    c IN basm
    ==> (?cl' lis.
            lpresproof basm (CONS cl' lis) /\
            cl' SUBSET B /\
            LAST (CONS cl' lis) = c))
    ==> clause B
    ==> (!c. c IN basm ==> clause c)
    ==> (!c. c IN basm UNION casm ==> clause c) /\
    clause (resolve q B C) /\
    (!c.
    c IN basm UNION casm
    ==> (?cl' lis.
            lpresproof (basm UNION casm) (CONS cl' lis) /\
            cl' SUBSET resolve q B C /\
            LAST (CONS cl' lis) = c)) /\
    (!c lis p' asm'.
    clause c /\
    lpresproof asm' (CONS c lis) /\
    p' IN c /\
    ~~ p' IN resolve q B C
    ==> (?c' lis'.
            suffix (CONS c lis) (CONS c' lis') /\
            lpresproof ((basm UNION casm) UNION asm') (CONS c' lis') /\
            c' SUBSET resolve p' c (resolve q B C))) [23]
    proof
      assume ~~ q IN C [24];
      assume q IN B [25];
      assume !c lis p asm'.
                 clause c /\
                 lpresproof asm' (CONS c lis) /\
                 p IN c /\
                 ~~ p IN C
                 ==> (?c' lis'.
                          suffix (CONS c lis) (CONS c' lis') /\
                          lpresproof (casm UNION asm') (CONS c' lis') /\
                          c' SUBSET resolve p c C) [26];
      assume !c.
                 c IN casm
                 ==> (?cl' lis.
                          lpresproof casm (CONS cl' lis) /\
                          cl' SUBSET C /\
                          LAST (CONS cl' lis) = c) [27];
      assume clause C [28];
      assume !c. c IN casm ==> clause c [29];
      assume !c lis p asm'.
                 clause c /\
                 lpresproof asm' (CONS c lis) /\
                 p IN c /\
                 ~~ p IN B
                 ==> (?c' lis'.
                          suffix (CONS c lis) (CONS c' lis') /\
                          lpresproof (basm UNION asm') (CONS c' lis') /\
                          c' SUBSET resolve p c B) [30];
      assume !c.
                 c IN basm
                 ==> (?cl' lis.
                          lpresproof basm (CONS cl' lis) /\
                          cl' SUBSET B /\
                          LAST (CONS cl' lis) = c) [31];
      assume clause B [32];
      assume !c. c IN basm ==> clause c [33];
      !c. c IN basm UNION casm ==> clause c [34]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_UNION]),33,32,31,30,29,28,27,26,25,24;
      literal q [35]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),33,32,31,30,29,28,27,26,25,24;
      !q basm B casm C c.
          literal q
          ==> (?cl' lis.
                   lpresproof (basm UNION casm) (CONS cl' lis) /\
                   cl' SUBSET resolve q B C /\
                   LAST (CONS cl' lis) = c) =
              (?cl' lis.
                   lpresproof (casm UNION basm) (CONS cl' lis) /\
                   cl' SUBSET resolve (~~ q) C B /\
                   LAST (CONS cl' lis) = c) [36]
        from SIMP_TAC [resolve; NEGATE_NEGATE; UNION_ACI];
      !q basm B casm C.
          literal q
          ==> (~~ q IN C /\
               q IN B /\
               (!c lis p asm'.
                    clause c /\
                    lpresproof asm' (CONS c lis) /\
                    p IN c /\
                    ~~ p IN C
                    ==> (?c' lis'.
                             suffix (CONS c lis) (CONS c' lis') /\
                             lpresproof (casm UNION asm')
                             (CONS c' lis') /\
                             c' SUBSET resolve p c C)) /\
               (!c.
                    c IN casm
                    ==> (?cl' lis.
                             lpresproof casm (CONS cl' lis) /\
                             cl' SUBSET C /\
                             LAST (CONS cl' lis) = c)) /\
               clause C /\
               (!c. c IN casm ==> clause c) /\
               (!c lis p asm'.
                    clause c /\
                    lpresproof asm' (CONS c lis) /\
                    p IN c /\
                    ~~ p IN B
                    ==> (?c' lis'.
                             suffix (CONS c lis) (CONS c' lis') /\
                             lpresproof (basm UNION asm')
                             (CONS c' lis') /\
                             c' SUBSET resolve p c B)) /\
               (!c.
                    c IN basm
                    ==> (?cl' lis.
                             lpresproof basm (CONS cl' lis) /\
                             cl' SUBSET B /\
                             LAST (CONS cl' lis) = c)) /\
               clause B /\
               (!c. c IN basm ==> clause c)) =
              (~~ (~~ q) IN B /\
               ~~ q IN C /\
               (!c lis p asm'.
                    clause c /\
                    lpresproof asm' (CONS c lis) /\
                    p IN c /\
                    ~~ p IN B
                    ==> (?c' lis'.
                             suffix (CONS c lis) (CONS c' lis') /\
                             lpresproof (basm UNION asm')
                             (CONS c' lis') /\
                             c' SUBSET resolve p c B)) /\
               (!c.
                    c IN basm
                    ==> (?cl' lis.
                             lpresproof basm (CONS cl' lis) /\
                             cl' SUBSET B /\
                             LAST (CONS cl' lis) = c)) /\
               clause B /\
               (!c. c IN basm ==> clause c) /\
               (!c lis p asm'.
                    clause c /\
                    lpresproof asm' (CONS c lis) /\
                    p IN c /\
                    ~~ p IN C
                    ==> (?c' lis'.
                             suffix (CONS c lis) (CONS c' lis') /\
                             lpresproof (casm UNION asm')
                             (CONS c' lis') /\
                             c' SUBSET resolve p c C)) /\
               (!c.
                    c IN casm
                    ==> (?cl' lis.
                             lpresproof casm (CONS cl' lis) /\
                             cl' SUBSET C /\
                             LAST (CONS cl' lis) = c)) /\
               clause C /\
               (!c. c IN casm ==> clause c)) [37]
        from SIMP_TAC [CONJ_ACI; NEGATE_NEGATE];
      !basm casm q B C.
          ~~ q IN C /\
          q IN B /\
          (!c lis p asm'.
               clause c /\
               lpresproof asm' (CONS c lis) /\
               p IN c /\
               ~~ p IN C
               ==> (?c' lis'.
                        suffix (CONS c lis) (CONS c' lis') /\
                        lpresproof (casm UNION asm') (CONS c' lis') /\
                        c' SUBSET resolve p c C)) /\
          (!c.
               c IN casm
               ==> (?cl' lis.
                        lpresproof casm (CONS cl' lis) /\
                        cl' SUBSET C /\
                        LAST (CONS cl' lis) = c)) /\
          clause C /\
          (!c. c IN casm ==> clause c) /\
          (!c lis p asm'.
               clause c /\
               lpresproof asm' (CONS c lis) /\
               p IN c /\
               ~~ p IN B
               ==> (?c' lis'.
                        suffix (CONS c lis) (CONS c' lis') /\
                        lpresproof (basm UNION asm') (CONS c' lis') /\
                        c' SUBSET resolve p c B)) /\
          (!c.
               c IN basm
               ==> (?cl' lis.
                        lpresproof basm (CONS cl' lis) /\
                        cl' SUBSET B /\
                        LAST (CONS cl' lis) = c)) /\
          clause B /\
          (!c. c IN basm ==> clause c)
          ==> literal q
          ==> (!c.
                   c IN basm
                   ==> (?cl' lis.
                            lpresproof (basm UNION casm) (CONS cl' lis) /\
                            cl' SUBSET resolve q B C /\
                            LAST (CONS cl' lis) = c)) [38]
      proof
        let basm casm be (form->bool)->bool;
        let q be form;
        let B C be form->bool;
        (!c. c IN basm ==> clause c)
        ==> clause B
        ==> (!c.
                 c IN basm
                 ==> (?cl' lis.
                          lpresproof basm (CONS cl' lis) /\
                          cl' SUBSET B /\
                          LAST (CONS cl' lis) = c))
        ==> (!c lis p asm'.
                 clause c /\
                 lpresproof asm' (CONS c lis) /\
                 p IN c /\
                 ~~ p IN B
                 ==> (?c' lis'.
                          suffix (CONS c lis) (CONS c' lis') /\
                          lpresproof (basm UNION asm') (CONS c' lis') /\
                          c' SUBSET resolve p c B))
        ==> (!c. c IN casm ==> clause c)
        ==> clause C
        ==> (!c.
                 c IN casm
                 ==> (?cl' lis.
                          lpresproof casm (CONS cl' lis) /\
                          cl' SUBSET C /\
                          LAST (CONS cl' lis) = c))
        ==> (!c lis p asm'.
                 clause c /\
                 lpresproof asm' (CONS c lis) /\
                 p IN c /\
                 ~~ p IN C
                 ==> (?c' lis'.
                          suffix (CONS c lis) (CONS c' lis') /\
                          lpresproof (casm UNION asm') (CONS c' lis') /\
                          c' SUBSET resolve p c C))
        ==> q IN B
        ==> ~~ q IN C
        ==> literal q
        ==> (!c.
                 c IN basm
                 ==> (?cl' lis.
                          lpresproof (basm UNION casm) (CONS cl' lis) /\
                          cl' SUBSET resolve q B C /\
                          LAST (CONS cl' lis) = c)) [39]
        proof
          assume !c. c IN basm ==> clause c [40];
          assume clause B [41];
          assume !c.
                     c IN basm
                     ==> (?cl' lis.
                              lpresproof basm (CONS cl' lis) /\
                              cl' SUBSET B /\
                              LAST (CONS cl' lis) = c) [42];
          assume !c lis p asm'.
                     clause c /\
                     lpresproof asm' (CONS c lis) /\
                     p IN c /\
                     ~~ p IN B
                     ==> (?c' lis'.
                              suffix (CONS c lis) (CONS c' lis') /\
                              lpresproof (basm UNION asm')
                              (CONS c' lis') /\
                              c' SUBSET resolve p c B) [43];
          assume !c. c IN casm ==> clause c [44];
          assume clause C [45];
          assume !c.
                     c IN casm
                     ==> (?cl' lis.
                              lpresproof casm (CONS cl' lis) /\
                              cl' SUBSET C /\
                              LAST (CONS cl' lis) = c) [46];
          assume !c lis p asm'.
                     clause c /\
                     lpresproof asm' (CONS c lis) /\
                     p IN c /\
                     ~~ p IN C
                     ==> (?c' lis'.
                              suffix (CONS c lis) (CONS c' lis') /\
                              lpresproof (casm UNION asm')
                              (CONS c' lis') /\
                              c' SUBSET resolve p c C) [47];
          assume q IN B [48];
          assume ~~ q IN C [49];
          literal q
          ==> (!c.
                   c IN basm
                   ==> (?cl' lis.
                            lpresproof (basm UNION casm) (CONS cl' lis) /\
                            cl' SUBSET resolve q B C /\
                            LAST (CONS cl' lis) = c)) [50]
          proof
            assume literal q [51];
            !c.
                c IN basm
                ==> (?cl' lis.
                         lpresproof (basm UNION casm) (CONS cl' lis) /\
                         cl' SUBSET resolve q B C /\
                         LAST (CONS cl' lis) = c) [52]
            proof
              let c be form->bool;
              c IN basm
              ==> (?cl' lis.
                       lpresproof (basm UNION casm) (CONS cl' lis) /\
                       cl' SUBSET resolve q B C /\
                       LAST (CONS cl' lis) = c) [53]
              proof
                assume c IN basm [54];
                !B1 main.
                    lpresproof basm (CONS B1 main) /\
                    B1 SUBSET B /\
                    LAST (CONS B1 main) = c
                    ==> (?cl' lis.
                             lpresproof (basm UNION casm)
                             (CONS cl' lis) /\
                             cl' SUBSET resolve q B C /\
                             LAST (CONS cl' lis) = c) [55]
                proof
                  let B1 be form->bool;
                  let main be (form->bool)list;
                  LAST (CONS B1 main) = c
                  ==> B1 SUBSET B
                  ==> lpresproof basm (CONS B1 main)
                  ==> (?cl' lis.
                           lpresproof (basm UNION casm) (CONS cl' lis) /\
                           cl' SUBSET resolve q B C /\
                           LAST (CONS cl' lis) = c) [56]
                  proof
                    assume LAST (CONS B1 main) = c [57];
                    assume B1 SUBSET B [58];
                    assume lpresproof basm (CONS B1 main) [59];
                    q IN B1
                    ==> (?cl' lis.
                             lpresproof (basm UNION casm)
                             (CONS cl' lis) /\
                             cl' SUBSET resolve q B C /\
                             LAST (CONS cl' lis) = c) [60]
                    proof
                      assume q IN B1 [61];
                      clause B1 [62]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CLAUSE_SUBSET]),49,48,46,45,44,43,41,40,51,54,59,58,57,61;
                      !D.
                          (?lis'.
                               suffix (CONS B1 main) (CONS D lis') /\
                               lpresproof (casm UNION basm)
                               (CONS D lis') /\
                               D SUBSET resolve q B1 C)
                          ==> (?lis.
                                   lpresproof (basm UNION casm)
                                   (CONS D lis) /\
                                   D SUBSET resolve q B C /\
                                   LAST (CONS D lis) = c) [63]
                      proof
                        let D be form->bool;
                        !final.
                            suffix (CONS B1 main) (CONS D final) /\
                            lpresproof (casm UNION basm) (CONS D final) /\
                            D SUBSET resolve q B1 C
                            ==> lpresproof (basm UNION casm)
                                (CONS D final) /\
                                D SUBSET resolve q B C /\
                                LAST (CONS D final) = c [64]
                        proof
                          let final be (form->bool)list;
                          D SUBSET resolve q B1 C
                          ==> lpresproof (casm UNION basm)
                              (CONS D final)
                          ==> suffix (CONS B1 main) (CONS D final)
                          ==> lpresproof (basm UNION casm)
                              (CONS D final) /\
                              D SUBSET resolve q B C /\
                              LAST (CONS D final) = c [65]
                          proof
                            assume D SUBSET resolve q B1 C [66];
                            assume lpresproof (casm UNION basm)
                                   (CONS D final) [67];
                            assume suffix (CONS B1 main) (CONS D final) [68];
                            lpresproof (basm UNION casm) (CONS D final) [69]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [UNION_COMM]),49,48,46,45,44,43,41,40,51,54,59,58,57,61,68,67,66,67;
                            D SUBSET resolve q B C [70] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/linear.ml:20:4:RESOLVE_MONO:0";
  SUBSET_TRANS;
  SUBSET_REFL]),49,48,46,45,44,43,41,40,51,54,59,58,57,61,68,67,66;
                            LAST (CONS D final) = c [71]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUFFIX_BUTLAST; NOT_CONS_NIL]),49,48,46,45,44,43,41,40,51,54,59,58,57,61,68,67,66;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),49,48,46,45,44,43,41,40,51,54,59,58,57,61,68,67,66,69,70,71;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),49,48,46,45,44,43,41,40,51,54,59,58,57,61,65;
                        !lis'.
                            suffix (CONS B1 main) (CONS D lis') /\
                            lpresproof (casm UNION basm) (CONS D lis') /\
                            D SUBSET resolve q B1 C
                            ==> lpresproof (basm UNION casm)
                                (CONS D lis') /\
                                D SUBSET resolve q B C /\
                                LAST (CONS D lis') = c [72]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "final:(form->bool)list")),49,48,46,45,44,43,41,40,51,54,59,58,57,61,64;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),49,48,46,45,44,43,41,40,51,54,59,58,57,61,72;
                      !c'.
                          (?lis'.
                               suffix (CONS B1 main) (CONS c' lis') /\
                               lpresproof (casm UNION basm)
                               (CONS c' lis') /\
                               c' SUBSET resolve q B1 C)
                          ==> (?lis.
                                   lpresproof (basm UNION casm)
                                   (CONS c' lis) /\
                                   c' SUBSET resolve q B C /\
                                   LAST (CONS c' lis) = c) [73]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "D:form->bool")),49,48,46,45,44,43,41,40,51,54,59,58,57,61,63;
                      (?c' lis'.
                           suffix (CONS B1 main) (CONS c' lis') /\
                           lpresproof (casm UNION basm) (CONS c' lis') /\
                           c' SUBSET resolve q B1 C)
                      ==> (?cl' lis.
                               lpresproof (basm UNION casm)
                               (CONS cl' lis) /\
                               cl' SUBSET resolve q B C /\
                               LAST (CONS cl' lis) = c) [74]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),49,48,46,45,44,43,41,40,51,54,59,58,57,61,73;
                      (clause B1
                       ==> (?c' lis'.
                                suffix (CONS B1 main) (CONS c' lis') /\
                                lpresproof (casm UNION basm)
                                (CONS c' lis') /\
                                c' SUBSET resolve q B1 C))
                      ==> (?cl' lis.
                               lpresproof (basm UNION casm)
                               (CONS cl' lis) /\
                               cl' SUBSET resolve q B C /\
                               LAST (CONS cl' lis) = c) [75]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),49,48,46,45,44,43,41,40,51,54,59,58,57,61,62,74;
                      (clause B1 /\
                       lpresproof basm (CONS B1 main) /\
                       q IN B1 /\
                       ~~ q IN C
                       ==> (?c' lis'.
                                suffix (CONS B1 main) (CONS c' lis') /\
                                lpresproof (casm UNION basm)
                                (CONS c' lis') /\
                                c' SUBSET resolve q B1 C))
                      ==> (?cl' lis.
                               lpresproof (basm UNION casm)
                               (CONS cl' lis) /\
                               cl' SUBSET resolve q B C /\
                               LAST (CONS cl' lis) = c) [76]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),49,48,46,45,44,43,41,40,51,54,59,58,57,61,75;
                      (!c lis p asm'.
                           clause c /\
                           lpresproof asm' (CONS c lis) /\
                           p IN c /\
                           ~~ p IN C
                           ==> (?c' lis'.
                                    suffix (CONS c lis) (CONS c' lis') /\
                                    lpresproof (casm UNION asm')
                                    (CONS c' lis') /\
                                    c' SUBSET resolve p c C))
                      ==> (?cl' lis.
                               lpresproof (basm UNION casm)
                               (CONS cl' lis) /\
                               cl' SUBSET resolve q B C /\
                               LAST (CONS cl' lis) = c) [77]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "B1:form->bool";
        parse_term "main:(form->bool)list";
        parse_term "q:form";
        parse_term "basm:(form->bool)->bool"]))),49,48,46,45,44,43,41,40,51,54,59,58,57,61,76;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!c lis p asm'.\n           clause c /\\ lpresproof asm' (CONS c lis) /\\ p IN c /\\ ~~ p IN C\n           ==> (?c' lis'.\n                    suffix (CONS c lis) (CONS c' lis') /\\\n                    lpresproof (casm UNION asm') (CONS c' lis') /\\\n                    c' SUBSET resolve p c C)")),49,48,47,46,45,44,43,41,40,51,54,59,58,57,61,77;
                    ~(q IN B1)
                    ==> (?cl' lis.
                             lpresproof (basm UNION casm)
                             (CONS cl' lis) /\
                             cl' SUBSET resolve q B C /\
                             LAST (CONS cl' lis) = c) [78]
                    proof
                      assume ~(q IN B1) [79];
                      lpresproof (basm UNION casm) (CONS B1 main) [80]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LPRESPROOF_MONO; IN_UNION; SUBSET]),49,48,47,46,45,44,43,41,40,51,54,59,58,57,79;
                      ~(q IN B1)
                      ==> (!x. x IN B1 ==> x IN B)
                      ==> (!x.
                               x IN B1
                               ==> x IN B /\ ~(x = q) \/
                                   x IN C /\ ~(x = ~~ q)) [81]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),49,48,47,46,45,44,43,41,40,51,54,59,57;
                      ~(q IN B1)
                      ==> B1 SUBSET B
                      ==> B1 SUBSET resolve q B C [82]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; SUBSET; IN_UNION; IN_DELETE]),49,48,47,46,45,44,43,41,40,51,54,59,57,81;
                      B1 SUBSET B ==> B1 SUBSET resolve q B C [83]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(q:form IN B1)")),49,48,47,46,45,44,43,41,40,51,54,59,57,79,82;
                      B1 SUBSET resolve q B C [84]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "B1:(form->bool) SUBSET B")),49,48,47,46,45,44,43,41,40,51,54,59,58,57,79,83;
                      lpresproof (basm UNION casm) (CONS B1 main) /\
                      B1 SUBSET resolve q B C [85]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),49,48,47,46,45,44,43,41,40,51,54,59,58,57,79,80,84;
                      lpresproof (basm UNION casm) (CONS B1 main) /\
                      B1 SUBSET resolve q B C /\
                      LAST (CONS B1 main) = c [86]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),49,48,47,46,45,44,43,41,40,51,54,59,58,57,79,85;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "B1:form->bool"; parse_term "main:(form->bool)list"]),49,48,47,46,45,44,43,41,40,51,54,59,58,57,79,86;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q:form IN B1")),49,48,47,46,45,44,43,41,40,51,54,59,58,57,60,78;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),49,48,47,46,45,44,43,41,40,51,54,56;
                !cl' lis.
                    lpresproof basm (CONS cl' lis) /\
                    cl' SUBSET B /\
                    LAST (CONS cl' lis) = c
                    ==> (?cl' lis.
                             lpresproof (basm UNION casm)
                             (CONS cl' lis) /\
                             cl' SUBSET resolve q B C /\
                             LAST (CONS cl' lis) = c) [87]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "B1:form->bool"; parse_term "main:(form->bool)list"]),49,48,47,46,45,44,43,41,40,51,54,55;
                (?cl' lis.
                     lpresproof basm (CONS cl' lis) /\
                     cl' SUBSET B /\
                     LAST (CONS cl' lis) = c)
                ==> (?cl' lis.
                         lpresproof (basm UNION casm) (CONS cl' lis) /\
                         cl' SUBSET resolve q B C /\
                         LAST (CONS cl' lis) = c) [88]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),49,48,47,46,45,44,43,41,40,51,54,87;
                (c IN basm
                 ==> (?cl' lis.
                          lpresproof basm (CONS cl' lis) /\
                          cl' SUBSET B /\
                          LAST (CONS cl' lis) = c))
                ==> (?cl' lis.
                         lpresproof (basm UNION casm) (CONS cl' lis) /\
                         cl' SUBSET resolve q B C /\
                         LAST (CONS cl' lis) = c) [89]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),49,48,47,46,45,44,43,41,40,51,54,88;
                (!c.
                     c IN basm
                     ==> (?cl' lis.
                              lpresproof basm (CONS cl' lis) /\
                              cl' SUBSET B /\
                              LAST (CONS cl' lis) = c))
                ==> (?cl' lis.
                         lpresproof (basm UNION casm) (CONS cl' lis) /\
                         cl' SUBSET resolve q B C /\
                         LAST (CONS cl' lis) = c) [90]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "c:form->bool")))),49,48,47,46,45,44,43,41,40,51,54,89;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!c. c IN basm\n           ==> (?cl' lis.\n                    lpresproof basm (CONS cl' lis) /\\\n                    cl' SUBSET B /\\\n                    (LAST (CONS cl' lis) = c))")),49,48,47,46,45,44,43,42,41,40,51,54,90;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),49,48,47,46,45,44,43,42,41,40,51,53;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "c:form->bool")),49,48,47,46,45,44,43,42,41,40,51,52;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),49,48,47,46,45,44,43,42,41,40,50;
      qed
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),39;
      !q basm B casm C.
          ~~ q IN C /\
          q IN B /\
          (!c lis p asm'.
               clause c /\
               lpresproof asm' (CONS c lis) /\
               p IN c /\
               ~~ p IN C
               ==> (?c' lis'.
                        suffix (CONS c lis) (CONS c' lis') /\
                        lpresproof (casm UNION asm') (CONS c' lis') /\
                        c' SUBSET resolve p c C)) /\
          (!c.
               c IN casm
               ==> (?cl' lis.
                        lpresproof casm (CONS cl' lis) /\
                        cl' SUBSET C /\
                        LAST (CONS cl' lis) = c)) /\
          clause C /\
          (!c. c IN casm ==> clause c) /\
          (!c lis p asm'.
               clause c /\
               lpresproof asm' (CONS c lis) /\
               p IN c /\
               ~~ p IN B
               ==> (?c' lis'.
                        suffix (CONS c lis) (CONS c' lis') /\
                        lpresproof (basm UNION asm') (CONS c' lis') /\
                        c' SUBSET resolve p c B)) /\
          (!c.
               c IN basm
               ==> (?cl' lis.
                        lpresproof basm (CONS cl' lis) /\
                        cl' SUBSET B /\
                        LAST (CONS cl' lis) = c)) /\
          clause B /\
          (!c. c IN basm ==> clause c)
          ==> literal q
          ==> (!c.
                   c IN basm
                   ==> (?cl' lis.
                            lpresproof (basm UNION casm) (CONS cl' lis) /\
                            cl' SUBSET resolve q B C /\
                            LAST (CONS cl' lis) = c)) [91]
        by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),38;
      (!q basm B casm C c.
           literal q
           ==> (?cl' lis.
                    lpresproof (basm UNION casm) (CONS cl' lis) /\
                    cl' SUBSET resolve q B C /\
                    LAST (CONS cl' lis) = c) =
               (?cl' lis.
                    lpresproof (casm UNION basm) (CONS cl' lis) /\
                    cl' SUBSET resolve (~~ q) C B /\
                    LAST (CONS cl' lis) = c)) /\
      (!q basm B casm C.
           literal q
           ==> (~~ q IN C /\
                q IN B /\
                (!c lis p asm'.
                     clause c /\
                     lpresproof asm' (CONS c lis) /\
                     p IN c /\
                     ~~ p IN C
                     ==> (?c' lis'.
                              suffix (CONS c lis) (CONS c' lis') /\
                              lpresproof (casm UNION asm')
                              (CONS c' lis') /\
                              c' SUBSET resolve p c C)) /\
                (!c.
                     c IN casm
                     ==> (?cl' lis.
                              lpresproof casm (CONS cl' lis) /\
                              cl' SUBSET C /\
                              LAST (CONS cl' lis) = c)) /\
                clause C /\
                (!c. c IN casm ==> clause c) /\
                (!c lis p asm'.
                     clause c /\
                     lpresproof asm' (CONS c lis) /\
                     p IN c /\
                     ~~ p IN B
                     ==> (?c' lis'.
                              suffix (CONS c lis) (CONS c' lis') /\
                              lpresproof (basm UNION asm')
                              (CONS c' lis') /\
                              c' SUBSET resolve p c B)) /\
                (!c.
                     c IN basm
                     ==> (?cl' lis.
                              lpresproof basm (CONS cl' lis) /\
                              cl' SUBSET B /\
                              LAST (CONS cl' lis) = c)) /\
                clause B /\
                (!c. c IN basm ==> clause c)) =
               (~~ (~~ q) IN B /\
                ~~ q IN C /\
                (!c lis p asm'.
                     clause c /\
                     lpresproof asm' (CONS c lis) /\
                     p IN c /\
                     ~~ p IN B
                     ==> (?c' lis'.
                              suffix (CONS c lis) (CONS c' lis') /\
                              lpresproof (basm UNION asm')
                              (CONS c' lis') /\
                              c' SUBSET resolve p c B)) /\
                (!c.
                     c IN basm
                     ==> (?cl' lis.
                              lpresproof basm (CONS cl' lis) /\
                              cl' SUBSET B /\
                              LAST (CONS cl' lis) = c)) /\
                clause B /\
                (!c. c IN basm ==> clause c) /\
                (!c lis p asm'.
                     clause c /\
                     lpresproof asm' (CONS c lis) /\
                     p IN c /\
                     ~~ p IN C
                     ==> (?c' lis'.
                              suffix (CONS c lis) (CONS c' lis') /\
                              lpresproof (casm UNION asm')
                              (CONS c' lis') /\
                              c' SUBSET resolve p c C)) /\
                (!c.
                     c IN casm
                     ==> (?cl' lis.
                              lpresproof casm (CONS cl' lis) /\
                              cl' SUBSET C /\
                              LAST (CONS cl' lis) = c)) /\
                clause C /\
                (!c. c IN casm ==> clause c))) /\
      (!q basm B casm C.
           ~~ q IN C /\
           q IN B /\
           (!c lis p asm'.
                clause c /\
                lpresproof asm' (CONS c lis) /\
                p IN c /\
                ~~ p IN C
                ==> (?c' lis'.
                         suffix (CONS c lis) (CONS c' lis') /\
                         lpresproof (casm UNION asm') (CONS c' lis') /\
                         c' SUBSET resolve p c C)) /\
           (!c.
                c IN casm
                ==> (?cl' lis.
                         lpresproof casm (CONS cl' lis) /\
                         cl' SUBSET C /\
                         LAST (CONS cl' lis) = c)) /\
           clause C /\
           (!c. c IN casm ==> clause c) /\
           (!c lis p asm'.
                clause c /\
                lpresproof asm' (CONS c lis) /\
                p IN c /\
                ~~ p IN B
                ==> (?c' lis'.
                         suffix (CONS c lis) (CONS c' lis') /\
                         lpresproof (basm UNION asm') (CONS c' lis') /\
                         c' SUBSET resolve p c B)) /\
           (!c.
                c IN basm
                ==> (?cl' lis.
                         lpresproof basm (CONS cl' lis) /\
                         cl' SUBSET B /\
                         LAST (CONS cl' lis) = c)) /\
           clause B /\
           (!c. c IN basm ==> clause c)
           ==> literal q
           ==> (!c.
                    c IN basm
                    ==> (?cl' lis.
                             lpresproof (basm UNION casm)
                             (CONS cl' lis) /\
                             cl' SUBSET resolve q B C /\
                             LAST (CONS cl' lis) = c))) [92]
        by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),36,37,91;
      !q basm B casm C.
          ~~ q IN C /\
          q IN B /\
          (!c lis p asm'.
               clause c /\
               lpresproof asm' (CONS c lis) /\
               p IN c /\
               ~~ p IN C
               ==> (?c' lis'.
                        suffix (CONS c lis) (CONS c' lis') /\
                        lpresproof (casm UNION asm') (CONS c' lis') /\
                        c' SUBSET resolve p c C)) /\
          (!c.
               c IN casm
               ==> (?cl' lis.
                        lpresproof casm (CONS cl' lis) /\
                        cl' SUBSET C /\
                        LAST (CONS cl' lis) = c)) /\
          clause C /\
          (!c. c IN casm ==> clause c) /\
          (!c lis p asm'.
               clause c /\
               lpresproof asm' (CONS c lis) /\
               p IN c /\
               ~~ p IN B
               ==> (?c' lis'.
                        suffix (CONS c lis) (CONS c' lis') /\
                        lpresproof (basm UNION asm') (CONS c' lis') /\
                        c' SUBSET resolve p c B)) /\
          (!c.
               c IN basm
               ==> (?cl' lis.
                        lpresproof basm (CONS cl' lis) /\
                        cl' SUBSET B /\
                        LAST (CONS cl' lis) = c)) /\
          clause B /\
          (!c. c IN basm ==> clause c)
          ==> literal q
          ==> (!c.
                   c IN basm UNION casm
                   ==> (?cl' lis.
                            lpresproof (basm UNION casm) (CONS cl' lis) /\
                            cl' SUBSET resolve q B C /\
                            LAST (CONS cl' lis) = c)) [93]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SYMMETRY_LEMMA_1),92;
      ~~ q IN C /\
      q IN B /\
      (!c lis p asm'.
           clause c /\
           lpresproof asm' (CONS c lis) /\
           p IN c /\
           ~~ p IN C
           ==> (?c' lis'.
                    suffix (CONS c lis) (CONS c' lis') /\
                    lpresproof (casm UNION asm') (CONS c' lis') /\
                    c' SUBSET resolve p c C)) /\
      (!c.
           c IN casm
           ==> (?cl' lis.
                    lpresproof casm (CONS cl' lis) /\
                    cl' SUBSET C /\
                    LAST (CONS cl' lis) = c)) /\
      clause C /\
      (!c. c IN casm ==> clause c) /\
      (!c lis p asm'.
           clause c /\
           lpresproof asm' (CONS c lis) /\
           p IN c /\
           ~~ p IN B
           ==> (?c' lis'.
                    suffix (CONS c lis) (CONS c' lis') /\
                    lpresproof (basm UNION asm') (CONS c' lis') /\
                    c' SUBSET resolve p c B)) /\
      (!c.
           c IN basm
           ==> (?cl' lis.
                    lpresproof basm (CONS cl' lis) /\
                    cl' SUBSET B /\
                    LAST (CONS cl' lis) = c)) /\
      clause B /\
      (!c. c IN basm ==> clause c)
      ==> literal q
      ==> (!c.
               c IN basm UNION casm
               ==> (?cl' lis.
                        lpresproof (basm UNION casm) (CONS cl' lis) /\
                        cl' SUBSET resolve q B C /\
                        LAST (CONS cl' lis) = c)) [94] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s))
  [parse_term "C:form->bool";
  parse_term "casm:(form->bool)->bool";
  parse_term "B:form->bool";
  parse_term "basm:(form->bool)->bool";
  parse_term "q:form"]),93;
      literal q
      ==> (!c.
               c IN basm UNION casm
               ==> (?cl' lis.
                        lpresproof (basm UNION casm) (CONS cl' lis) /\
                        cl' SUBSET resolve q B C /\
                        LAST (CONS cl' lis) = c)) [95]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),33,32,31,30,29,28,27,26,25,24,94;
      !c.
          c IN basm UNION casm
          ==> (?cl' lis.
                   lpresproof (basm UNION casm) (CONS cl' lis) /\
                   cl' SUBSET resolve q B C /\
                   LAST (CONS cl' lis) = c) [96]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal q") MP_TAC),33,32,31,30,29,28,27,26,25,24,35,95;
      !main aasm p A.
          clause A /\
          lpresproof aasm (CONS A main) /\
          p IN A /\
          ~~ p IN resolve q B C
          ==> (?c' lis'.
                   suffix (CONS A main) (CONS c' lis') /\
                   lpresproof ((basm UNION casm) UNION aasm)
                   (CONS c' lis') /\
                   c' SUBSET resolve p A (resolve q B C)) [97]
      proof
        let main be (form->bool)list;
        let aasm be (form->bool)->bool;
        let p be form;
        let A be form->bool;
        ~~ p IN resolve q B C
        ==> p IN A
        ==> lpresproof aasm (CONS A main)
        ==> clause A
        ==> (?c' lis'.
                 suffix (CONS A main) (CONS c' lis') /\
                 lpresproof ((basm UNION casm) UNION aasm)
                 (CONS c' lis') /\
                 c' SUBSET resolve p A (resolve q B C)) [98]
        proof
          assume ~~ p IN resolve q B C [99];
          assume p IN A [100];
          assume lpresproof aasm (CONS A main) [101];
          assume clause A [102];
          ~~ p IN B /\ ~(~~ p = q) \/ ~~ p IN C /\ ~(~~ p = ~~ q)
          ==> ~~ p IN B \/ ~~ p IN C [103]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),33,32,31,30,29,28,27,26,25,24,102,101,100;
          ~~ p IN resolve q B C ==> ~~ p IN B \/ ~~ p IN C [104]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; IN_UNION; IN_DELETE]),33,32,31,30,29,28,27,26,25,24,102,101,100,103;
          ~~ p IN B \/ ~~ p IN C [105]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~~p IN resolve q B C")),33,32,31,30,29,28,27,26,25,24,102,101,100,99,104;
          !p q basm B casm C main aasm A.
              literal q
              ==> (~~ p IN B DELETE q UNION C DELETE ~~ q /\
                   p IN A /\
                   lpresproof aasm (CONS A main) /\
                   clause A /\
                   ~~ q IN C /\
                   q IN B /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN C
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (asm' UNION casm)
                                 (CONS c' lis') /\
                                 c' SUBSET
                                 C DELETE ~~ p UNION c DELETE p)) /\
                   (!c.
                        c IN casm
                        ==> (?cl' lis.
                                 lpresproof casm (CONS cl' lis) /\
                                 cl' SUBSET C /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause C /\
                   (!c. c IN casm ==> clause c) /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN B
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (asm' UNION basm)
                                 (CONS c' lis') /\
                                 c' SUBSET
                                 B DELETE ~~ p UNION c DELETE p)) /\
                   (!c.
                        c IN basm
                        ==> (?cl' lis.
                                 lpresproof basm (CONS cl' lis) /\
                                 cl' SUBSET B /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause B /\
                   (!c. c IN basm ==> clause c)
                   ==> (?c' lis'.
                            suffix (CONS A main) (CONS c' lis') /\
                            lpresproof (aasm UNION basm UNION casm)
                            (CONS c' lis') /\
                            c' SUBSET
                            A DELETE p UNION
                            (B DELETE q UNION C DELETE ~~ q) DELETE
                            ~~ p)) =
                  (~~ p IN B DELETE q UNION C DELETE ~~ q /\
                   p IN A /\
                   lpresproof aasm (CONS A main) /\
                   clause A /\
                   q IN B /\
                   ~~ q IN C /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN B
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (asm' UNION basm)
                                 (CONS c' lis') /\
                                 c' SUBSET
                                 B DELETE ~~ p UNION c DELETE p)) /\
                   (!c.
                        c IN basm
                        ==> (?cl' lis.
                                 lpresproof basm (CONS cl' lis) /\
                                 cl' SUBSET B /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause B /\
                   (!c. c IN basm ==> clause c) /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN C
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (asm' UNION casm)
                                 (CONS c' lis') /\
                                 c' SUBSET
                                 C DELETE ~~ p UNION c DELETE p)) /\
                   (!c.
                        c IN casm
                        ==> (?cl' lis.
                                 lpresproof casm (CONS cl' lis) /\
                                 cl' SUBSET C /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause C /\
                   (!c. c IN casm ==> clause c)
                   ==> (?c' lis'.
                            suffix (CONS A main) (CONS c' lis') /\
                            lpresproof (aasm UNION basm UNION casm)
                            (CONS c' lis') /\
                            c' SUBSET
                            A DELETE p UNION
                            (B DELETE q UNION C DELETE ~~ q) DELETE
                            ~~ p)) [106] from REWRITE_TAC [CONJ_ACI];
          !p q basm B casm C main aasm A.
              literal q
              ==> (~~ p IN B DELETE q UNION C DELETE ~~ q /\
                   p IN A /\
                   lpresproof aasm (CONS A main) /\
                   clause A /\
                   ~~ q IN C /\
                   q IN B /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN C
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (casm UNION asm')
                                 (CONS c' lis') /\
                                 c' SUBSET
                                 c DELETE p UNION C DELETE ~~ p)) /\
                   (!c.
                        c IN casm
                        ==> (?cl' lis.
                                 lpresproof casm (CONS cl' lis) /\
                                 cl' SUBSET C /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause C /\
                   (!c. c IN casm ==> clause c) /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN B
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (basm UNION asm')
                                 (CONS c' lis') /\
                                 c' SUBSET
                                 c DELETE p UNION B DELETE ~~ p)) /\
                   (!c.
                        c IN basm
                        ==> (?cl' lis.
                                 lpresproof basm (CONS cl' lis) /\
                                 cl' SUBSET B /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause B /\
                   (!c. c IN basm ==> clause c)
                   ==> (?c' lis'.
                            suffix (CONS A main) (CONS c' lis') /\
                            lpresproof ((basm UNION casm) UNION aasm)
                            (CONS c' lis') /\
                            c' SUBSET
                            A DELETE p UNION
                            (B DELETE q UNION C DELETE ~~ q) DELETE
                            ~~ p)) =
                  (~~ p IN C DELETE ~~ q UNION B DELETE q /\
                   p IN A /\
                   lpresproof aasm (CONS A main) /\
                   clause A /\
                   q IN B /\
                   ~~ q IN C /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN B
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (basm UNION asm')
                                 (CONS c' lis') /\
                                 c' SUBSET
                                 c DELETE p UNION B DELETE ~~ p)) /\
                   (!c.
                        c IN basm
                        ==> (?cl' lis.
                                 lpresproof basm (CONS cl' lis) /\
                                 cl' SUBSET B /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause B /\
                   (!c. c IN basm ==> clause c) /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN C
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (casm UNION asm')
                                 (CONS c' lis') /\
                                 c' SUBSET
                                 c DELETE p UNION C DELETE ~~ p)) /\
                   (!c.
                        c IN casm
                        ==> (?cl' lis.
                                 lpresproof casm (CONS cl' lis) /\
                                 cl' SUBSET C /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause C /\
                   (!c. c IN casm ==> clause c)
                   ==> (?c' lis'.
                            suffix (CONS A main) (CONS c' lis') /\
                            lpresproof ((casm UNION basm) UNION aasm)
                            (CONS c' lis') /\
                            c' SUBSET
                            A DELETE p UNION
                            (C DELETE ~~ q UNION B DELETE q) DELETE
                            ~~ p)) [107]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNION_ACI]),106;
          !p q basm B casm C main aasm A.
              literal q
              ==> (~~ p IN resolve q B C /\
                   p IN A /\
                   lpresproof aasm (CONS A main) /\
                   clause A /\
                   ~~ q IN C /\
                   q IN B /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN C
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (casm UNION asm')
                                 (CONS c' lis') /\
                                 c' SUBSET resolve p c C)) /\
                   (!c.
                        c IN casm
                        ==> (?cl' lis.
                                 lpresproof casm (CONS cl' lis) /\
                                 cl' SUBSET C /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause C /\
                   (!c. c IN casm ==> clause c) /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN B
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (basm UNION asm')
                                 (CONS c' lis') /\
                                 c' SUBSET resolve p c B)) /\
                   (!c.
                        c IN basm
                        ==> (?cl' lis.
                                 lpresproof basm (CONS cl' lis) /\
                                 cl' SUBSET B /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause B /\
                   (!c. c IN basm ==> clause c)
                   ==> (?c' lis'.
                            suffix (CONS A main) (CONS c' lis') /\
                            lpresproof ((basm UNION casm) UNION aasm)
                            (CONS c' lis') /\
                            c' SUBSET resolve p A (resolve q B C))) =
                  (~~ p IN resolve (~~ q) C B /\
                   p IN A /\
                   lpresproof aasm (CONS A main) /\
                   clause A /\
                   ~~ (~~ q) IN B /\
                   ~~ q IN C /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN B
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (basm UNION asm')
                                 (CONS c' lis') /\
                                 c' SUBSET resolve p c B)) /\
                   (!c.
                        c IN basm
                        ==> (?cl' lis.
                                 lpresproof basm (CONS cl' lis) /\
                                 cl' SUBSET B /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause B /\
                   (!c. c IN basm ==> clause c) /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN C
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (casm UNION asm')
                                 (CONS c' lis') /\
                                 c' SUBSET resolve p c C)) /\
                   (!c.
                        c IN casm
                        ==> (?cl' lis.
                                 lpresproof casm (CONS cl' lis) /\
                                 cl' SUBSET C /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause C /\
                   (!c. c IN casm ==> clause c)
                   ==> (?c' lis'.
                            suffix (CONS A main) (CONS c' lis') /\
                            lpresproof ((casm UNION basm) UNION aasm)
                            (CONS c' lis') /\
                            c' SUBSET resolve p A (resolve (~~ q) C B))) [108]
            by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [resolve; NEGATE_NEGATE]),107;
          !main basm casm aasm p q A B C.
              ~~ p IN B
              ==> literal q
              ==> ~~ p IN resolve q B C /\
                  p IN A /\
                  lpresproof aasm (CONS A main) /\
                  clause A /\
                  ~~ q IN C /\
                  q IN B /\
                  (!c lis p asm'.
                       clause c /\
                       lpresproof asm' (CONS c lis) /\
                       p IN c /\
                       ~~ p IN C
                       ==> (?c' lis'.
                                suffix (CONS c lis) (CONS c' lis') /\
                                lpresproof (casm UNION asm')
                                (CONS c' lis') /\
                                c' SUBSET resolve p c C)) /\
                  (!c.
                       c IN casm
                       ==> (?cl' lis.
                                lpresproof casm (CONS cl' lis) /\
                                cl' SUBSET C /\
                                LAST (CONS cl' lis) = c)) /\
                  clause C /\
                  (!c. c IN casm ==> clause c) /\
                  (!c lis p asm'.
                       clause c /\
                       lpresproof asm' (CONS c lis) /\
                       p IN c /\
                       ~~ p IN B
                       ==> (?c' lis'.
                                suffix (CONS c lis) (CONS c' lis') /\
                                lpresproof (basm UNION asm')
                                (CONS c' lis') /\
                                c' SUBSET resolve p c B)) /\
                  (!c.
                       c IN basm
                       ==> (?cl' lis.
                                lpresproof basm (CONS cl' lis) /\
                                cl' SUBSET B /\
                                LAST (CONS cl' lis) = c)) /\
                  clause B /\
                  (!c. c IN basm ==> clause c)
              ==> (?c' lis'.
                       suffix (CONS A main) (CONS c' lis') /\
                       lpresproof ((basm UNION casm) UNION aasm)
                       (CONS c' lis') /\
                       c' SUBSET resolve p A (resolve q B C)) [109]
          proof
            let main be (form->bool)list;
            let basm casm aasm be (form->bool)->bool;
            let p q be form;
            let A B C be form->bool;
            (!c. c IN basm ==> clause c)
            ==> clause B
            ==> (!c.
                     c IN basm
                     ==> (?cl' lis.
                              lpresproof basm (CONS cl' lis) /\
                              cl' SUBSET B /\
                              LAST (CONS cl' lis) = c))
            ==> (!c lis p asm'.
                     clause c /\
                     lpresproof asm' (CONS c lis) /\
                     p IN c /\
                     ~~ p IN B
                     ==> (?c' lis'.
                              suffix (CONS c lis) (CONS c' lis') /\
                              lpresproof (basm UNION asm')
                              (CONS c' lis') /\
                              c' SUBSET resolve p c B))
            ==> (!c. c IN casm ==> clause c)
            ==> clause C
            ==> (!c.
                     c IN casm
                     ==> (?cl' lis.
                              lpresproof casm (CONS cl' lis) /\
                              cl' SUBSET C /\
                              LAST (CONS cl' lis) = c))
            ==> (!c lis p asm'.
                     clause c /\
                     lpresproof asm' (CONS c lis) /\
                     p IN c /\
                     ~~ p IN C
                     ==> (?c' lis'.
                              suffix (CONS c lis) (CONS c' lis') /\
                              lpresproof (casm UNION asm')
                              (CONS c' lis') /\
                              c' SUBSET resolve p c C))
            ==> q IN B
            ==> ~~ q IN C
            ==> clause A
            ==> lpresproof aasm (CONS A main)
            ==> p IN A
            ==> ~~ p IN resolve q B C
            ==> literal q
            ==> ~~ p IN B
            ==> (?c' lis'.
                     suffix (CONS A main) (CONS c' lis') /\
                     lpresproof ((basm UNION casm) UNION aasm)
                     (CONS c' lis') /\
                     c' SUBSET resolve p A (resolve q B C)) [110]
            proof
              assume !c. c IN basm ==> clause c [111];
              assume clause B [112];
              assume !c.
                         c IN basm
                         ==> (?cl' lis.
                                  lpresproof basm (CONS cl' lis) /\
                                  cl' SUBSET B /\
                                  LAST (CONS cl' lis) = c) [113];
              assume !c lis p asm'.
                         clause c /\
                         lpresproof asm' (CONS c lis) /\
                         p IN c /\
                         ~~ p IN B
                         ==> (?c' lis'.
                                  suffix (CONS c lis) (CONS c' lis') /\
                                  lpresproof (basm UNION asm')
                                  (CONS c' lis') /\
                                  c' SUBSET resolve p c B) [114];
              assume !c. c IN casm ==> clause c [115];
              assume clause C [116];
              assume !c.
                         c IN casm
                         ==> (?cl' lis.
                                  lpresproof casm (CONS cl' lis) /\
                                  cl' SUBSET C /\
                                  LAST (CONS cl' lis) = c) [117];
              assume !c lis p asm'.
                         clause c /\
                         lpresproof asm' (CONS c lis) /\
                         p IN c /\
                         ~~ p IN C
                         ==> (?c' lis'.
                                  suffix (CONS c lis) (CONS c' lis') /\
                                  lpresproof (casm UNION asm')
                                  (CONS c' lis') /\
                                  c' SUBSET resolve p c C) [118];
              assume q IN B [119];
              assume ~~ q IN C [120];
              assume clause A [121];
              assume lpresproof aasm (CONS A main) [122];
              assume p IN A [123];
              assume ~~ p IN resolve q B C [124];
              assume literal q [125];
              assume ~~ p IN B [126];
              p = q
              ==> (?c' lis'.
                       suffix (CONS A main) (CONS c' lis') /\
                       lpresproof ((basm UNION casm) UNION aasm)
                       (CONS c' lis') /\
                       c' SUBSET resolve p A (resolve q B C)) [127]
              proof
                assume p = q [128];
                (!c. c IN basm ==> clause c)
                ==> clause B
                ==> (!c.
                         c IN basm
                         ==> (?cl' lis.
                                  lpresproof basm (CONS cl' lis) /\
                                  cl' SUBSET B /\
                                  LAST (CONS cl' lis) = c))
                ==> (!c lis p asm'.
                         clause c /\
                         lpresproof asm' (CONS c lis) /\
                         p IN c /\
                         ~~ p IN B
                         ==> (?c' lis'.
                                  suffix (CONS c lis) (CONS c' lis') /\
                                  lpresproof (basm UNION asm')
                                  (CONS c' lis') /\
                                  c' SUBSET resolve p c B))
                ==> (!c. c IN casm ==> clause c)
                ==> clause C
                ==> (!c.
                         c IN casm
                         ==> (?cl' lis.
                                  lpresproof casm (CONS cl' lis) /\
                                  cl' SUBSET C /\
                                  LAST (CONS cl' lis) = c))
                ==> (!c lis p asm'.
                         clause c /\
                         lpresproof asm' (CONS c lis) /\
                         p IN c /\
                         ~~ p IN C
                         ==> (?c' lis'.
                                  suffix (CONS c lis) (CONS c' lis') /\
                                  lpresproof (casm UNION asm')
                                  (CONS c' lis') /\
                                  c' SUBSET resolve p c C))
                ==> q IN B
                ==> ~~ q IN C
                ==> clause A
                ==> lpresproof aasm (CONS A main)
                ==> q IN A
                ==> ~~ q IN resolve q B C
                ==> literal q
                ==> ~~ q IN B
                ==> (?c' lis'.
                         suffix (CONS A main) (CONS c' lis') /\
                         lpresproof ((basm UNION casm) UNION aasm)
                         (CONS c' lis') /\
                         c' SUBSET resolve q A (resolve q B C)) [129]
                proof
                  assume !c. c IN basm ==> clause c [130];
                  assume clause B [131];
                  assume !c.
                             c IN basm
                             ==> (?cl' lis.
                                      lpresproof basm (CONS cl' lis) /\
                                      cl' SUBSET B /\
                                      LAST (CONS cl' lis) = c) [132];
                  assume !c lis p asm'.
                             clause c /\
                             lpresproof asm' (CONS c lis) /\
                             p IN c /\
                             ~~ p IN B
                             ==> (?c' lis'.
                                      suffix (CONS c lis)
                                      (CONS c' lis') /\
                                      lpresproof (basm UNION asm')
                                      (CONS c' lis') /\
                                      c' SUBSET resolve p c B) [133];
                  assume !c. c IN casm ==> clause c [134];
                  assume clause C [135];
                  assume !c.
                             c IN casm
                             ==> (?cl' lis.
                                      lpresproof casm (CONS cl' lis) /\
                                      cl' SUBSET C /\
                                      LAST (CONS cl' lis) = c) [136];
                  assume !c lis p asm'.
                             clause c /\
                             lpresproof asm' (CONS c lis) /\
                             p IN c /\
                             ~~ p IN C
                             ==> (?c' lis'.
                                      suffix (CONS c lis)
                                      (CONS c' lis') /\
                                      lpresproof (casm UNION asm')
                                      (CONS c' lis') /\
                                      c' SUBSET resolve p c C) [137];
                  assume q IN B [138];
                  assume ~~ q IN C [139];
                  assume clause A [140];
                  assume lpresproof aasm (CONS A main) [141];
                  assume q IN A [142];
                  assume ~~ q IN resolve q B C [143];
                  assume literal q [144];
                  assume ~~ q IN B [145];
                  !D.
                      (?lis'.
                           suffix (CONS A main) (CONS D lis') /\
                           lpresproof (casm UNION aasm) (CONS D lis') /\
                           D SUBSET resolve q A C)
                      ==> (?lis'.
                               suffix (CONS A main) (CONS D lis') /\
                               lpresproof
                               ((basm UNION casm) UNION aasm)
                               (CONS D lis') /\
                               D SUBSET resolve q A (resolve q B C)) [146]
                  proof
                    let D be form->bool;
                    !final.
                        suffix (CONS A main) (CONS D final) /\
                        lpresproof (casm UNION aasm) (CONS D final) /\
                        D SUBSET resolve q A C
                        ==> suffix (CONS A main) (CONS D final) /\
                            lpresproof ((basm UNION casm) UNION aasm)
                            (CONS D final) /\
                            D SUBSET resolve q A (resolve q B C) [147]
                    proof
                      let final be (form->bool)list;
                      D SUBSET resolve q A C
                      ==> lpresproof (casm UNION aasm) (CONS D final)
                      ==> suffix (CONS A main) (CONS D final)
                      ==> suffix (CONS A main) (CONS D final) [148]
                      proof
                        assume D SUBSET resolve q A C [149];
                        assume lpresproof (casm UNION aasm)
                               (CONS D final) [150];
                        assume suffix (CONS A main) (CONS D final) [151];
                      qed by ACCEPT_TAC,151;
                      D SUBSET resolve q A C
                      ==> lpresproof (casm UNION aasm) (CONS D final)
                      ==> suffix (CONS A main) (CONS D final)
                      ==> lpresproof ((basm UNION casm) UNION aasm)
                          (CONS D final) [152]
                      proof
                        assume D SUBSET resolve q A C [153];
                        assume lpresproof (casm UNION aasm)
                               (CONS D final) [154];
                        assume suffix (CONS A main) (CONS D final) [155];
                        !x.
                            x IN casm \/ x IN aasm
                            ==> (x IN basm \/ x IN casm) \/ x IN aasm [156]
                        proof
                          let x be form->bool;
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC TAUT),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,155,154,153;
                        casm UNION aasm SUBSET
                        (basm UNION casm) UNION aasm [157]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNION]),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,155,154,153,156;
                        casm UNION aasm SUBSET
                        (basm UNION casm) UNION aasm /\
                        lpresproof (casm UNION aasm) (CONS D final) [158]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,155,154,153,157;
                        ?hyps.
                            hyps SUBSET (basm UNION casm) UNION aasm /\
                            lpresproof hyps (CONS D final) [159]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "casm:(form->bool)->bool UNION aasm")),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,155,154,153,158;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LPRESPROOF_MONO),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,155,154,153,159;
                      D SUBSET resolve q A C
                      ==> lpresproof (casm UNION aasm) (CONS D final)
                      ==> suffix (CONS A main) (CONS D final)
                      ==> D SUBSET resolve q A (resolve q B C) [160]
                      proof
                        assume D SUBSET resolve q A C [161];
                        assume lpresproof (casm UNION aasm)
                               (CONS D final) [162];
                        assume suffix (CONS A main) (CONS D final) [163];
                        ~~ q IN B
                        ==> (!x.
                                 x IN C
                                 ==> x IN B /\ ~(x = q) \/
                                     x IN C /\ ~(x = ~~ q)) [164]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [NEGATE_REFL]),144,143,142,141,140,139,138,136,135,134,133,132,131,130,163,162,161;
                        ~~ q IN B ==> C SUBSET resolve q B C [165]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; resolve; IN_UNION; IN_DELETE]),144,143,142,141,140,139,138,136,135,134,133,132,131,130,163,162,161,164;
                        C SUBSET resolve q B C [166]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~~q IN B")),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,163,162,161,165;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "C SUBSET (resolve q B C)")
  (fun th ->
     ASM_MESON_TAC
       [SUBSET_TRANS;
       Miz3_import_facts.get "@binding:Logic/linear.ml:20:4:RESOLVE_MONO:0";
       SUBSET_REFL;
       th])),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,163,162,161,166;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,148,152,160;
                    !lis'.
                        suffix (CONS A main) (CONS D lis') /\
                        lpresproof (casm UNION aasm) (CONS D lis') /\
                        D SUBSET resolve q A C
                        ==> suffix (CONS A main) (CONS D lis') /\
                            lpresproof ((basm UNION casm) UNION aasm)
                            (CONS D lis') /\
                            D SUBSET resolve q A (resolve q B C) [167]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "final:(form->bool)list")),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,147;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,167;
                  !c'.
                      (?lis'.
                           suffix (CONS A main) (CONS c' lis') /\
                           lpresproof (casm UNION aasm) (CONS c' lis') /\
                           c' SUBSET resolve q A C)
                      ==> (?lis'.
                               suffix (CONS A main) (CONS c' lis') /\
                               lpresproof
                               ((basm UNION casm) UNION aasm)
                               (CONS c' lis') /\
                               c' SUBSET resolve q A (resolve q B C)) [168]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "D:form->bool")),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,146;
                  (?c' lis'.
                       suffix (CONS A main) (CONS c' lis') /\
                       lpresproof (casm UNION aasm) (CONS c' lis') /\
                       c' SUBSET resolve q A C)
                  ==> (?c' lis'.
                           suffix (CONS A main) (CONS c' lis') /\
                           lpresproof ((basm UNION casm) UNION aasm)
                           (CONS c' lis') /\
                           c' SUBSET resolve q A (resolve q B C)) [169]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,168;
                  (clause A /\
                   lpresproof aasm (CONS A main) /\
                   q IN A /\
                   ~~ q IN C
                   ==> (?c' lis'.
                            suffix (CONS A main) (CONS c' lis') /\
                            lpresproof (casm UNION aasm) (CONS c' lis') /\
                            c' SUBSET resolve q A C))
                  ==> (?c' lis'.
                           suffix (CONS A main) (CONS c' lis') /\
                           lpresproof ((basm UNION casm) UNION aasm)
                           (CONS c' lis') /\
                           c' SUBSET resolve q A (resolve q B C)) [170]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,169;
                  (!c lis p asm'.
                       clause c /\
                       lpresproof asm' (CONS c lis) /\
                       p IN c /\
                       ~~ p IN C
                       ==> (?c' lis'.
                                suffix (CONS c lis) (CONS c' lis') /\
                                lpresproof (casm UNION asm')
                                (CONS c' lis') /\
                                c' SUBSET resolve p c C))
                  ==> (?c' lis'.
                           suffix (CONS A main) (CONS c' lis') /\
                           lpresproof ((basm UNION casm) UNION aasm)
                           (CONS c' lis') /\
                           c' SUBSET resolve q A (resolve q B C)) [171]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "A:form->bool";
        parse_term "main:(form->bool)list";
        parse_term "q:form";
        parse_term "aasm:(form->bool)->bool"]))),145,144,143,142,141,140,139,138,136,135,134,133,132,131,130,170;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!c lis p asm'.\n           clause c /\\ lpresproof asm' (CONS c lis) /\\ p IN c /\\ ~~ p IN C\n           ==> (?c' lis'.\n                    suffix (CONS c lis) (CONS c' lis') /\\\n                    lpresproof (casm UNION asm') (CONS c' lis') /\\\n                    c' SUBSET resolve p c C)")),145,144,143,142,141,140,139,138,137,136,135,134,133,132,131,130,171;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "p:form = q") SUBST_ALL_TAC),126,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,128,129;
              ~(p = q)
              ==> (?c' lis'.
                       suffix (CONS A main) (CONS c' lis') /\
                       lpresproof ((basm UNION casm) UNION aasm)
                       (CONS c' lis') /\
                       c' SUBSET resolve p A (resolve q B C)) [172]
              proof
                assume ~(p = q) [173];
                p = ~~ q
                ==> (?c' lis'.
                         suffix (CONS A main) (CONS c' lis') /\
                         lpresproof ((basm UNION casm) UNION aasm)
                         (CONS c' lis') /\
                         c' SUBSET resolve p A (resolve q B C)) [174]
                proof
                  assume p = ~~ q [175];
                  ~(~~ q = q)
                  ==> (!c. c IN basm ==> clause c)
                  ==> clause B
                  ==> (!c.
                           c IN basm
                           ==> (?cl' lis.
                                    lpresproof basm (CONS cl' lis) /\
                                    cl' SUBSET B /\
                                    LAST (CONS cl' lis) = c))
                  ==> (!c lis p asm'.
                           clause c /\
                           lpresproof asm' (CONS c lis) /\
                           p IN c /\
                           ~~ p IN B
                           ==> (?c' lis'.
                                    suffix (CONS c lis) (CONS c' lis') /\
                                    lpresproof (basm UNION asm')
                                    (CONS c' lis') /\
                                    c' SUBSET resolve p c B))
                  ==> (!c. c IN casm ==> clause c)
                  ==> clause C
                  ==> (!c.
                           c IN casm
                           ==> (?cl' lis.
                                    lpresproof casm (CONS cl' lis) /\
                                    cl' SUBSET C /\
                                    LAST (CONS cl' lis) = c))
                  ==> (!c lis p asm'.
                           clause c /\
                           lpresproof asm' (CONS c lis) /\
                           p IN c /\
                           ~~ p IN C
                           ==> (?c' lis'.
                                    suffix (CONS c lis) (CONS c' lis') /\
                                    lpresproof (casm UNION asm')
                                    (CONS c' lis') /\
                                    c' SUBSET resolve p c C))
                  ==> q IN B
                  ==> ~~ q IN C
                  ==> clause A
                  ==> lpresproof aasm (CONS A main)
                  ==> ~~ q IN A
                  ==> ~~ (~~ q) IN resolve q B C
                  ==> literal q
                  ==> ~~ (~~ q) IN B
                  ==> (?c' lis'.
                           suffix (CONS A main) (CONS c' lis') /\
                           lpresproof ((basm UNION casm) UNION aasm)
                           (CONS c' lis') /\
                           c' SUBSET resolve (~~ q) A (resolve q B C)) [176]
                  proof
                    assume ~(~~ q = q) [177];
                    assume !c. c IN basm ==> clause c [178];
                    assume clause B [179];
                    assume !c.
                               c IN basm
                               ==> (?cl' lis.
                                        lpresproof basm (CONS cl' lis) /\
                                        cl' SUBSET B /\
                                        LAST (CONS cl' lis) = c) [180];
                    assume !c lis p asm'.
                               clause c /\
                               lpresproof asm' (CONS c lis) /\
                               p IN c /\
                               ~~ p IN B
                               ==> (?c' lis'.
                                        suffix (CONS c lis)
                                        (CONS c' lis') /\
                                        lpresproof (basm UNION asm')
                                        (CONS c' lis') /\
                                        c' SUBSET resolve p c B) [181];
                    assume !c. c IN casm ==> clause c [182];
                    assume clause C [183];
                    assume !c.
                               c IN casm
                               ==> (?cl' lis.
                                        lpresproof casm (CONS cl' lis) /\
                                        cl' SUBSET C /\
                                        LAST (CONS cl' lis) = c) [184];
                    assume !c lis p asm'.
                               clause c /\
                               lpresproof asm' (CONS c lis) /\
                               p IN c /\
                               ~~ p IN C
                               ==> (?c' lis'.
                                        suffix (CONS c lis)
                                        (CONS c' lis') /\
                                        lpresproof (casm UNION asm')
                                        (CONS c' lis') /\
                                        c' SUBSET resolve p c C) [185];
                    assume q IN B [186];
                    assume ~~ q IN C [187];
                    assume clause A [188];
                    assume lpresproof aasm (CONS A main) [189];
                    assume ~~ q IN A [190];
                    assume ~~ (~~ q) IN resolve q B C [191];
                    assume literal q [192];
                    assume ~~ (~~ q) IN B [193];
                    ~(~~ q = q)
                    ==> (!c. c IN basm ==> clause c)
                    ==> clause B
                    ==> (!c.
                             c IN basm
                             ==> (?cl' lis.
                                      lpresproof basm (CONS cl' lis) /\
                                      cl' SUBSET B /\
                                      LAST (CONS cl' lis) = c))
                    ==> (!c. c IN casm ==> clause c)
                    ==> clause C
                    ==> (!c.
                             c IN casm
                             ==> (?cl' lis.
                                      lpresproof casm (CONS cl' lis) /\
                                      cl' SUBSET C /\
                                      LAST (CONS cl' lis) = c))
                    ==> (!c lis p asm'.
                             clause c /\
                             lpresproof asm' (CONS c lis) /\
                             p IN c /\
                             ~~ p IN C
                             ==> (?c' lis'.
                                      suffix (CONS c lis)
                                      (CONS c' lis') /\
                                      lpresproof (casm UNION asm')
                                      (CONS c' lis') /\
                                      c' SUBSET resolve p c C))
                    ==> q IN B
                    ==> ~~ q IN C
                    ==> clause A
                    ==> lpresproof aasm (CONS A main)
                    ==> ~~ q IN A
                    ==> q IN resolve q B C
                    ==> (clause A /\
                         lpresproof aasm (CONS A main) /\
                         ~~ q IN A /\
                         q IN B
                         ==> (?c' lis'.
                                  suffix (CONS A main) (CONS c' lis') /\
                                  lpresproof (basm UNION aasm)
                                  (CONS c' lis') /\
                                  c' SUBSET resolve (~~ q) A B))
                    ==> (?c' lis'.
                             suffix (CONS A main) (CONS c' lis') /\
                             lpresproof ((basm UNION casm) UNION aasm)
                             (CONS c' lis') /\
                             c' SUBSET resolve (~~ q) A (resolve q B C)) [194]
                    proof
                      assume ~(~~ q = q) [195];
                      assume !c. c IN basm ==> clause c [196];
                      assume clause B [197];
                      assume !c.
                                 c IN basm
                                 ==> (?cl' lis.
                                          lpresproof basm
                                          (CONS cl' lis) /\
                                          cl' SUBSET B /\
                                          LAST (CONS cl' lis) = c) [198];
                      assume !c. c IN casm ==> clause c [199];
                      assume clause C [200];
                      assume !c.
                                 c IN casm
                                 ==> (?cl' lis.
                                          lpresproof casm
                                          (CONS cl' lis) /\
                                          cl' SUBSET C /\
                                          LAST (CONS cl' lis) = c) [201];
                      assume !c lis p asm'.
                                 clause c /\
                                 lpresproof asm' (CONS c lis) /\
                                 p IN c /\
                                 ~~ p IN C
                                 ==> (?c' lis'.
                                          suffix (CONS c lis)
                                          (CONS c' lis') /\
                                          lpresproof (casm UNION asm')
                                          (CONS c' lis') /\
                                          c' SUBSET resolve p c C) [202];
                      assume q IN B [203];
                      assume ~~ q IN C [204];
                      assume clause A [205];
                      assume lpresproof aasm (CONS A main) [206];
                      assume ~~ q IN A [207];
                      assume q IN resolve q B C [208];
                      !D.
                          (?lis'.
                               suffix (CONS A main) (CONS D lis') /\
                               lpresproof (basm UNION aasm)
                               (CONS D lis') /\
                               D SUBSET resolve (~~ q) A B)
                          ==> (?lis'.
                                   suffix (CONS A main) (CONS D lis') /\
                                   lpresproof
                                   ((basm UNION casm) UNION aasm)
                                   (CONS D lis') /\
                                   D SUBSET
                                   resolve (~~ q) A (resolve q B C)) [209]
                      proof
                        let D be form->bool;
                        !final.
                            suffix (CONS A main) (CONS D final) /\
                            lpresproof (basm UNION aasm) (CONS D final) /\
                            D SUBSET resolve (~~ q) A B
                            ==> suffix (CONS A main) (CONS D final) /\
                                lpresproof
                                ((basm UNION casm) UNION aasm)
                                (CONS D final) /\
                                D SUBSET
                                resolve (~~ q) A (resolve q B C) [210]
                        proof
                          let final be (form->bool)list;
                          D SUBSET resolve (~~ q) A B
                          ==> lpresproof (basm UNION aasm)
                              (CONS D final)
                          ==> suffix (CONS A main) (CONS D final)
                          ==> suffix (CONS A main) (CONS D final) [211]
                          proof
                            assume D SUBSET resolve (~~ q) A B [212];
                            assume lpresproof (basm UNION aasm)
                                   (CONS D final) [213];
                            assume suffix (CONS A main) (CONS D final) [214];
                          qed by ACCEPT_TAC,214;
                          D SUBSET resolve (~~ q) A B
                          ==> lpresproof (basm UNION aasm)
                              (CONS D final)
                          ==> suffix (CONS A main) (CONS D final)
                          ==> lpresproof ((basm UNION casm) UNION aasm)
                              (CONS D final) [215]
                          proof
                            assume D SUBSET resolve (~~ q) A B [216];
                            assume lpresproof (basm UNION aasm)
                                   (CONS D final) [217];
                            assume suffix (CONS A main) (CONS D final) [218];
                            !x.
                                x IN basm \/ x IN aasm
                                ==> (x IN basm \/ x IN casm) \/
                                    x IN aasm [219]
                            proof
                              let x be form->bool;
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC TAUT),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,218,217,216;
                            basm UNION aasm SUBSET
                            (basm UNION casm) UNION aasm [220]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNION]),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,218,217,216,219;
                            basm UNION aasm SUBSET
                            (basm UNION casm) UNION aasm /\
                            lpresproof (basm UNION aasm) (CONS D final) [221]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,218,217,216,220;
                            ?hyps.
                                hyps SUBSET
                                (basm UNION casm) UNION aasm /\
                                lpresproof hyps (CONS D final) [222]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "basm:(form->bool)->bool UNION aasm")),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,218,217,216,221;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LPRESPROOF_MONO),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,218,217,216,222;
                          D SUBSET resolve (~~ q) A B
                          ==> lpresproof (basm UNION aasm)
                              (CONS D final)
                          ==> suffix (CONS A main) (CONS D final)
                          ==> D SUBSET resolve (~~ q) A (resolve q B C) [223]
                          proof
                            assume D SUBSET resolve (~~ q) A B [224];
                            assume lpresproof (basm UNION aasm)
                                   (CONS D final) [225];
                            assume suffix (CONS A main) (CONS D final) [226];
                            q IN C /\ ~(q = ~~ q) ==> q IN C [227]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),203,192,207,206,205,204,203,202,201,200,199,198,197,196,195,226,225,224;
                            q IN resolve q B C ==> q IN C [228]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; IN_UNION; IN_DELETE]),203,192,207,206,205,204,203,202,201,200,199,198,197,196,195,226,225,224,227;
                            q IN C [229]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "q IN resolve q B C")),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,226,225,224,228;
                            q IN C
                            ==> (!x.
                                     x IN B
                                     ==> x IN B /\ ~(x = q) \/
                                         x IN C /\ ~(x = ~~ q)) [230]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [NEGATE_REFL]),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,226,225,224;
                            q IN C ==> B SUBSET resolve q B C [231]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; resolve; IN_UNION; IN_DELETE]),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,226,225,224,230;
                            B SUBSET resolve q B C [232]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "q:form IN C") MP_TAC),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,226,225,224,229,231;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "B SUBSET (resolve q B C)")
  (fun th ->
     ASM_MESON_TAC
       [SUBSET_TRANS;
       Miz3_import_facts.get "@binding:Logic/linear.ml:20:4:RESOLVE_MONO:0";
       SUBSET_REFL;
       th])),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,226,225,224,232;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,211,215,223;
                        !lis'.
                            suffix (CONS A main) (CONS D lis') /\
                            lpresproof (basm UNION aasm) (CONS D lis') /\
                            D SUBSET resolve (~~ q) A B
                            ==> suffix (CONS A main) (CONS D lis') /\
                                lpresproof
                                ((basm UNION casm) UNION aasm)
                                (CONS D lis') /\
                                D SUBSET
                                resolve (~~ q) A (resolve q B C) [233]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "final:(form->bool)list")),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,210;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,233;
                      !c'.
                          (?lis'.
                               suffix (CONS A main) (CONS c' lis') /\
                               lpresproof (basm UNION aasm)
                               (CONS c' lis') /\
                               c' SUBSET resolve (~~ q) A B)
                          ==> (?lis'.
                                   suffix (CONS A main) (CONS c' lis') /\
                                   lpresproof
                                   ((basm UNION casm) UNION aasm)
                                   (CONS c' lis') /\
                                   c' SUBSET
                                   resolve (~~ q) A (resolve q B C)) [234]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "D:form->bool")),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,209;
                      (?c' lis'.
                           suffix (CONS A main) (CONS c' lis') /\
                           lpresproof (basm UNION aasm) (CONS c' lis') /\
                           c' SUBSET resolve (~~ q) A B)
                      ==> (?c' lis'.
                               suffix (CONS A main) (CONS c' lis') /\
                               lpresproof
                               ((basm UNION casm) UNION aasm)
                               (CONS c' lis') /\
                               c' SUBSET
                               resolve (~~ q) A (resolve q B C)) [235]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,234;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),203,192,208,207,206,205,204,203,202,201,200,199,198,197,196,195,235;
                    (clause A /\
                     lpresproof aasm (CONS A main) /\
                     ~~ q IN A /\
                     ~~ (~~ q) IN B
                     ==> (?c' lis'.
                              suffix (CONS A main) (CONS c' lis') /\
                              lpresproof (basm UNION aasm)
                              (CONS c' lis') /\
                              c' SUBSET resolve (~~ q) A B))
                    ==> (?c' lis'.
                             suffix (CONS A main) (CONS c' lis') /\
                             lpresproof ((basm UNION casm) UNION aasm)
                             (CONS c' lis') /\
                             c' SUBSET resolve (~~ q) A (resolve q B C)) [236]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST_ALL_TAC (MATCH_MP NEGATE_NEGATE (ASSUME (parse_term "literal q")))),193,192,191,190,189,188,187,186,185,184,183,182,180,179,178,177,194;
                    (!c lis p asm'.
                         clause c /\
                         lpresproof asm' (CONS c lis) /\
                         p IN c /\
                         ~~ p IN B
                         ==> (?c' lis'.
                                  suffix (CONS c lis) (CONS c' lis') /\
                                  lpresproof (basm UNION asm')
                                  (CONS c' lis') /\
                                  c' SUBSET resolve p c B))
                    ==> (?c' lis'.
                             suffix (CONS A main) (CONS c' lis') /\
                             lpresproof ((basm UNION casm) UNION aasm)
                             (CONS c' lis') /\
                             c' SUBSET resolve (~~ q) A (resolve q B C)) [237]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "A:form->bool";
        parse_term "main:(form->bool)list";
        parse_term "~~q";
        parse_term "aasm:(form->bool)->bool"]))),193,192,191,190,189,188,187,186,185,184,183,182,180,179,178,177,236;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!c lis p asm'.\n           clause c /\\ lpresproof asm' (CONS c lis) /\\ p IN c /\\ ~~ p IN B\n           ==> (?c' lis'.\n                    suffix (CONS c lis) (CONS c' lis') /\\\n                    lpresproof (basm UNION asm') (CONS c' lis') /\\\n                    c' SUBSET resolve p c B)")),193,192,191,190,189,188,187,186,185,184,183,182,181,180,179,178,177,237;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "p = ~~q") SUBST_ALL_TAC),126,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,173,175,176;
                ~(p = ~~ q)
                ==> (?c' lis'.
                         suffix (CONS A main) (CONS c' lis') /\
                         lpresproof ((basm UNION casm) UNION aasm)
                         (CONS c' lis') /\
                         c' SUBSET resolve p A (resolve q B C)) [238]
                proof
                  assume ~(p = ~~ q) [239];
                  !middle D.
                      suffix (CONS A main) (CONS D middle) /\
                      lpresproof (basm UNION aasm) (CONS D middle) /\
                      D SUBSET resolve p A B
                      ==> (?c' lis'.
                               suffix (CONS A main) (CONS c' lis') /\
                               lpresproof
                               ((basm UNION casm) UNION aasm)
                               (CONS c' lis') /\
                               c' SUBSET resolve p A (resolve q B C)) [240]
                  proof
                    let middle be (form->bool)list;
                    let D be form->bool;
                    D SUBSET resolve p A B
                    ==> lpresproof (basm UNION aasm) (CONS D middle)
                    ==> suffix (CONS A main) (CONS D middle)
                    ==> (?c' lis'.
                             suffix (CONS A main) (CONS c' lis') /\
                             lpresproof ((basm UNION casm) UNION aasm)
                             (CONS c' lis') /\
                             c' SUBSET resolve p A (resolve q B C)) [241]
                    proof
                      assume D SUBSET resolve p A B [242];
                      assume lpresproof (basm UNION aasm)
                             (CONS D middle) [243];
                      assume suffix (CONS A main) (CONS D middle) [244];
                      q IN D
                      ==> (?c' lis'.
                               suffix (CONS D middle) (CONS c' lis') /\
                               suffix (CONS A main) (CONS c' lis') /\
                               lpresproof
                               ((basm UNION casm) UNION aasm)
                               (CONS c' lis') /\
                               c' SUBSET resolve q (resolve p A B) C) [245]
                      proof
                        assume q IN D [246];
                        clause D [247]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/linear.ml:9:4:RESOLVE_CLAUSE:0";
  CLAUSE_SUBSET]),126,125,124,123,122,121,120,119,117,116,115,113,112,111,173,239,244,243,242,246;
                        !E.
                            (?lis'.
                                 suffix (CONS D middle) (CONS E lis') /\
                                 lpresproof
                                 (casm UNION basm UNION aasm)
                                 (CONS E lis') /\
                                 E SUBSET resolve q D C)
                            ==> (?lis'.
                                     suffix (CONS D middle)
                                     (CONS E lis') /\
                                     suffix (CONS A main) (CONS E lis') /\
                                     lpresproof
                                     ((basm UNION casm) UNION aasm)
                                     (CONS E lis') /\
                                     E SUBSET
                                     resolve q (resolve p A B) C) [248]
                        proof
                          let E be form->bool;
                          !final.
                              suffix (CONS D middle) (CONS E final) /\
                              lpresproof (casm UNION basm UNION aasm)
                              (CONS E final) /\
                              E SUBSET resolve q D C
                              ==> suffix (CONS D middle) (CONS E final) /\
                                  suffix (CONS A main) (CONS E final) /\
                                  lpresproof
                                  ((basm UNION casm) UNION aasm)
                                  (CONS E final) /\
                                  E SUBSET resolve q (resolve p A B) C [249]
                          proof
                            let final be (form->bool)list;
                            E SUBSET resolve q D C
                            ==> lpresproof (aasm UNION basm UNION casm)
                                (CONS E final)
                            ==> suffix (CONS D middle) (CONS E final)
                            ==> suffix (CONS A main) (CONS E final) [250]
                            proof
                              assume E SUBSET resolve q D C [251];
                              assume lpresproof
                                     (aasm UNION basm UNION casm)
                                     (CONS E final) [252];
                              assume suffix (CONS D middle)
                                     (CONS E final) [253];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUFFIX_TRANS]),126,125,124,123,122,121,120,119,117,116,115,113,112,111,173,239,244,243,242,246,253,252,251;
                            E SUBSET resolve q D C
                            ==> lpresproof (aasm UNION basm UNION casm)
                                (CONS E final)
                            ==> suffix (CONS D middle) (CONS E final)
                            ==> E SUBSET resolve q (resolve p A B) C [254]
                            proof
                              assume E SUBSET resolve q D C [255];
                              assume lpresproof
                                     (aasm UNION basm UNION casm)
                                     (CONS E final) [256];
                              assume suffix (CONS D middle)
                                     (CONS E final) [257];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/linear.ml:20:4:RESOLVE_MONO:0";
  SUBSET_REFL;
  SUBSET_TRANS]),126,125,124,123,122,121,120,119,117,116,115,113,112,111,173,239,244,243,242,246,257,256,255;
                            suffix (CONS D middle) (CONS E final) /\
                            lpresproof (aasm UNION basm UNION casm)
                            (CONS E final) /\
                            E SUBSET resolve q D C
                            ==> suffix (CONS A main) (CONS E final) /\
                                E SUBSET resolve q (resolve p A B) C [258]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),126,125,124,123,122,121,120,119,117,116,115,113,112,111,173,239,244,243,242,246,250,254;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [UNION_ACI]),126,125,124,123,122,121,120,119,117,116,115,113,112,111,173,239,244,243,242,246,258;
                          !lis'.
                              suffix (CONS D middle) (CONS E lis') /\
                              lpresproof (casm UNION basm UNION aasm)
                              (CONS E lis') /\
                              E SUBSET resolve q D C
                              ==> suffix (CONS D middle) (CONS E lis') /\
                                  suffix (CONS A main) (CONS E lis') /\
                                  lpresproof
                                  ((basm UNION casm) UNION aasm)
                                  (CONS E lis') /\
                                  E SUBSET resolve q (resolve p A B) C [259]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "final:(form->bool)list")),126,125,124,123,122,121,120,119,117,116,115,113,112,111,173,239,244,243,242,246,249;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),126,125,124,123,122,121,120,119,117,116,115,113,112,111,173,239,244,243,242,246,259;
                        !c'.
                            (?lis'.
                                 suffix (CONS D middle) (CONS c' lis') /\
                                 lpresproof
                                 (casm UNION basm UNION aasm)
                                 (CONS c' lis') /\
                                 c' SUBSET resolve q D C)
                            ==> (?lis'.
                                     suffix (CONS D middle)
                                     (CONS c' lis') /\
                                     suffix (CONS A main)
                                     (CONS c' lis') /\
                                     lpresproof
                                     ((basm UNION casm) UNION aasm)
                                     (CONS c' lis') /\
                                     c' SUBSET
                                     resolve q (resolve p A B) C) [260]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "E:form->bool")),126,125,124,123,122,121,120,119,117,116,115,113,112,111,173,239,244,243,242,246,248;
                        (?c' lis'.
                             suffix (CONS D middle) (CONS c' lis') /\
                             lpresproof (casm UNION basm UNION aasm)
                             (CONS c' lis') /\
                             c' SUBSET resolve q D C)
                        ==> (?c' lis'.
                                 suffix (CONS D middle) (CONS c' lis') /\
                                 suffix (CONS A main) (CONS c' lis') /\
                                 lpresproof
                                 ((basm UNION casm) UNION aasm)
                                 (CONS c' lis') /\
                                 c' SUBSET resolve q (resolve p A B) C) [261]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),126,125,124,123,122,121,120,119,117,116,115,113,112,111,173,239,244,243,242,246,260;
                        (clause D
                         ==> (?c' lis'.
                                  suffix (CONS D middle) (CONS c' lis') /\
                                  lpresproof
                                  (casm UNION basm UNION aasm)
                                  (CONS c' lis') /\
                                  c' SUBSET resolve q D C))
                        ==> (?c' lis'.
                                 suffix (CONS D middle) (CONS c' lis') /\
                                 suffix (CONS A main) (CONS c' lis') /\
                                 lpresproof
                                 ((basm UNION casm) UNION aasm)
                                 (CONS c' lis') /\
                                 c' SUBSET resolve q (resolve p A B) C) [262]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),126,125,124,123,122,121,120,119,117,116,115,113,112,111,173,239,244,243,242,246,247,261;
                        (clause D /\
                         lpresproof (basm UNION aasm) (CONS D middle) /\
                         q IN D /\
                         ~~ q IN C
                         ==> (?c' lis'.
                                  suffix (CONS D middle) (CONS c' lis') /\
                                  lpresproof
                                  (casm UNION basm UNION aasm)
                                  (CONS c' lis') /\
                                  c' SUBSET resolve q D C))
                        ==> (?c' lis'.
                                 suffix (CONS D middle) (CONS c' lis') /\
                                 suffix (CONS A main) (CONS c' lis') /\
                                 lpresproof
                                 ((basm UNION casm) UNION aasm)
                                 (CONS c' lis') /\
                                 c' SUBSET resolve q (resolve p A B) C) [263]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,119,117,116,115,113,112,111,173,239,244,243,242,246,262;
                        (!c lis p asm'.
                             clause c /\
                             lpresproof asm' (CONS c lis) /\
                             p IN c /\
                             ~~ p IN C
                             ==> (?c' lis'.
                                      suffix (CONS c lis)
                                      (CONS c' lis') /\
                                      lpresproof (casm UNION asm')
                                      (CONS c' lis') /\
                                      c' SUBSET resolve p c C))
                        ==> (?c' lis'.
                                 suffix (CONS D middle) (CONS c' lis') /\
                                 suffix (CONS A main) (CONS c' lis') /\
                                 lpresproof
                                 ((basm UNION casm) UNION aasm)
                                 (CONS c' lis') /\
                                 c' SUBSET resolve q (resolve p A B) C) [264]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "D:form->bool";
        parse_term "middle:(form->bool)list";
        parse_term "q:form";
        parse_term "basm:(form->bool)->bool UNION aasm"]))),126,125,124,123,122,121,120,119,117,116,115,113,112,111,173,239,244,243,242,246,263;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!c lis p asm'.\n               clause c /\\ lpresproof asm' (CONS c lis) /\\ p IN c /\\ ~~ p IN C\n               ==> (?c' lis'.\n                        suffix (CONS c lis) (CONS c' lis') /\\\n                        lpresproof (casm UNION asm') (CONS c' lis') /\\\n                        c' SUBSET resolve p c C)")),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,246,264;
                      ~(q IN D)
                      ==> (?c' lis'.
                               suffix (CONS D middle) (CONS c' lis') /\
                               suffix (CONS A main) (CONS c' lis') /\
                               lpresproof
                               ((basm UNION casm) UNION aasm)
                               (CONS c' lis') /\
                               c' SUBSET resolve q (resolve p A B) C) [265]
                      proof
                        assume ~(q IN D) [266];
                        lpresproof ((basm UNION casm) UNION aasm)
                        (CONS D middle) [267]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LPRESPROOF_MONO; SUBSET; IN_UNION]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,266;
                        ~(q IN D)
                        ==> (!x.
                                 x IN D
                                 ==> x IN A /\ ~(x = p) \/
                                     x IN B /\ ~(x = ~~ p))
                        ==> (!x.
                                 x IN D
                                 ==> (x IN A /\ ~(x = p) \/
                                      x IN B /\ ~(x = ~~ p)) /\
                                     ~(x = q) \/
                                     x IN C /\ ~(x = ~~ q)) [268]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243;
                        ~(q IN D)
                        ==> D SUBSET resolve p A B
                        ==> D SUBSET resolve q (resolve p A B) C [269]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; SUBSET; IN_UNION; IN_DELETE]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,268;
                        D SUBSET resolve p A B
                        ==> D SUBSET resolve q (resolve p A B) C [270]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(q:form IN D)")),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,266,269;
                        D SUBSET resolve q (resolve p A B) C [271]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "D SUBSET resolve p A B")),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,266,270;
                        lpresproof ((basm UNION casm) UNION aasm)
                        (CONS D middle) /\
                        D SUBSET resolve q (resolve p A B) C [272]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,266,267,271;
                        suffix (CONS D middle) (CONS D middle) /\
                        suffix (CONS A main) (CONS D middle) /\
                        lpresproof ((basm UNION casm) UNION aasm)
                        (CONS D middle) /\
                        D SUBSET resolve q (resolve p A B) C [273]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUFFIX_REFL]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,266,272;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "D:form->bool"; parse_term "middle:(form->bool)list"]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,266,273;
                      ?c' lis'.
                          suffix (CONS D middle) (CONS c' lis') /\
                          suffix (CONS A main) (CONS c' lis') /\
                          lpresproof ((basm UNION casm) UNION aasm)
                          (CONS c' lis') /\
                          c' SUBSET resolve q (resolve p A B) C [274]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q:form IN D")),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,245,265;
                      !final E.
                          suffix (CONS D middle) (CONS E final) /\
                          suffix (CONS A main) (CONS E final) /\
                          lpresproof ((basm UNION casm) UNION aasm)
                          (CONS E final) /\
                          E SUBSET resolve q (resolve p A B) C
                          ==> (?c' lis'.
                                   suffix (CONS A main) (CONS c' lis') /\
                                   lpresproof
                                   ((basm UNION casm) UNION aasm)
                                   (CONS c' lis') /\
                                   c' SUBSET
                                   resolve p A (resolve q B C)) [275]
                      proof
                        let final be (form->bool)list;
                        let E be form->bool;
                        E SUBSET resolve q (resolve p A B) C
                        ==> lpresproof ((basm UNION casm) UNION aasm)
                            (CONS E final)
                        ==> suffix (CONS A main) (CONS E final)
                        ==> suffix (CONS D middle) (CONS E final)
                        ==> (?c' lis'.
                                 suffix (CONS A main) (CONS c' lis') /\
                                 lpresproof
                                 ((basm UNION casm) UNION aasm)
                                 (CONS c' lis') /\
                                 c' SUBSET resolve p A (resolve q B C)) [276]
                        proof
                          assume E SUBSET resolve q (resolve p A B) C [277];
                          assume lpresproof
                                 ((basm UNION casm) UNION aasm)
                                 (CONS E final) [278];
                          assume suffix (CONS A main) (CONS E final) [279];
                          assume suffix (CONS D middle) (CONS E final) [280];
                          ~~ p IN E
                          ==> (?c' lis'.
                                   suffix (CONS A main) (CONS c' lis') /\
                                   lpresproof
                                   ((basm UNION casm) UNION aasm)
                                   (CONS c' lis') /\
                                   c' SUBSET
                                   resolve p A (resolve q B C)) [281]
                          proof
                            assume ~~ p IN E [282];
                            CONS A main = CONS E final
                            ==> (?c' lis'.
                                     suffix (CONS A main)
                                     (CONS c' lis') /\
                                     lpresproof
                                     ((basm UNION casm) UNION aasm)
                                     (CONS c' lis') /\
                                     c' SUBSET
                                     resolve p A (resolve q B C)) [283]
                            proof
                              assume CONS A main = CONS E final [284];
                              ~~ p IN A
                              ==> A SUBSET resolve q (resolve p A B) C
                              ==> lpresproof
                                  ((basm UNION casm) UNION aasm)
                                  (CONS A main)
                              ==> suffix (CONS A main) (CONS A main)
                              ==> suffix (CONS D middle) (CONS A main)
                              ==> (?c' lis'.
                                       suffix (CONS A main)
                                       (CONS c' lis') /\
                                       lpresproof
                                       ((basm UNION casm) UNION aasm)
                                       (CONS c' lis') /\
                                       c' SUBSET
                                       resolve p A (resolve q B C)) [285]
                              proof
                                assume ~~ p IN A [286];
                                assume A SUBSET
                                       resolve q (resolve p A B) C [287];
                                assume lpresproof
                                       ((basm UNION casm) UNION aasm)
                                       (CONS A main) [288];
                                assume suffix (CONS A main)
                                       (CONS A main) [289];
                                assume suffix (CONS D middle)
                                       (CONS A main) [290];
                                CONS D middle = CONS A main [291]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUFFIX_ANTISYM]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,290,289,288,287,286;
                                ~~ p IN A
                                ==> A SUBSET
                                    resolve q (resolve p A B) C
                                ==> lpresproof
                                    ((basm UNION casm) UNION aasm)
                                    (CONS A main)
                                ==> suffix (CONS A main) (CONS A main)
                                ==> suffix (CONS A main) (CONS A main)
                                ==> A SUBSET resolve p A B
                                ==> lpresproof (basm UNION aasm)
                                    (CONS A main)
                                ==> (?c' lis'.
                                         suffix (CONS A main)
                                         (CONS c' lis') /\
                                         lpresproof
                                         ((basm UNION casm) UNION aasm)
                                         (CONS c' lis') /\
                                         c' SUBSET
                                         resolve p A (resolve q B C)) [292]
                                proof
                                  assume ~~ p IN A [293];
                                  assume A SUBSET
                                         resolve q (resolve p A B) C [294];
                                  assume lpresproof
                                         ((basm UNION casm) UNION aasm)
                                         (CONS A main) [295];
                                  assume suffix (CONS A main)
                                         (CONS A main) [296];
                                  assume suffix (CONS A main)
                                         (CONS A main) [297];
                                  assume A SUBSET resolve p A B [298];
                                  assume lpresproof (basm UNION aasm)
                                         (CONS A main) [299];
                                  (!x.
                                       x IN A
                                       ==> (x IN A /\ ~(x = p) \/
                                            x IN B /\ ~(x = ~~ p)) /\
                                           ~(x = q) \/
                                           x IN C /\ ~(x = ~~ q))
                                  ==> (!x.
                                           x IN A
                                           ==> x IN A /\ ~(x = p) \/
                                               x IN B /\ ~(x = ~~ p))
                                  ==> (!x.
                                           x IN A
                                           ==> x IN A /\ ~(x = p) \/
                                               (x IN B /\ ~(x = q) \/
                                                x IN C /\ ~(x = ~~ q)) /\
                                               ~(x = ~~ p)) [300]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,297,299,297,297,295,293;
                                  A SUBSET resolve q (resolve p A B) C
                                  ==> A SUBSET resolve p A B
                                  ==> A SUBSET
                                      resolve p A (resolve q B C) [301]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; resolve; IN_UNION; IN_DELETE]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,297,299,297,297,295,293,300;
                                  A SUBSET resolve p A B
                                  ==> A SUBSET
                                      resolve p A (resolve q B C) [302]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "A SUBSET resolve q (resolve p A B) C")),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,297,299,297,297,295,294,293,301;
                                  A SUBSET resolve p A (resolve q B C) [303]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "A SUBSET resolve p A B")),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,297,299,298,297,297,295,294,293,302;
                                  suffix (CONS A main) (CONS A main) /\
                                  lpresproof
                                  ((basm UNION casm) UNION aasm)
                                  (CONS A main) /\
                                  A SUBSET resolve p A (resolve q B C) [304]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,297,299,298,297,297,295,294,293,303;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "A:form->bool"; parse_term "main:(form->bool)list"]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,297,299,298,297,297,295,294,293,304;
                                D = A /\ middle = main
                                ==> (?c' lis'.
                                         suffix (CONS A main)
                                         (CONS c' lis') /\
                                         lpresproof
                                         ((basm UNION casm) UNION aasm)
                                         (CONS c' lis') /\
                                         c' SUBSET
                                         resolve p A (resolve q B C)) [305]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,290,289,288,287,286,292;
                                CONS D middle = CONS A main
                                ==> (?c' lis'.
                                         suffix (CONS A main)
                                         (CONS c' lis') /\
                                         lpresproof
                                         ((basm UNION casm) UNION aasm)
                                         (CONS c' lis') /\
                                         c' SUBSET
                                         resolve p A (resolve q B C)) [306]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONS_11]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,290,289,288,287,286,305;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "CONS (D:form->bool) middle = CONS A main") MP_TAC),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,290,289,288,287,286,291,306;
                              A = E /\ main = final
                              ==> (?c' lis'.
                                       suffix (CONS A main)
                                       (CONS c' lis') /\
                                       lpresproof
                                       ((basm UNION casm) UNION aasm)
                                       (CONS c' lis') /\
                                       c' SUBSET
                                       resolve p A (resolve q B C)) [307]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) SUBST_ALL_TAC SYM))),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,285;
                              CONS A main = CONS E final
                              ==> (?c' lis'.
                                       suffix (CONS A main)
                                       (CONS c' lis') /\
                                       lpresproof
                                       ((basm UNION casm) UNION aasm)
                                       (CONS c' lis') /\
                                       c' SUBSET
                                       resolve p A (resolve q B C)) [308]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONS_11]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,307;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "CONS (A:form->bool) main = CONS E final")),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,284,308;
                            ~(CONS A main = CONS E final)
                            ==> (?c' lis'.
                                     suffix (CONS A main)
                                     (CONS c' lis') /\
                                     lpresproof
                                     ((basm UNION casm) UNION aasm)
                                     (CONS c' lis') /\
                                     c' SUBSET
                                     resolve p A (resolve q B C)) [309]
                            proof
                              assume ~(CONS A main = CONS E final) [310];
                              suffix (CONS A main)
                              (CONS (resolve (~~ p) E A)
                              (CONS E final)) [311]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [suffix]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310;
                              suffix (CONS A main) final
                              ==> MEM A final [312]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [SUFFIX_MEM]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,278,277,282,310;
                              suffix (CONS A main) (CONS E final)
                              ==> MEM A final [313]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [suffix]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,278,277,282,310,312;
                              MEM A final [314]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "suffix (CONS (A:form->bool) main) (CONS E final)")),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310,313;
                              A IN (basm UNION casm) UNION aasm \/
                              MEM A final [315]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310,314;
                              literal p [316]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310;
                              ~~ (~~ p) = p [317]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NEGATE_NEGATE),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310,316;
                              ~~ (~~ p) IN A [318]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "~~(~~p) = p") (fun th -> ASM_REWRITE_TAC [th])),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310,317;
                              (A IN (basm UNION casm) UNION aasm \/
                               MEM A final) /\
                              ~~ (~~ p) IN A [319]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310,315,318;
                              lpresproof ((basm UNION casm) UNION aasm)
                              (CONS E final) /\
                              (A IN (basm UNION casm) UNION aasm \/
                               MEM A final) /\
                              ~~ p IN E /\
                              ~~ (~~ p) IN A [320]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310,319;
                              lpresproof ((basm UNION casm) UNION aasm)
                              (CONS (resolve (~~ p) E A)
                              (CONS E final)) [321]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL lpresproof_RULES))),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310,320;
                              ~~ (~~ p) = p /\ ~~ (~~ q) = q [322]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_NEGATE; clause]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310;
                              ~~ p IN B
                              ==> ~~ p IN B /\ ~(~~ p = q) \/
                                  ~~ p IN C /\ ~(~~ p = ~~ q)
                              ==> p IN A
                              ==> ~~ q IN C
                              ==> q IN B
                              ==> ~(p = q)
                              ==> ~(p = ~~ q)
                              ==> (!x.
                                       x IN E
                                       ==> (x IN A /\ ~(x = p) \/
                                            x IN B /\ ~(x = ~~ p)) /\
                                           ~(x = q) \/
                                           x IN C /\ ~(x = ~~ q))
                              ==> ~~ p IN E
                              ==> ~~ (~~ p) = p /\ ~~ (~~ q) = q
                              ==> (!x.
                                       x IN E /\ ~(x = ~~ p) \/
                                       x IN A /\ ~(x = ~~ (~~ p))
                                       ==> x IN A /\ ~(x = p) \/
                                           (x IN B /\ ~(x = q) \/
                                            x IN C /\ ~(x = ~~ q)) /\
                                           ~(x = ~~ p)) [323]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),125,122,121,118,117,116,115,113,112,111,244,243,242,280,279,278,310;
                              ~~ p IN B
                              ==> ~~ p IN resolve q B C
                              ==> p IN A
                              ==> ~~ q IN C
                              ==> q IN B
                              ==> ~(p = q)
                              ==> ~(p = ~~ q)
                              ==> E SUBSET resolve q (resolve p A B) C
                              ==> ~~ p IN E
                              ==> ~~ (~~ p) = p /\ ~~ (~~ q) = q
                              ==> resolve (~~ p) E A SUBSET
                                  resolve p A (resolve q B C) [324]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; IN_UNION; IN_DELETE; SUBSET]),125,122,121,118,117,116,115,113,112,111,244,243,242,280,279,278,310,323;
                              ~~ (~~ p) = p /\ ~~ (~~ q) = q
                              ==> resolve (~~ p) E A SUBSET
                                  resolve p A (resolve q B C) [325]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "~~ p IN E";
  parse_term "E SUBSET resolve q (resolve p A B) C";
  parse_term "~(p = ~~ q)";
  parse_term "~(p:form = q)";
  parse_term "q:form IN B";
  parse_term "~~q IN C";
  parse_term "p:form IN A";
  parse_term "~~p IN resolve q B C";
  parse_term "~~p IN B"]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310,324;
                              resolve (~~ p) E A SUBSET
                              resolve p A (resolve q B C) [326]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(~~(~~p) = p) /\\ (~~(~~q) = q)") MP_TAC),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310,322,325;
                              suffix (CONS A main)
                              (CONS (resolve (~~ p) E A)
                              (CONS E final)) /\
                              lpresproof ((basm UNION casm) UNION aasm)
                              (CONS (resolve (~~ p) E A)
                              (CONS E final)) /\
                              resolve (~~ p) E A SUBSET
                              resolve p A (resolve q B C) [327]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310,311,321,326;
                              ?lis'.
                                  suffix (CONS A main)
                                  (CONS (resolve (~~ p) E A) lis') /\
                                  lpresproof
                                  ((basm UNION casm) UNION aasm)
                                  (CONS (resolve (~~ p) E A) lis') /\
                                  resolve (~~ p) E A SUBSET
                                  resolve p A (resolve q B C) [328]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CONS (E:form->bool) final")),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310,327;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "resolve (~~p) E A")),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,310,328;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "CONS (A:form->bool) main = CONS E final")),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,282,283,309;
                          ~(~~ p IN E)
                          ==> (?c' lis'.
                                   suffix (CONS A main) (CONS c' lis') /\
                                   lpresproof
                                   ((basm UNION casm) UNION aasm)
                                   (CONS c' lis') /\
                                   c' SUBSET
                                   resolve p A (resolve q B C)) [329]
                          proof
                            assume ~(~~ p IN E) [330];
                            ~~ p IN B
                            ==> ~~ p IN B /\ ~(~~ p = q) \/
                                ~~ p IN C /\ ~(~~ p = ~~ q)
                            ==> ~~ q IN C
                            ==> q IN B
                            ==> ~(p = q)
                            ==> ~(p = ~~ q)
                            ==> ~(~~ p IN E)
                            ==> (!x.
                                     x IN E
                                     ==> (x IN A /\ ~(x = p) \/
                                          x IN B /\ ~(x = ~~ p)) /\
                                         ~(x = q) \/
                                         x IN C /\ ~(x = ~~ q))
                            ==> (!x.
                                     x IN E
                                     ==> x IN A /\ ~(x = p) \/
                                         (x IN B /\ ~(x = q) \/
                                          x IN C /\ ~(x = ~~ q)) /\
                                         ~(x = ~~ p)) [331]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),125,123,122,121,118,117,116,115,113,112,111,244,243,242,280,279,278;
                            ~~ p IN B
                            ==> ~~ p IN resolve q B C
                            ==> ~~ q IN C
                            ==> q IN B
                            ==> ~(p = q)
                            ==> ~(p = ~~ q)
                            ==> ~(~~ p IN E)
                            ==> E SUBSET resolve q (resolve p A B) C
                            ==> E SUBSET resolve p A (resolve q B C) [332]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; IN_UNION; IN_DELETE; SUBSET]),125,123,122,121,118,117,116,115,113,112,111,244,243,242,280,279,278,331;
                            E SUBSET resolve p A (resolve q B C) [333]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "E SUBSET resolve q (resolve p A B) C";
  parse_term "~(~~ p IN E)";
  parse_term "~(p = ~~ q)";
  parse_term "~(p:form = q)";
  parse_term "q:form IN B";
  parse_term "~~q IN C";
  parse_term "~~p IN resolve q B C";
  parse_term "~~p IN B"]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,330,332;
                            suffix (CONS A main) (CONS E final) /\
                            lpresproof ((basm UNION casm) UNION aasm)
                            (CONS E final) /\
                            E SUBSET resolve p A (resolve q B C) [334]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,330,333;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "E:form->bool"; parse_term "final:(form->bool)list"]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,330,334;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "~~p IN E")),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,280,279,278,277,281,329;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,276;
                      !c' lis'.
                          suffix (CONS D middle) (CONS c' lis') /\
                          suffix (CONS A main) (CONS c' lis') /\
                          lpresproof ((basm UNION casm) UNION aasm)
                          (CONS c' lis') /\
                          c' SUBSET resolve q (resolve p A B) C
                          ==> (?c' lis'.
                                   suffix (CONS A main) (CONS c' lis') /\
                                   lpresproof
                                   ((basm UNION casm) UNION aasm)
                                   (CONS c' lis') /\
                                   c' SUBSET
                                   resolve p A (resolve q B C)) [335]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "E:form->bool"; parse_term "final:(form->bool)list"]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,275;
                      (?c' lis'.
                           suffix (CONS D middle) (CONS c' lis') /\
                           suffix (CONS A main) (CONS c' lis') /\
                           lpresproof ((basm UNION casm) UNION aasm)
                           (CONS c' lis') /\
                           c' SUBSET resolve q (resolve p A B) C)
                      ==> (?c' lis'.
                               suffix (CONS A main) (CONS c' lis') /\
                               lpresproof
                               ((basm UNION casm) UNION aasm)
                               (CONS c' lis') /\
                               c' SUBSET resolve p A (resolve q B C)) [336]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,335;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?c' lis'.\n       suffix (CONS D middle) (CONS c' lis') /\\\n       suffix (CONS A main) (CONS c' lis') /\\\n       lpresproof ((basm UNION casm) UNION aasm) (CONS c' lis') /\\\n       c' SUBSET resolve q (resolve p A B) C")
  MP_TAC),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,244,243,242,274,336;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,241;
                  !c' lis'.
                      suffix (CONS A main) (CONS c' lis') /\
                      lpresproof (basm UNION aasm) (CONS c' lis') /\
                      c' SUBSET resolve p A B
                      ==> (?c' lis'.
                               suffix (CONS A main) (CONS c' lis') /\
                               lpresproof
                               ((basm UNION casm) UNION aasm)
                               (CONS c' lis') /\
                               c' SUBSET resolve p A (resolve q B C)) [337]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "D:form->bool"; parse_term "middle:(form->bool)list"]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,240;
                  (?c' lis'.
                       suffix (CONS A main) (CONS c' lis') /\
                       lpresproof (basm UNION aasm) (CONS c' lis') /\
                       c' SUBSET resolve p A B)
                  ==> (?c' lis'.
                           suffix (CONS A main) (CONS c' lis') /\
                           lpresproof ((basm UNION casm) UNION aasm)
                           (CONS c' lis') /\
                           c' SUBSET resolve p A (resolve q B C)) [338]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,337;
                  (clause A /\
                   lpresproof aasm (CONS A main) /\
                   p IN A /\
                   ~~ p IN B
                   ==> (?c' lis'.
                            suffix (CONS A main) (CONS c' lis') /\
                            lpresproof (basm UNION aasm) (CONS c' lis') /\
                            c' SUBSET resolve p A B))
                  ==> (?c' lis'.
                           suffix (CONS A main) (CONS c' lis') /\
                           lpresproof ((basm UNION casm) UNION aasm)
                           (CONS c' lis') /\
                           c' SUBSET resolve p A (resolve q B C)) [339]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,338;
                  (!c lis p asm'.
                       clause c /\
                       lpresproof asm' (CONS c lis) /\
                       p IN c /\
                       ~~ p IN B
                       ==> (?c' lis'.
                                suffix (CONS c lis) (CONS c' lis') /\
                                lpresproof (basm UNION asm')
                                (CONS c' lis') /\
                                c' SUBSET resolve p c B))
                  ==> (?c' lis'.
                           suffix (CONS A main) (CONS c' lis') /\
                           lpresproof ((basm UNION casm) UNION aasm)
                           (CONS c' lis') /\
                           c' SUBSET resolve p A (resolve q B C)) [340]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "A:form->bool";
        parse_term "main:(form->bool)list";
        parse_term "p:form";
        parse_term "aasm:(form->bool)->bool"]))),126,125,124,123,122,121,120,119,118,117,116,115,113,112,111,173,239,339;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!c lis p asm'.\n           clause c /\\ lpresproof asm' (CONS c lis) /\\ p IN c /\\ ~~ p IN B\n           ==> (?c' lis'.\n                    suffix (CONS c lis) (CONS c' lis') /\\\n                    lpresproof (basm UNION asm') (CONS c' lis') /\\\n                    c' SUBSET resolve p c B)")),126,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,173,239,340;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = ~~q")),126,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,173,174,238;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p:form = q")),126,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,127,172;
          qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),110;
          !p q basm B casm C main aasm A.
              ~~ p IN B
              ==> literal q
              ==> ~~ p IN resolve q B C /\
                  p IN A /\
                  lpresproof aasm (CONS A main) /\
                  clause A /\
                  ~~ q IN C /\
                  q IN B /\
                  (!c lis p asm'.
                       clause c /\
                       lpresproof asm' (CONS c lis) /\
                       p IN c /\
                       ~~ p IN C
                       ==> (?c' lis'.
                                suffix (CONS c lis) (CONS c' lis') /\
                                lpresproof (casm UNION asm')
                                (CONS c' lis') /\
                                c' SUBSET resolve p c C)) /\
                  (!c.
                       c IN casm
                       ==> (?cl' lis.
                                lpresproof casm (CONS cl' lis) /\
                                cl' SUBSET C /\
                                LAST (CONS cl' lis) = c)) /\
                  clause C /\
                  (!c. c IN casm ==> clause c) /\
                  (!c lis p asm'.
                       clause c /\
                       lpresproof asm' (CONS c lis) /\
                       p IN c /\
                       ~~ p IN B
                       ==> (?c' lis'.
                                suffix (CONS c lis) (CONS c' lis') /\
                                lpresproof (basm UNION asm')
                                (CONS c' lis') /\
                                c' SUBSET resolve p c B)) /\
                  (!c.
                       c IN basm
                       ==> (?cl' lis.
                                lpresproof basm (CONS cl' lis) /\
                                cl' SUBSET B /\
                                LAST (CONS cl' lis) = c)) /\
                  clause B /\
                  (!c. c IN basm ==> clause c)
              ==> (?c' lis'.
                       suffix (CONS A main) (CONS c' lis') /\
                       lpresproof ((basm UNION casm) UNION aasm)
                       (CONS c' lis') /\
                       c' SUBSET resolve p A (resolve q B C)) [341] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "p:form";
  parse_term "q:form";
  parse_term "basm:(form->bool)->bool";
  parse_term "B:form->bool";
  parse_term "casm:(form->bool)->bool";
  parse_term "C:form->bool";
  parse_term "main:(form->bool)list";
  parse_term "aasm:(form->bool)->bool";
  parse_term "A:form->bool"]),109;
          (!p q basm B casm C main aasm A.
               literal q
               ==> (~~ p IN resolve q B C /\
                    p IN A /\
                    lpresproof aasm (CONS A main) /\
                    clause A /\
                    ~~ q IN C /\
                    q IN B /\
                    (!c lis p asm'.
                         clause c /\
                         lpresproof asm' (CONS c lis) /\
                         p IN c /\
                         ~~ p IN C
                         ==> (?c' lis'.
                                  suffix (CONS c lis) (CONS c' lis') /\
                                  lpresproof (casm UNION asm')
                                  (CONS c' lis') /\
                                  c' SUBSET resolve p c C)) /\
                    (!c.
                         c IN casm
                         ==> (?cl' lis.
                                  lpresproof casm (CONS cl' lis) /\
                                  cl' SUBSET C /\
                                  LAST (CONS cl' lis) = c)) /\
                    clause C /\
                    (!c. c IN casm ==> clause c) /\
                    (!c lis p asm'.
                         clause c /\
                         lpresproof asm' (CONS c lis) /\
                         p IN c /\
                         ~~ p IN B
                         ==> (?c' lis'.
                                  suffix (CONS c lis) (CONS c' lis') /\
                                  lpresproof (basm UNION asm')
                                  (CONS c' lis') /\
                                  c' SUBSET resolve p c B)) /\
                    (!c.
                         c IN basm
                         ==> (?cl' lis.
                                  lpresproof basm (CONS cl' lis) /\
                                  cl' SUBSET B /\
                                  LAST (CONS cl' lis) = c)) /\
                    clause B /\
                    (!c. c IN basm ==> clause c)
                    ==> (?c' lis'.
                             suffix (CONS A main) (CONS c' lis') /\
                             lpresproof ((basm UNION casm) UNION aasm)
                             (CONS c' lis') /\
                             c' SUBSET resolve p A (resolve q B C))) =
                   (~~ p IN resolve (~~ q) C B /\
                    p IN A /\
                    lpresproof aasm (CONS A main) /\
                    clause A /\
                    ~~ (~~ q) IN B /\
                    ~~ q IN C /\
                    (!c lis p asm'.
                         clause c /\
                         lpresproof asm' (CONS c lis) /\
                         p IN c /\
                         ~~ p IN B
                         ==> (?c' lis'.
                                  suffix (CONS c lis) (CONS c' lis') /\
                                  lpresproof (basm UNION asm')
                                  (CONS c' lis') /\
                                  c' SUBSET resolve p c B)) /\
                    (!c.
                         c IN basm
                         ==> (?cl' lis.
                                  lpresproof basm (CONS cl' lis) /\
                                  cl' SUBSET B /\
                                  LAST (CONS cl' lis) = c)) /\
                    clause B /\
                    (!c. c IN basm ==> clause c) /\
                    (!c lis p asm'.
                         clause c /\
                         lpresproof asm' (CONS c lis) /\
                         p IN c /\
                         ~~ p IN C
                         ==> (?c' lis'.
                                  suffix (CONS c lis) (CONS c' lis') /\
                                  lpresproof (casm UNION asm')
                                  (CONS c' lis') /\
                                  c' SUBSET resolve p c C)) /\
                    (!c.
                         c IN casm
                         ==> (?cl' lis.
                                  lpresproof casm (CONS cl' lis) /\
                                  cl' SUBSET C /\
                                  LAST (CONS cl' lis) = c)) /\
                    clause C /\
                    (!c. c IN casm ==> clause c)
                    ==> (?c' lis'.
                             suffix (CONS A main) (CONS c' lis') /\
                             lpresproof ((casm UNION basm) UNION aasm)
                             (CONS c' lis') /\
                             c' SUBSET resolve p A (resolve (~~ q) C B)))) /\
          (!p q basm B casm C main aasm A.
               ~~ p IN B
               ==> literal q
               ==> ~~ p IN resolve q B C /\
                   p IN A /\
                   lpresproof aasm (CONS A main) /\
                   clause A /\
                   ~~ q IN C /\
                   q IN B /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN C
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (casm UNION asm')
                                 (CONS c' lis') /\
                                 c' SUBSET resolve p c C)) /\
                   (!c.
                        c IN casm
                        ==> (?cl' lis.
                                 lpresproof casm (CONS cl' lis) /\
                                 cl' SUBSET C /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause C /\
                   (!c. c IN casm ==> clause c) /\
                   (!c lis p asm'.
                        clause c /\
                        lpresproof asm' (CONS c lis) /\
                        p IN c /\
                        ~~ p IN B
                        ==> (?c' lis'.
                                 suffix (CONS c lis) (CONS c' lis') /\
                                 lpresproof (basm UNION asm')
                                 (CONS c' lis') /\
                                 c' SUBSET resolve p c B)) /\
                   (!c.
                        c IN basm
                        ==> (?cl' lis.
                                 lpresproof basm (CONS cl' lis) /\
                                 cl' SUBSET B /\
                                 LAST (CONS cl' lis) = c)) /\
                   clause B /\
                   (!c. c IN basm ==> clause c)
               ==> (?c' lis'.
                        suffix (CONS A main) (CONS c' lis') /\
                        lpresproof ((basm UNION casm) UNION aasm)
                        (CONS c' lis') /\
                        c' SUBSET resolve p A (resolve q B C))) [342]
            by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),108,341;
          !p q basm B casm C main aasm A.
              ~~ p IN B \/ ~~ p IN C
              ==> literal q
              ==> ~~ p IN resolve q B C /\
                  p IN A /\
                  lpresproof aasm (CONS A main) /\
                  clause A /\
                  ~~ q IN C /\
                  q IN B /\
                  (!c lis p asm'.
                       clause c /\
                       lpresproof asm' (CONS c lis) /\
                       p IN c /\
                       ~~ p IN C
                       ==> (?c' lis'.
                                suffix (CONS c lis) (CONS c' lis') /\
                                lpresproof (casm UNION asm')
                                (CONS c' lis') /\
                                c' SUBSET resolve p c C)) /\
                  (!c.
                       c IN casm
                       ==> (?cl' lis.
                                lpresproof casm (CONS cl' lis) /\
                                cl' SUBSET C /\
                                LAST (CONS cl' lis) = c)) /\
                  clause C /\
                  (!c. c IN casm ==> clause c) /\
                  (!c lis p asm'.
                       clause c /\
                       lpresproof asm' (CONS c lis) /\
                       p IN c /\
                       ~~ p IN B
                       ==> (?c' lis'.
                                suffix (CONS c lis) (CONS c' lis') /\
                                lpresproof (basm UNION asm')
                                (CONS c' lis') /\
                                c' SUBSET resolve p c B)) /\
                  (!c.
                       c IN basm
                       ==> (?cl' lis.
                                lpresproof basm (CONS cl' lis) /\
                                cl' SUBSET B /\
                                LAST (CONS cl' lis) = c)) /\
                  clause B /\
                  (!c. c IN basm ==> clause c)
              ==> (?c' lis'.
                       suffix (CONS A main) (CONS c' lis') /\
                       lpresproof ((basm UNION casm) UNION aasm)
                       (CONS c' lis') /\
                       c' SUBSET resolve p A (resolve q B C)) [343]
            by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SYMMETRY_LEMMA_2),342;
          ~~ p IN B \/ ~~ p IN C
          ==> literal q
          ==> ~~ p IN resolve q B C /\
              p IN A /\
              lpresproof aasm (CONS A main) /\
              clause A /\
              ~~ q IN C /\
              q IN B /\
              (!c lis p asm'.
                   clause c /\
                   lpresproof asm' (CONS c lis) /\
                   p IN c /\
                   ~~ p IN C
                   ==> (?c' lis'.
                            suffix (CONS c lis) (CONS c' lis') /\
                            lpresproof (casm UNION asm') (CONS c' lis') /\
                            c' SUBSET resolve p c C)) /\
              (!c.
                   c IN casm
                   ==> (?cl' lis.
                            lpresproof casm (CONS cl' lis) /\
                            cl' SUBSET C /\
                            LAST (CONS cl' lis) = c)) /\
              clause C /\
              (!c. c IN casm ==> clause c) /\
              (!c lis p asm'.
                   clause c /\
                   lpresproof asm' (CONS c lis) /\
                   p IN c /\
                   ~~ p IN B
                   ==> (?c' lis'.
                            suffix (CONS c lis) (CONS c' lis') /\
                            lpresproof (basm UNION asm') (CONS c' lis') /\
                            c' SUBSET resolve p c B)) /\
              (!c.
                   c IN basm
                   ==> (?cl' lis.
                            lpresproof basm (CONS cl' lis) /\
                            cl' SUBSET B /\
                            LAST (CONS cl' lis) = c)) /\
              clause B /\
              (!c. c IN basm ==> clause c)
          ==> (?c' lis'.
                   suffix (CONS A main) (CONS c' lis') /\
                   lpresproof ((basm UNION casm) UNION aasm)
                   (CONS c' lis') /\
                   c' SUBSET resolve p A (resolve q B C)) [344] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s))
  [parse_term "A:form->bool";
  parse_term "aasm:(form->bool)->bool";
  parse_term "main:(form->bool)list";
  parse_term "C:form->bool";
  parse_term "casm:(form->bool)->bool";
  parse_term "B:form->bool";
  parse_term "basm:(form->bool)->bool";
  parse_term "q:form";
  parse_term "p:form"]),343;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~~p IN B \\/ ~~p IN C")
  (fun th1 ->
     thenl_
       (SUBGOAL_THEN (parse_term "literal q")
          (fun th2 ->
             then_
               (then_ (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ)))
                  (MP_TAC th2)) (MP_TAC th1)))
       [ASM_MESON_TAC [clause]; ALL_TAC])),33,32,31,30,29,28,27,26,25,24,102,101,100,99,105,344;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),33,32,31,30,29,28,27,26,25,24,98;
      !c lis p' asm'.
          clause c /\
          lpresproof asm' (CONS c lis) /\
          p' IN c /\
          ~~ p' IN resolve q B C
          ==> (?c' lis'.
                   suffix (CONS c lis) (CONS c' lis') /\
                   lpresproof ((basm UNION casm) UNION asm')
                   (CONS c' lis') /\
                   c' SUBSET resolve p' c (resolve q B C)) [345]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "A:form->bool";
  parse_term "main:(form->bool)list";
  parse_term "p:form";
  parse_term "aasm:(form->bool)->bool"]),33,32,31,30,29,28,27,26,25,24,97;
      (!c. c IN basm UNION casm ==> clause c) /\
      (!c.
           c IN basm UNION casm
           ==> (?cl' lis.
                    lpresproof (basm UNION casm) (CONS cl' lis) /\
                    cl' SUBSET resolve q B C /\
                    LAST (CONS cl' lis) = c)) /\
      (!c lis p' asm'.
           clause c /\
           lpresproof asm' (CONS c lis) /\
           p' IN c /\
           ~~ p' IN resolve q B C
           ==> (?c' lis'.
                    suffix (CONS c lis) (CONS c' lis') /\
                    lpresproof ((basm UNION casm) UNION asm')
                    (CONS c' lis') /\
                    c' SUBSET resolve p' c (resolve q B C))) [346]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),33,32,31,30,29,28,27,26,25,24,34,96,345;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [Miz3_import_facts.get "@binding:Logic/linear.ml:9:4:RESOLVE_CLAUSE:0"]),33,32,31,30,29,28,27,26,25,24,346;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),23;
  !p asm1 asm2 c1 c2.
      ((!c. c IN asm1 ==> clause c) /\
       clause c1 /\
       (!c.
            c IN asm1
            ==> (?cl' lis.
                     lpresproof asm1 (CONS cl' lis) /\
                     cl' SUBSET c1 /\
                     LAST (CONS cl' lis) = c)) /\
       (!c lis p asm'.
            clause c /\
            lpresproof asm' (CONS c lis) /\
            p IN c /\
            ~~ p IN c1
            ==> (?c' lis'.
                     suffix (CONS c lis) (CONS c' lis') /\
                     lpresproof (asm1 UNION asm') (CONS c' lis') /\
                     c' SUBSET resolve p c c1))) /\
      ((!c. c IN asm2 ==> clause c) /\
       clause c2 /\
       (!c.
            c IN asm2
            ==> (?cl' lis.
                     lpresproof asm2 (CONS cl' lis) /\
                     cl' SUBSET c2 /\
                     LAST (CONS cl' lis) = c)) /\
       (!c lis p asm'.
            clause c /\
            lpresproof asm' (CONS c lis) /\
            p IN c /\
            ~~ p IN c2
            ==> (?c' lis'.
                     suffix (CONS c lis) (CONS c' lis') /\
                     lpresproof (asm2 UNION asm') (CONS c' lis') /\
                     c' SUBSET resolve p c c2))) /\
      p IN c1 /\
      ~~ p IN c2
      ==> (!c. c IN asm1 UNION asm2 ==> clause c) /\
          clause (resolve p c1 c2) /\
          (!c.
               c IN asm1 UNION asm2
               ==> (?cl' lis.
                        lpresproof (asm1 UNION asm2) (CONS cl' lis) /\
                        cl' SUBSET resolve p c1 c2 /\
                        LAST (CONS cl' lis) = c)) /\
          (!c lis p' asm'.
               clause c /\
               lpresproof asm' (CONS c lis) /\
               p' IN c /\
               ~~ p' IN resolve p c1 c2
               ==> (?c' lis'.
                        suffix (CONS c lis) (CONS c' lis') /\
                        lpresproof ((asm1 UNION asm2) UNION asm')
                        (CONS c' lis') /\
                        c' SUBSET resolve p' c (resolve p c1 c2))) [347] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "q:form";
  parse_term "basm:(form->bool)->bool";
  parse_term "casm:(form->bool)->bool";
  parse_term "B:form->bool";
  parse_term "C:form->bool"]),22;
  (!c.
       clause c
       ==> (!c'. c' IN {c} ==> clause c') /\
           clause c /\
           (!c'.
                c' IN {c}
                ==> (?cl' lis.
                         lpresproof {c} (CONS cl' lis) /\
                         cl' SUBSET c /\
                         LAST (CONS cl' lis) = c')) /\
           (!c' lis p asm'.
                clause c' /\
                lpresproof asm' (CONS c' lis) /\
                p IN c' /\
                ~~ p IN c
                ==> (?c'' lis'.
                         suffix (CONS c' lis) (CONS c'' lis') /\
                         lpresproof ({c} UNION asm') (CONS c'' lis') /\
                         c'' SUBSET resolve p c' c))) /\
  (!p asm1 asm2 c1 c2.
       ((!c. c IN asm1 ==> clause c) /\
        clause c1 /\
        (!c.
             c IN asm1
             ==> (?cl' lis.
                      lpresproof asm1 (CONS cl' lis) /\
                      cl' SUBSET c1 /\
                      LAST (CONS cl' lis) = c)) /\
        (!c lis p asm'.
             clause c /\
             lpresproof asm' (CONS c lis) /\
             p IN c /\
             ~~ p IN c1
             ==> (?c' lis'.
                      suffix (CONS c lis) (CONS c' lis') /\
                      lpresproof (asm1 UNION asm') (CONS c' lis') /\
                      c' SUBSET resolve p c c1))) /\
       ((!c. c IN asm2 ==> clause c) /\
        clause c2 /\
        (!c.
             c IN asm2
             ==> (?cl' lis.
                      lpresproof asm2 (CONS cl' lis) /\
                      cl' SUBSET c2 /\
                      LAST (CONS cl' lis) = c)) /\
        (!c lis p asm'.
             clause c /\
             lpresproof asm' (CONS c lis) /\
             p IN c /\
             ~~ p IN c2
             ==> (?c' lis'.
                      suffix (CONS c lis) (CONS c' lis') /\
                      lpresproof (asm2 UNION asm') (CONS c' lis') /\
                      c' SUBSET resolve p c c2))) /\
       p IN c1 /\
       ~~ p IN c2
       ==> (!c. c IN asm1 UNION asm2 ==> clause c) /\
           clause (resolve p c1 c2) /\
           (!c.
                c IN asm1 UNION asm2
                ==> (?cl' lis.
                         lpresproof (asm1 UNION asm2) (CONS cl' lis) /\
                         cl' SUBSET resolve p c1 c2 /\
                         LAST (CONS cl' lis) = c)) /\
           (!c lis p' asm'.
                clause c /\
                lpresproof asm' (CONS c lis) /\
                p' IN c /\
                ~~ p' IN resolve p c1 c2
                ==> (?c' lis'.
                         suffix (CONS c lis) (CONS c' lis') /\
                         lpresproof ((asm1 UNION asm2) UNION asm')
                         (CONS c' lis') /\
                         c' SUBSET resolve p' c (resolve p c1 c2)))) [348]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),21,347;
  !asm cl.
      ppresproof asm cl
      ==> (!c. c IN asm ==> clause c) /\
          clause cl /\
          (!c.
               c IN asm
               ==> (?cl' lis.
                        lpresproof asm (CONS cl' lis) /\
                        cl' SUBSET cl /\
                        LAST (CONS cl' lis) = c)) /\
          (!c lis p asm'.
               clause c /\
               lpresproof asm' (CONS c lis) /\
               p IN c /\
               ~~ p IN cl
               ==> (?c' lis'.
                        suffix (CONS c lis) (CONS c' lis') /\
                        lpresproof (asm UNION asm') (CONS c' lis') /\
                        c' SUBSET resolve p c cl)) [349]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ppresproof_INDUCT),348;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!asm cl. ppresproof asm cl\n             ==> (!c. c IN asm ==> clause c) /\\ clause cl /\\\n                 (!c. c IN asm\n                      ==> ?cl' lis. lpresproof asm (CONS cl' lis) /\\\n                                    cl' SUBSET cl /\\\n                                    (LAST (CONS cl' lis) = c)) /\\\n                 (!c lis p asm'.\n                        clause c /\\\n                        lpresproof asm' (CONS c lis) /\\ p IN c /\\ ~~p IN cl\n                        ==> ?c' lis'. suffix (CONS c lis) (CONS c' lis') /\\\n                                      lpresproof (asm UNION asm')\n                                                 (CONS c' lis') /\\\n                                      c' SUBSET (resolve p c cl))")
  (fun th -> SIMP_TAC [th])),349;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Linear resolution at the first order level.                               *)
(* ------------------------------------------------------------------------- *)

let lresproof_RULES,lresproof_INDUCT,lresproof_CASES =
  new_inductive_definition
   `(!cl. cl IN hyps ==> lresproof hyps [cl]) /\
    (!c1 c2 lis cl.
        lresproof hyps (CONS c1 lis) /\ (c2 IN hyps \/ MEM c2 lis) /\
        isaresolvent cl (c1,c2)
        ==> lresproof hyps (CONS cl (CONS c1 lis)))`;;

(* ------------------------------------------------------------------------- *)
(* Completeness of linear resolution.                                        *)
(* ------------------------------------------------------------------------- *)

let ALL2_BUTLAST = Miz3_inline.prove
 (`!P:(A->A->bool) l1 l2.
       ~(l1 = []) /\ ALL2 P l1 l2 ==> P (LAST l1) (LAST l2)`,
  ("@binding:Logic/linear.ml:551:4:ALL2_BUTLAST:0", {miz|(!(P :A->A->bool).
 !l1 l2. ~(l1 = []) /\ ALL2 P l1 l2 ==> P (LAST l1) (LAST l2)) [1]
proof
  let P be A->A->bool;
  !l2.
      ~(([] :(A)list) = ([] :(A)list)) /\ ALL2 P ([] :(A)list) l2
      ==> P (LAST ([] :(A)list)) (LAST l2) [2]
    by REWRITE_TAC [NOT_CONS_NIL];
  !h t.
      (!l2. ~(t = []) /\ ALL2 P t l2 ==> P (LAST t) (LAST l2))
      ==> (!l2.
               ~(CONS h t = []) /\ ALL2 P (CONS h t) l2
               ==> P (LAST (CONS h t)) (LAST l2)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !l2. ~(t = []) /\ ALL2 P t l2 ==> P (LAST t) (LAST l2) [4];
    ALL2 P (CONS h t) [] ==> P (LAST (CONS h t)) (LAST []) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ALL2]),4;
    !h' t'.
    (ALL2 P (CONS h t) t' ==> P (LAST (CONS h t)) (LAST t'))
    ==> ALL2 P (CONS h t) (CONS h' t')
    ==> P (LAST (CONS h t)) (LAST (CONS h' t')) [6]
    proof
      let h' be A;
      let t' be (A)list;
      assume ALL2 P (CONS h t) t' ==> P (LAST (CONS h t)) (LAST t') [7];
      t = []
      ==> P h h' /\ ALL2 P t t'
      ==> P (if t = [] then h else LAST t)
          (if t' = [] then h' else LAST t') [8]
      proof
        assume (t = []) [9];
        P h h' /\ ALL2 P ([] :(A)list) ([] :(A)list)
        ==> P h
            (if ([] :(A)list) = ([] :(A)list)
             then h'
             else LAST ([] :(A)list)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ALL2; NOT_CONS_NIL]),4,7,9;
        !h'' t''.
            (P h h' /\ ALL2 P [] t''
             ==> P h (if t'' = [] then h' else LAST t''))
            ==> P h h' /\ ALL2 P [] (CONS h'' t'')
            ==> P h
                (if CONS h'' t'' = [] then h' else LAST (CONS h'' t'')) [11]
        proof
          let h'' be A;
          let t'' be (A)list;
          assume P h h' /\ ALL2 P [] t''
                 ==> P h (if t'' = [] then h' else LAST t'') [12];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [ALL2; NOT_CONS_NIL]),4,7,9,12;
        !t'.
            P h h' /\ ALL2 P [] t'
            ==> P h (if t' = [] then h' else LAST t') [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),4,7,9,10,11;
        P h h' /\ ALL2 P [] t'
        ==> P h (if t' = [] then h' else LAST t') [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "t':A list"), (parse_term "t':A list"))),4,7,9,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,9,14;
      ~(t = [])
      ==> P h h' /\ ALL2 P t t'
      ==> P (if t = [] then h else LAST t)
          (if t' = [] then h' else LAST t') [15]
      proof
        assume ~(t = []) [16];
        t' = [] ==> P h h' /\ ALL2 P t t' ==> P (LAST t) h' [17]
        proof
          assume (t' = []) [18];
          ~(([] :(A)list) = ([] :(A)list))
          ==> P h h' /\ ALL2 P ([] :(A)list) ([] :(A)list)
          ==> P (LAST ([] :(A)list)) h' [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ALL2; NOT_CONS_NIL]),4,7,18;
          !h'' t''.
              (~(t'' = [])
               ==> P h h' /\ ALL2 P t'' []
               ==> P (LAST t'') h')
              ==> ~(CONS h'' t'' = [])
              ==> P h h' /\ ALL2 P (CONS h'' t'') []
              ==> P (LAST (CONS h'' t'')) h' [20]
          proof
            let h'' be A;
            let t'' be (A)list;
            assume ~(t'' = [])
                   ==> P h h' /\ ALL2 P t'' []
                   ==> P (LAST t'') h' [21];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [ALL2; NOT_CONS_NIL]),4,7,18,21;
          !t. ~(t = []) ==> P h h' /\ ALL2 P t [] ==> P (LAST t) h' [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),4,7,18,19,20;
          ~(t = []) ==> P h h' /\ ALL2 P t [] ==> P (LAST t) h' [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "t:A list"), (parse_term "t:A list"))),4,7,18,22;
          P h h' /\ ALL2 P t [] ==> P (LAST t) h' [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(t:A list = [])")),4,7,16,18,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC []),4,7,16,18,24;
        ~(t' = []) ==> P h h' /\ ALL2 P t t' ==> P (LAST t) (LAST t') [25]
        proof
          assume ~(t' = []) [26];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),4,7,16,26;
        P h h' /\ ALL2 P t t'
        ==> P (LAST t) (if t' = [] then h' else LAST t') [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,7,16,17,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,16,27;
      P h h' /\ ALL2 P t t'
      ==> P (if t = [] then h else LAST t)
          (if t' = [] then h' else LAST t') [28]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "t:A list = []")),4,7,8,15;
      P h h' /\ ALL2 P t t' ==> P (LAST (CONS h t)) (LAST (CONS h' t')) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LAST]),4,7,28;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL2]),4,7,29;
    !l2. ALL2 P (CONS h t) l2 ==> P (LAST (CONS h t)) (LAST l2) [30]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_CONS_NIL]),4,30;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ALL2_MEM = Miz3_inline.prove
 (`!l1 l2. ALL2 P l1 l2 /\ MEM x l1 ==> ?y. MEM y l2 /\ P x y`,
  ("@binding:Logic/linear.ml:566:4:ALL2_MEM:0", {miz|parameter P be ?227055->?227054->bool;
parameter x be ?227055;
!l1 l2. ALL2 P l1 l2 /\ MEM x l1 ==> (?y. MEM y l2 /\ P x y) [1]
proof
  !l2. ALL2 P [] l2 /\ MEM x [] ==> (?y. MEM y l2 /\ P x y) [2]
    by REWRITE_TAC [MEM];
  !h t.
      (!l2. ALL2 P t l2 /\ MEM x t ==> (?y. MEM y l2 /\ P x y))
      ==> (!l2.
               ALL2 P (CONS h t) l2 /\ MEM x (CONS h t)
               ==> (?y. MEM y l2 /\ P x y)) [3]
  proof
    let h be ?227055;
    let t be (?227055)list;
    assume !l2. ALL2 P t l2 /\ MEM x t ==> (?y. MEM y l2 /\ P x y) [4];
    ALL2 P (CONS h t) [] /\ (x = h \/ MEM x t) ==> (?y. MEM y [] /\ P x y) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ALL2; MEM]),4;
    !h' t'.
    (ALL2 P (CONS h t) t' /\ (x = h \/ MEM x t) ==> (?y. MEM y t' /\ P x y))
    ==> ALL2 P (CONS h t) (CONS h' t') /\ (x = h \/ MEM x t)
    ==> (?y. MEM y (CONS h' t') /\ P x y) [6]
    proof
      let h' be ?227054;
      let t' be (?227054)list;
      assume ALL2 P (CONS h t) t' /\ (x = h \/ MEM x t)
             ==> (?y. MEM y t' /\ P x y) [7];
      (P h h' /\ ALL2 P t t') /\ (x = h \/ MEM x t)
      ==> (?y. (y = h' \/ MEM y t') /\ P x y) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL2; MEM]),4,7,8;
    !l2. ALL2 P (CONS h t) l2 /\ (x = h \/ MEM x t) ==> (?y. MEM y l2 /\ P x y) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LRESPROOF_CLAUSE = Miz3_inline.prove
 (`!hyps. (!c. c IN hyps ==> clause c)
          ==> !lis. lresproof hyps lis ==> ALL clause lis`,
  ("@binding:Logic/linear.ml:571:4:LRESPROOF_CLAUSE:0", {miz|forall hyps.
    (forall c. c IN hyps ==> clause c)
    ==> (forall lis. lresproof hyps lis ==> ALL clause lis)
proof
  let hyps be (form->bool)->bool;
  assume forall c. c IN hyps ==> clause c [hyp];
  (forall cl. cl IN hyps ==> ALL clause [cl]) /\
  (forall c1 c2 lis cl.
       ALL clause (CONS c1 lis) /\
       (c2 IN hyps \/ MEM c2 lis) /\
       isaresolvent cl (c1,c2)
       ==> ALL clause (CONS cl (CONS c1 lis))) [sufficient] by (REWRITE_TAC [ALL] THEN ASM_MESON_TAC [ISARESOLVENT_CLAUSE; ALL_MEM]), hyp;
qed by MATCH_MP_TAC lresproof_INDUCT, sufficient;
|miz}));;

let LINEAR_RESOLUTION_COMPLETE = Miz3_inline.prove
 (`(!cl. cl IN hyps ==> clause cl) /\
   ~(?M:(term->bool)#(num->term list->term)#(num->term list->bool).
        interpretation (language(IMAGE interp hyps)) M /\ ~(Dom M = {}) /\
        M satisfies (IMAGE interp hyps))
   ==> ?lis. lresproof hyps (CONS {} lis) /\
             (!p. p IN (LAST (CONS {} lis)) ==> negative p)`,
  ("@binding:Logic/linear.ml:577:4:LINEAR_RESOLUTION_COMPLETE:0", {miz|parameter hyps be (form->bool)->bool;
(!cl. cl IN hyps ==> clause cl) /\
~(?M.
      interpretation (language (IMAGE interp hyps)) M /\
      ~(Dom M = ({} :term->bool)) /\
      M satisfies IMAGE interp hyps)
==> (?lis.
         lresproof hyps (CONS {} lis) /\
         (!p. p IN LAST (CONS {} lis) ==> negative p)) [1]
proof
  ~(?M.
        interpretation (language (IMAGE interp hyps)) M /\
        ~(Dom M = ({} :term->bool)) /\
        M satisfies IMAGE interp hyps)
  ==> (!cl. cl IN hyps ==> clause cl)
  ==> (?lis.
           lresproof hyps (CONS {} lis) /\
           (!p. p IN LAST (CONS {} lis) ==> negative p)) [2]
  proof
    assume ~(?M.
                 (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                 (language (IMAGE interp hyps))
                 M /\
                 ~(Dom M = {}) /\
                 M satisfies IMAGE interp hyps) [3];
    assume !cl. cl IN hyps ==> clause cl [4];
    !p. (?x. p = interp x /\ x IN hyps) ==> qfree p [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [QFREE_INTERP]),4,3;
    !p. p IN IMAGE interp hyps ==> qfree p [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_IMAGE]),4,3,5;
    ~(?d.
    d psatisfies
    {formsubst v' p | (!x. v' x IN herbase (functions (IMAGE interp hyps))) /\
                  p IN IMAGE interp hyps})
    ==> (?lis.
    lresproof hyps (CONS {} lis) /\
    (!p. p IN LAST (CONS {} lis) ==> negative p)) [7]
    proof
      assume ~(?d.
                   d psatisfies
                   {formsubst v' p | (!x.
                                          v' x IN
                                          herbase
                                          (functions
                                          (IMAGE interp hyps))) /\
                                     p IN IMAGE interp hyps}) [8];
      !d.
          (!p.
               p IN
               {interp cl | cl IN
                            {IMAGE (formsubst v') cl | cl,v' | 
                            cl IN
                            hyps}}
               ==> pholds d p)
          ==> d psatisfies
              {formsubst v' p | (!x.
                                     v' x IN
                                     herbase
                                     (functions (IMAGE interp hyps))) /\
                                p IN IMAGE interp hyps} [9]
      proof
        let d be form->bool;
        (!p cl cl' v.
             (cl' IN hyps /\ cl = IMAGE (formsubst v) cl') /\
             p = interp cl
             ==> pholds d (formsubst v (interp cl')))
        ==> (!p v p' x.
                 ((!x. v x IN herbase (functions (IMAGE interp hyps))) /\
                  p' = interp x /\
                  x IN hyps) /\
                 p = formsubst v p'
                 ==> pholds d (formsubst v (interp x))) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,3;
        (!p cl cl' v.
             (cl' IN hyps /\ cl = IMAGE (formsubst v) cl') /\
             p = interp cl
             ==> pholds d (interp (IMAGE (formsubst v) cl')))
        ==> (!p v p' x.
                 ((!x. v x IN herbase (functions (IMAGE interp hyps))) /\
                  p' = interp x /\
                  x IN hyps) /\
                 p = formsubst v p'
                 ==> pholds d (formsubst v (interp x))) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [PHOLDS_INTERP_IMAGE]),4,3,10;
        (!p.
             p IN
             {interp cl | cl IN
                          {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}}
             ==> pholds d p)
        ==> (!p.
                 p IN
                 {formsubst v' p | (!x.
                                        v' x IN
                                        herbase
                                        (functions (IMAGE interp hyps))) /\
                                   p IN IMAGE interp hyps}
                 ==> pholds d p) [12] by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [IN_ELIM_THM;
  LEFT_IMP_EXISTS_THM;
  LEFT_AND_EXISTS_THM;
  RIGHT_AND_EXISTS_THM;
  IN_IMAGE]),4,3,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [psatisfies]),4,3,12;
      !v.
          (!p.
               p IN
               {interp cl | cl IN
                            {IMAGE (formsubst v') cl | cl,v' | 
                            cl IN
                            hyps}}
               ==> pholds v p)
          ==> v psatisfies
              {formsubst v' p | (!x.
                                     v' x IN
                                     herbase
                                     (functions (IMAGE interp hyps))) /\
                                p IN IMAGE interp hyps} [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "d:form->bool")),4,3,9;
      (?v.
           !p.
               p IN
               {interp cl | cl IN
                            {IMAGE (formsubst v') cl | cl,v' | 
                            cl IN
                            hyps}}
               ==> pholds v p)
      ==> (?d.
               d psatisfies
               {formsubst v' p | (!x.
                                      v' x IN
                                      herbase
                                      (functions (IMAGE interp hyps))) /\
                                 p IN IMAGE interp hyps}) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,13;
      ~(?v.
            !p.
                p IN
                {interp cl | cl IN
                             {IMAGE (formsubst v') cl | cl,v' | 
                             cl IN
                             hyps}}
                ==> pholds v p) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC th)
       (MATCH_MP_TAC (TAUT (parse_term "(b ==> a) ==> ~a ==> ~b"))))),4,3,8,14;
      ~psatisfiable
       {interp cl | cl IN
                    {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}} [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [psatisfiable]),4,3,8,15;
      !cl cl' v.
          cl' IN hyps /\ cl = IMAGE (formsubst v) cl'
          ==> clause (IMAGE (formsubst v) cl') [17]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [IMAGE_FORMSUBST_CLAUSE]),4,3,8;
      !cl.
          cl IN {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}
          ==> clause cl [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),4,3,8,17;
      !c.
          (?cl v. cl IN hyps /\ c = IMAGE (formsubst v) cl)
          ==> clause c [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [IMAGE_FORMSUBST_CLAUSE]),4,3,8;
      !c.
          c IN {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}
          ==> clause c [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_ELIM_THM]),4,3,8,19;
      !asm.
          ppresproof asm {}
          ==> asm SUBSET {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}
          ==> (?lis.
                   lresproof hyps (CONS {} lis) /\
                   (!p. p IN LAST (CONS {} lis) ==> negative p)) [21]
      proof
        let asm be (form->bool)->bool;
        assume ppresproof asm {} [22];
        assume asm SUBSET
               {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} [23];
        !sos.
            (!p. p IN sos ==> negative p)
            ==> sos IN asm
            ==> (?lis.
                     lresproof hyps (CONS {} lis) /\
                     (!p. p IN LAST (CONS {} lis) ==> negative p)) [24]
        proof
          let sos be form->bool;
          assume !p. p IN sos ==> negative p [25];
          assume sos IN asm [26];
          !emptyclause.
              (?lis.
                   lpresproof asm (CONS emptyclause lis) /\
                   emptyclause SUBSET {} /\
                   LAST (CONS emptyclause lis) = sos)
              ==> (?lis.
                       lresproof hyps (CONS {} lis) /\
                       (!p. p IN LAST (CONS {} lis) ==> negative p)) [27]
          proof
            let emptyclause be form->bool;
            emptyclause = {}
            ==> (?lis.
                     lpresproof asm (CONS emptyclause lis) /\
                     LAST (CONS emptyclause lis) = sos)
            ==> (?lis.
                     lresproof hyps (CONS {} lis) /\
                     (!p. p IN LAST (CONS {} lis) ==> negative p)) [28]
            proof
              assume emptyclause = {} [29];
              !qlist.
                  LAST (CONS {} qlist) = sos
                  ==> lpresproof asm (CONS {} qlist)
                  ==> (?lis.
                           lresproof hyps (CONS {} lis) /\
                           (!p. p IN LAST (CONS {} lis) ==> negative p)) [30]
              proof
                let qlist be (form->bool)list;
                assume LAST (CONS {} qlist) = sos [31];
                assume lpresproof asm (CONS {} qlist) [32];
                !cl.
                    cl IN asm
                    ==> (!c. MEM c [cl] ==> clause c) /\
                        (?lis.
                             lresproof hyps lis /\
                             ALL2 (instance_of) [cl] lis) [33]
                proof
                  let cl be form->bool;
                  cl IN asm
                  ==> (!c. MEM c [cl] ==> clause c) /\
                      (?lis.
                           lresproof hyps lis /\
                           ALL2 (instance_of) [cl] lis) [34]
                  proof
                    assume cl IN asm [35];
                    (?cl' v.
                         cl' IN hyps /\ cl = IMAGE (formsubst v) cl')
                    ==> clause cl [36]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IMAGE_FORMSUBST_CLAUSE]),4,3,8,22,26,25,29,32,31,35;
                    (cl IN asm
                     ==> cl IN
                         {IMAGE (formsubst v') cl | cl,v' | cl IN hyps})
                    ==> clause cl [37]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; IN_IMAGE]),4,3,8,22,26,25,29,32,31,35,36;
                    (!x.
                         x IN asm
                         ==> x IN
                             {IMAGE (formsubst v') cl | cl,v' | 
                             cl IN
                             hyps})
                    ==> clause cl [38]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "cl:form->bool")))),4,3,8,22,26,25,29,32,31,35,37;
                    asm SUBSET
                    {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}
                    ==> clause cl [39]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),4,3,8,22,26,25,29,32,31,35,38;
                    clause cl [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "asm SUBSET {IMAGE (formsubst v) cl | cl,v | cl IN hyps}")),4,3,8,23,22,26,25,29,32,31,35,39;
                    !c. MEM c [cl] ==> clause c [41]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "clause cl") (fun th -> ASM_MESON_TAC [MEM; th])),4,3,8,23,22,26,25,29,32,31,35,40;
                    !jj cl0.
                        cl0 IN hyps /\ cl = IMAGE (formsubst jj) cl0
                        ==> (?lis.
                                 lresproof hyps lis /\
                                 ALL2 (instance_of) [cl] lis) [42]
                    proof
                      let jj be num->term;
                      let cl0 be form->bool;
                      cl = IMAGE (formsubst jj) cl0
                      ==> cl0 IN hyps
                      ==> (?lis.
                               lresproof hyps lis /\
                               ALL2 (instance_of) [cl] lis) [43]
                      proof
                        assume cl = IMAGE (formsubst jj) cl0 [44];
                        assume cl0 IN hyps [45];
                        ?i.
                            IMAGE (formsubst jj) cl0 =
                            IMAGE (formsubst i) cl0 [46]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),4,3,8,22,26,25,29,32,31,35,45,44;
                        IMAGE (formsubst jj) cl0 instance_of cl0 [47]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [instance_of]),4,3,8,22,26,25,29,32,31,35,45,44,46;
                        (lresproof hyps [cl0] /\
                        ALL2 (instance_of) [cl] [cl0]) [48]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [lresproof_RULES; ALL2]),4,3,8,22,26,25,29,32,31,35,45,44,47;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "[cl0:form->bool]")),4,3,8,22,26,25,29,32,31,35,45,44,48;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,8,22,26,25,29,32,31,35,43;
                    !cl' v.
                        cl' IN hyps /\ cl = IMAGE (formsubst v) cl'
                        ==> (?lis.
                                 lresproof hyps lis /\
                                 ALL2 (instance_of) [cl] lis) [49]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "cl0:form->bool"; parse_term "jj:num->term"]),4,3,8,22,26,25,29,32,31,35,42;
                    (cl IN asm
                     ==> (?cl' v.
                              cl' IN hyps /\
                              cl = IMAGE (formsubst v) cl'))
                    ==> (?lis.
                             lresproof hyps lis /\
                             ALL2 (instance_of) [cl] lis) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,3,8,22,26,25,29,32,31,35,49;
                    (!x.
                         x IN asm
                         ==> (?cl v.
                                  cl IN hyps /\
                                  x = IMAGE (formsubst v) cl))
                    ==> (?lis.
                             lresproof hyps lis /\
                             ALL2 (instance_of) [cl] lis) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "cl:form->bool")))),4,3,8,22,26,25,29,32,31,35,50;
                    asm SUBSET
                    {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}
                    ==> (?lis.
                             lresproof hyps lis /\
                             ALL2 (instance_of) [cl] lis) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),4,3,8,22,26,25,29,32,31,35,51;
                    ?lis.
                        lresproof hyps lis /\
                        ALL2 (instance_of) [cl] lis [53]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "asm SUBSET {IMAGE (formsubst v) cl | cl,v | cl IN hyps}")),4,3,8,23,22,26,25,29,32,31,35,52;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,8,23,22,26,25,29,32,31,35,41,53;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,8,23,22,26,25,29,32,31,34;
                !p B' A' lis'.
                    ((!c. MEM c (CONS A' lis') ==> clause c) /\
                     (?lis''.
                          lresproof hyps lis'' /\
                          ALL2 (instance_of) (CONS A' lis') lis'')) /\
                    (B' IN asm \/ MEM B' lis') /\
                    p IN A' /\
                    ~~ p IN B'
                    ==> (!c.
                             MEM c
                             (CONS (resolve p A' B') (CONS A' lis'))
                             ==> clause c) /\
                        (?lis''.
                             lresproof hyps lis'' /\
                             ALL2 (instance_of)
                             (CONS (resolve p A' B') (CONS A' lis'))
                             lis'') [54]
                proof
                  let p be form;
                  let B' A' be form->bool;
                  let lis' be (form->bool)list;
                  !alist.
                      ~~ p IN B'
                      ==> p IN A'
                      ==> B' IN asm \/ MEM B' lis'
                      ==> ALL2 (instance_of) (CONS A' lis') alist
                      ==> lresproof hyps alist
                      ==> (!c. MEM c (CONS A' lis') ==> clause c)
                      ==> (!c.
                               MEM c
                               (CONS (resolve p A' B') (CONS A' lis'))
                               ==> clause c) /\
                          (?lis''.
                               lresproof hyps lis'' /\
                               ALL2 (instance_of)
                               (CONS (resolve p A' B') (CONS A' lis'))
                               lis'') [55]
                  proof
                    let alist be (form->bool)list;
                    assume ~~ p IN B' [56];
                    assume p IN A' [57];
                    assume B' IN asm \/ MEM B' lis' [58];
                    assume ALL2 (instance_of) (CONS A' lis') alist [59];
                    assume lresproof hyps alist [60];
                    assume !c. MEM c (CONS A' lis') ==> clause c [61];
                    clause A' [62]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM]),4,3,8,23,22,26,25,29,32,31,61,60,59,58,57,56;
                    clause A'
                    ==> (!c.
                             MEM c
                             (CONS (resolve p A' B') (CONS A' lis'))
                             ==> clause c) /\
                        (?lis''.
                             lresproof hyps lis'' /\
                             ALL2 (instance_of)
                             (CONS (resolve p A' B') (CONS A' lis'))
                             lis'') [63]
                    proof
                      assume clause A' [64];
                      B' IN asm ==> clause B' [65]
                      proof
                        assume B' IN asm [66];
                        (?cl v.
                             cl IN hyps /\ B' = IMAGE (formsubst v) cl)
                        ==> clause B' [67]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IMAGE_FORMSUBST_CLAUSE]),4,3,8,22,26,25,29,32,31,61,60,59,57,56,64,66;
                        (B' IN asm
                         ==> B' IN
                             {IMAGE (formsubst v') cl | cl,v' | 
                             cl IN
                             hyps})
                        ==> clause B' [68]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_IMAGE; IN_ELIM_THM]),4,3,8,22,26,25,29,32,31,61,60,59,57,56,64,66,67;
                        (!x.
                             x IN asm
                             ==> x IN
                                 {IMAGE (formsubst v') cl | cl,v' | 
                                 cl IN
                                 hyps})
                        ==> clause B' [69]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "B':form->bool")))),4,3,8,22,26,25,29,32,31,61,60,59,57,56,64,66,68;
                        asm SUBSET
                        {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}
                        ==> clause B' [70]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),4,3,8,22,26,25,29,32,31,61,60,59,57,56,64,66,69;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "asm SUBSET {IMAGE (formsubst v) cl | cl,v | cl IN hyps}")),4,3,8,23,22,26,25,29,32,31,61,60,59,57,56,64,66,70;
                      MEM B' lis' ==> clause B' [71]
                      proof
                        assume MEM B' lis' [72];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM]),4,3,8,23,22,26,25,29,32,31,61,60,59,57,56,64,72;
                      clause B' [73]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),4,3,8,23,22,26,25,29,32,31,61,60,59,58,57,56,64,65,71;
                      clause B'
                      ==> (!c.
                               MEM c
                               (CONS (resolve p A' B') (CONS A' lis'))
                               ==> clause c) /\
                          (?lis''.
                               lresproof hyps lis'' /\
                               ALL2 (instance_of)
                               (CONS (resolve p A' B') (CONS A' lis'))
                               lis'') [74]
                      proof
                        assume clause B' [75];
                        !c.
                            MEM c
                            (CONS (resolve p A' B') (CONS A' lis'))
                            ==> clause c [76]
                        proof
                          let c be form->bool;
                          c = resolve p A' B' \/ MEM c (CONS A' lis')
                          ==> clause c [77]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/linear.ml:9:4:RESOLVE_CLAUSE:0"]),4,3,8,23,22,26,25,29,32,31,61,60,59,58,57,56,64,75;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [MEM]),4,3,8,23,22,26,25,29,32,31,61,60,59,58,57,56,64,75,77;
                        !A lis.
                            (ALL2 (instance_of) (CONS A' lis') lis
                             ==> lresproof hyps lis
                             ==> (?lis''.
                                      lresproof hyps lis'' /\
                                      ALL2 (instance_of)
                                      (CONS (resolve p A' B')
                                      (CONS A' lis'))
                                      lis''))
                            ==> A' instance_of A /\
                                ALL2 (instance_of) lis' lis
                            ==> lresproof hyps (CONS A lis)
                            ==> (?lis''.
                                     lresproof hyps lis'' /\
                                     ALL2 (instance_of)
                                     (CONS (resolve p A' B')
                                     (CONS A' lis'))
                                     lis'') [78]
                        proof
                          let A be form->bool;
                          let lis be (form->bool)list;
                          ALL2 (instance_of) lis' lis
                          ==> A' instance_of A
                          ==> lresproof hyps (CONS A lis)
                          ==> (?lis''.
                                   lresproof hyps lis'' /\
                                   ALL2 (instance_of)
                                   (CONS (resolve p A' B')
                                   (CONS A' lis'))
                                   lis'') [79]
                          proof
                            assume ALL2 (instance_of) lis' lis [80];
                            assume A' instance_of A [81];
                            lresproof hyps (CONS A lis)
                            ==> (?lis''.
                                     lresproof hyps lis'' /\
                                     ALL2 (instance_of)
                                     (CONS (resolve p A' B')
                                     (CONS A' lis'))
                                     lis'') [82]
                            proof
                              assume lresproof hyps (CONS A lis) [83];
                              ALL clause (CONS A lis) [84]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LRESPROOF_CLAUSE]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83;
                              clause A /\ (!c. MEM c lis ==> clause c) [85]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MEM; GSYM (CONJUNCT2 ALL)]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,84;
                              (!c. MEM c lis ==> clause c)
                              ==> clause A
                              ==> (?lis''.
                                       lresproof hyps lis'' /\
                                       ALL2 (instance_of)
                                       (CONS (resolve p A' B')
                                       (CONS A' lis'))
                                       lis'') [86]
                              proof
                                assume !c. MEM c lis ==> clause c [87];
                                assume clause A [88];
                                B' IN asm
                                ==> (?B.
                                         B' instance_of B /\
                                         (B IN hyps \/ MEM B lis)) [89]
                                proof
                                  assume B' IN asm [90];
                                  (?cl v.
                                       cl IN hyps /\
                                       B' = IMAGE (formsubst v) cl)
                                  ==> (?B.
                                           (?i.
                                                B' =
                                                IMAGE (formsubst i) B) /\
                                           (B IN hyps \/ MEM B lis)) [91]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),4,3,8,22,26,25,29,32,31,61,57,56,64,75,81,80,83,88,87,90;
                                  (?cl v.
                                       cl IN hyps /\
                                       B' = IMAGE (formsubst v) cl)
                                  ==> (?B.
                                           B' instance_of B /\
                                           (B IN hyps \/ MEM B lis)) [92]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [instance_of]),4,3,8,22,26,25,29,32,31,61,57,56,64,75,81,80,83,88,87,90,91;
                                  (B' IN asm
                                   ==> B' IN
                                       {IMAGE (formsubst v') cl | cl,v' | 
                                       cl IN
                                       hyps})
                                  ==> (?B.
                                           B' instance_of B /\
                                           (B IN hyps \/ MEM B lis)) [93]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; IN_IMAGE]),4,3,8,22,26,25,29,32,31,61,57,56,64,75,81,80,83,88,87,90,92;
                                  (!x.
                                       x IN asm
                                       ==> x IN
                                           {IMAGE (formsubst v') cl | cl,v' | 
                                           cl IN
                                           hyps})
                                  ==> (?B.
                                           B' instance_of B /\
                                           (B IN hyps \/ MEM B lis)) [94]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "B':form->bool")))),4,3,8,22,26,25,29,32,31,61,57,56,64,75,81,80,83,88,87,90,93;
                                  asm SUBSET
                                  {IMAGE (formsubst v') cl | cl,v' | 
                                  cl IN
                                  hyps}
                                  ==> (?B.
                                           B' instance_of B /\
                                           (B IN hyps \/ MEM B lis)) [95]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),4,3,8,22,26,25,29,32,31,61,57,56,64,75,81,80,83,88,87,90,94;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "asm SUBSET {IMAGE (formsubst v) cl | cl,v | cl IN hyps}")),4,3,8,23,22,26,25,29,32,31,61,57,56,64,75,81,80,83,88,87,90,95;
                                MEM B' lis'
                                ==> (?B.
                                         B' instance_of B /\
                                         (B IN hyps \/ MEM B lis)) [96]
                                proof
                                  assume MEM B' lis' [97];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ALL2_MEM]),4,3,8,23,22,26,25,29,32,31,61,57,56,64,75,81,80,83,88,87,97;
                                ?B.
                                    B' instance_of B /\
                                    (B IN hyps \/ MEM B lis) [98]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,89,96;
                                !B.
                                    B IN hyps \/ MEM B lis
                                    ==> B' instance_of B
                                    ==> (?lis''.
                                             lresproof hyps lis'' /\
                                             ALL2 (instance_of)
                                             (CONS (resolve p A' B')
                                             (CONS A' lis'))
                                             lis'') [99]
                                proof
                                  let B be form->bool;
                                  assume B IN hyps \/ MEM B lis [100];
                                  assume B' instance_of B [101];
                                  clause B [102]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100;
                                  clause B
                                  ==> (?lis''.
                                           lresproof hyps lis'' /\
                                           ALL2 (instance_of)
                                           (CONS (resolve p A' B')
                                           (CONS A' lis'))
                                           lis'') [103]
                                  proof
                                    assume clause B [104];
                                    !C.
                                        IMAGE
                                        (formsubst (rename B (FVS A)))
                                        B =
                                        C
                                        ==> (clause A /\
                                             clause C /\
                                             FVS A INTER FVS C = {} /\
                                             A' instance_of A /\
                                             B' instance_of C /\
                                             p IN A' /\
                                             ~~ p IN B' /\
                                             resolve p A' B' =
                                             resolve p A' B'
                                             ==> (?A1 B1.
                                                      A1 SUBSET A /\
                                                      B1 SUBSET C /\
                                                      ~(A1 = {}) /\
                                                      ~(B1 = {}) /\
                                                      (?i.
                                                           Unifies i
                                                           (A1 UNION
                                                            {~~ l | 
                                                            l IN
                                                            B1})) /\
                                                      (!j.
                                                           ismgu
                                                           (A1 UNION
                                                            {~~ l | 
                                                            l IN
                                                            B1})
                                                           j
                                                           ==> 
                                                           resolve p A'
                                                           B' instance_of
                                                           IMAGE
                                                           (formsubst
                                                           j)
                                                           (A DIFF A1 UNION
                                                            C DIFF B1))))
                                        ==> (?lis''.
                                                 lresproof hyps lis'' /\
                                                 ALL2 (instance_of)
                                                 (CONS
                                                  (resolve p A' B')
                                                 (CONS A' lis'))
                                                 lis'') [105]
                                    proof
                                      let C be form->bool;
                                      assume IMAGE
                                             (formsubst
                                             (rename B (FVS A)))
                                             B =
                                             C [106];
                                      FINITE (FVS A) /\ clause B [107]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FVS_CLAUSE_FINITE; RESPROOF_CLAUSE]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106;
                                      FVS C INTER FVS A = {}
                                      ==> (?j.
                                               termsubst j o
                                               termsubst
                                               (rename B (FVS A)) =
                                               I /\
                                               termsubst
                                               (rename B (FVS A)) o
                                               termsubst j =
                                               I)
                                      ==> (clause C /\
                                           FVS A INTER FVS C = {} /\
                                           B' instance_of C
                                           ==> (?A1 B1.
                                                    A1 SUBSET A /\
                                                    B1 SUBSET C /\
                                                    ~(A1 = {}) /\
                                                    ~(B1 = {}) /\
                                                    (?i.
                                                         Unifies i
                                                         (A1 UNION
                                                          {~~ l | 
                                                          l IN
                                                          B1})) /\
                                                    (!j.
                                                         ismgu
                                                         (A1 UNION
                                                          {~~ l | 
                                                          l IN
                                                          B1})
                                                         j
                                                         ==> resolve p
                                                             A'
                                                             B' instance_of
                                                             IMAGE
                                                             (formsubst
                                                             j)
                                                             (A DIFF A1 UNION
                                                              C DIFF B1))))
                                      ==> (?lis''.
                                               lresproof hyps lis'' /\
                                               ALL2 (instance_of)
                                               (CONS (resolve p A' B')
                                               (CONS A' lis'))
                                               lis'') [108]
                                      proof
                                        assume FVS C INTER FVS A = {} [109];
                                        !j.
                                            (!x.
                                                 termsubst j
                                                 (termsubst
                                                  (rename B (FVS A))
                                                 x) =
                                                 x)
                                            ==> (clause C /\
                                                 FVS A INTER FVS C = {} /\
                                                 B' instance_of C
                                                 ==> (?A1 B1.
                                                          A1 SUBSET A /\
                                                          B1 SUBSET C /\
                                                          ~(A1 = {}) /\
                                                          ~(B1 = {}) /\
                                                          (?i.
                                                              Unifies i
                                                              (A1 UNION
                                                              {~~ l | 
                                                              l IN
                                                              B1})) /\
                                                          (!j.
                                                              ismgu
                                                              (A1 UNION
                                                              {~~ l | 
                                                              l IN
                                                              B1})
                                                              j
                                                              ==> 
                                                              resolve p
                                                              A'
                                                              B' instance_of
                                                              IMAGE
                                                              (formsubst
                                                              j)
                                                              (A DIFF
                                                              A1 UNION
                                                              C DIFF B1))))
                                            ==> (?lis''.
                                                     lresproof hyps
                                                     lis'' /\
                                                     ALL2 (instance_of)
                                                     (CONS
                                                      (resolve p A' B')
                                                     (CONS A' lis'))
                                                     lis'') [110]
                                        proof
                                          let j be num->term;
                                          assume !x.
                                                     termsubst j
                                                     (termsubst
                                                      (rename B
                                                      (FVS A))
                                                     x) =
                                                     x [111];
                                          clause C [112]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IMAGE_FORMSUBST_CLAUSE; RESPROOF_CLAUSE]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111;
                                          FVS A INTER FVS C = {} [113]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [INTER_COMM]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,109;
                                          !k.
                                              ?i.
                                                  IMAGE (formsubst k) B =
                                                  IMAGE (formsubst i) C [114]
                                          proof
                                            let k be num->term;
                                            !v.
                                                termsubst k (V v) =
                                                (termsubst
                                                 (termsubst k o j) o
                                                 termsubst
                                                 (rename B (FVS A)))
                                                (V v) [115]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [termsubst; GSYM TERMSUBST_TERMSUBST; o_THM]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111;
                                            !l.
                                                ALL
                                                (\x.
                                                     termsubst k x =
                                                     termsubst
                                                     (termsubst k o j)
                                                     (termsubst
                                                      (rename B
                                                      (FVS A))
                                                     x))
                                                l
                                                ==> MAP (termsubst k) l =
                                                    MAP
                                                    (termsubst
                                                     (termsubst k o j) o
                                                     termsubst
                                                     (rename B (FVS A)))
                                                    l [116]
                                            proof
                                              let l be (term)list;
                                              assume ALL
                                                     (\x.
                                                          termsubst k x =
                                                          termsubst
                                                          (termsubst k o
                                                           j)
                                                          (termsubst
                                                           (rename B
                                                           (FVS A))
                                                          x))
                                                     l [117];
                                              ALL
                                              (\x.
                                                   termsubst k x =
                                                   (termsubst
                                                    (termsubst k o j) o
                                                    termsubst
                                                    (rename B (FVS A)))
                                                   x)
                                              l [118]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [o_THM]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,117;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MAP_EQ),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,117,118;
                                            !s l.
                                                ALL
                                                (\x.
                                                     termsubst k x =
                                                     (termsubst
                                                      (termsubst k o j) o
                                                      termsubst
                                                      (rename B
                                                      (FVS A)))
                                                     x)
                                                l
                                                ==> termsubst k
                                                    (Fn s l) =
                                                    (termsubst
                                                     (termsubst k o j) o
                                                     termsubst
                                                     (rename B (FVS A)))
                                                    (Fn s l) [119]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [termsubst; term_INJ; o_THM; GSYM MAP_o]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,116;
                                            (!v.
                                                 termsubst k (V v) =
                                                 (termsubst
                                                  (termsubst k o j) o
                                                  termsubst
                                                  (rename B (FVS A)))
                                                 (V v)) /\
                                            (!s l.
                                                 ALL
                                                 (\x.
                                                      termsubst k x =
                                                      (termsubst
                                                       (termsubst k o
                                                        j) o
                                                       termsubst
                                                       (rename B
                                                       (FVS A)))
                                                      x)
                                                 l
                                                 ==> termsubst k
                                                     (Fn s l) =
                                                     (termsubst
                                                      (termsubst k o j) o
                                                      termsubst
                                                      (rename B
                                                      (FVS A)))
                                                     (Fn s l)) [120]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,115,119;
                                            !x.
                                                termsubst k x =
                                                (termsubst
                                                 (termsubst k o j) o
                                                 termsubst
                                                 (rename B (FVS A)))
                                                x [121]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC term_INDUCT),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,120;
                                            termsubst k =
                                            termsubst (termsubst k o j) o
                                            termsubst
                                            (rename B (FVS A)) [122]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,121;
                                            (!p.
                                                 qfree p
                                                 ==> formsubst k p =
                                                     formsubst
                                                     (termsubst k o j)
                                                     (formsubst
                                                      (rename B
                                                      (FVS A))
                                                     p))
                                            ==> (!x.
                                                     (?x'.
                                                          x =
                                                          formsubst k
                                                          x' /\
                                                          x' IN B) =
                                                     (?x'.
                                                          x =
                                                          formsubst
                                                          (termsubst k o
                                                           j)
                                                          (formsubst
                                                           (rename B
                                                           (FVS A))
                                                          x') /\
                                                          x' IN B)) [123]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESPROOF_CLAUSE; clause; QFREE_LITERAL]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111;
                                            (!p.
                                                 qfree p
                                                 ==> formsubst k p =
                                                     formsubst
                                                     (termsubst k o j)
                                                     (formsubst
                                                      (rename B
                                                      (FVS A))
                                                     p))
                                            ==> IMAGE (formsubst k) B =
                                                IMAGE
                                                (formsubst
                                                 (termsubst k o j) o
                                                 formsubst
                                                 (rename B (FVS A)))
                                                B [124]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; o_THM]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,123;
                                            termsubst k =
                                            termsubst (termsubst k o j) o
                                            termsubst
                                            (rename B (FVS A))
                                            ==> IMAGE (formsubst k) B =
                                                IMAGE
                                                (formsubst
                                                 (termsubst k o j) o
                                                 formsubst
                                                 (rename B (FVS A)))
                                                B [125]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM FORMSUBST_TERMSUBST_LEMMA]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,124;
                                            IMAGE (formsubst k) B =
                                            IMAGE
                                            (formsubst
                                             (termsubst k o j) o
                                             formsubst
                                             (rename B (FVS A)))
                                            B [126]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "termsubst k = termsubst (termsubst k o j) o termsubst (rename B (FVS A))")
  MP_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,122,125;
                                            ?i.
                                                IMAGE (formsubst k) B =
                                                IMAGE
                                                (formsubst i o
                                                 formsubst
                                                 (rename B (FVS A)))
                                                B [127]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "termsubst k o (j:num->term)")),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,126;
                                            ?i.
                                                IMAGE (formsubst k) B =
                                                IMAGE (formsubst i)
                                                (IMAGE
                                                 (formsubst
                                                 (rename B (FVS A)))
                                                B) [128]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM IMAGE_o]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,127;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,128;
                                          (?i.
                                               B' =
                                               IMAGE (formsubst i) B)
                                          ==> (?i.
                                                   B' =
                                                   IMAGE (formsubst i)
                                                   C) [129]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num->term") SUBST1_TAC)),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,114;
                                          B' instance_of B
                                          ==> B' instance_of C [130]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [instance_of]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,100,104,106,109,111,129;
                                          B' instance_of C [131]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "B' instance_of B")),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,130;
                                          clause C /\
                                          FVS A INTER FVS C = {} /\
                                          B' instance_of C [132]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,112,113,131;
                                          !A1 B1.
                                              A1 SUBSET A /\
                                              B1 SUBSET C /\
                                              ~(A1 = {}) /\
                                              ~(B1 = {}) /\
                                              (?i.
                                                   Unifies i
                                                   (A1 UNION
                                                    {~~ l | l IN B1})) /\
                                              (!j.
                                                   ismgu
                                                   (A1 UNION
                                                    {~~ l | l IN B1})
                                                   j
                                                   ==> resolve p A' B' instance_of
                                                       IMAGE
                                                       (formsubst j)
                                                       (A DIFF A1 UNION
                                                        C DIFF B1))
                                              ==> (?lis''.
                                                       lresproof hyps
                                                       lis'' /\
                                                       ALL2
                                                       (instance_of)
                                                       (CONS
                                                        (resolve p A'
                                                        B')
                                                       (CONS A' lis'))
                                                       lis'') [133]
                                          proof
                                            let A1 B1 be form->bool;
                                            (?i.
                                                 Unifies i
                                                 (A1 UNION
                                                  {~~ l | l IN B1}))
                                            ==> ~(B1 = {})
                                            ==> ~(A1 = {})
                                            ==> B1 SUBSET C
                                            ==> A1 SUBSET A
                                            ==> (!j.
                                                     ismgu
                                                     (A1 UNION
                                                      {~~ l | l IN B1})
                                                     j
                                                     ==> resolve p A'
                                                         B' instance_of
                                                         IMAGE
                                                         (formsubst j)
                                                         (A DIFF A1 UNION
                                                          C DIFF B1))
                                            ==> (?lis''.
                                                     lresproof hyps
                                                     lis'' /\
                                                     ALL2 (instance_of)
                                                     (CONS
                                                      (resolve p A' B')
                                                     (CONS A' lis'))
                                                     lis'') [134]
                                            proof
                                              assume ?i.
                                                         Unifies i
                                                         (A1 UNION
                                                          {~~ l | 
                                                          l IN
                                                          B1}) [135];
                                              assume ~(B1 = {}) [136];
                                              assume ~(A1 = {}) [137];
                                              assume B1 SUBSET C [138];
                                              assume A1 SUBSET A [139];
                                              FINITE A1 [140]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESPROOF_CLAUSE; clause; FINITE_SUBSET]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135;
                                              !x.
                                                  (?l.
                                                       l IN B1 /\
                                                       x = ~~ l) =
                                                  (?x'.
                                                       x = ~~ x' /\
                                                       x' IN B1) [141]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135;
                                              {~~ l | l IN B1} =
                                              IMAGE ~~ B1 [142]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,141;
                                              FINITE (IMAGE ~~ B1) [143]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESPROOF_CLAUSE; clause; FINITE_SUBSET; FINITE_IMAGE]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135;
                                              FINITE {~~ l | l IN B1} [144]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "{~~l | l IN B1} = IMAGE (~~) B1") SUBST1_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,142,143;
                                              !p.
                                                  p IN A1 \/
                                                  (?l.
                                                       l IN B1 /\
                                                       p = ~~ l)
                                                  ==> qfree p [145]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [RESPROOF_CLAUSE;
  clause;
  QFREE_LITERAL;
  SUBSET;
  IMAGE_FORMSUBST_CLAUSE;
  QFREE_NEGATE]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135;
                                              !p.
                                                  p IN
                                                  A1 UNION
                                                  {~~ l | l IN B1}
                                                  ==> qfree p [146]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_ELIM_THM]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,145;
                                              (FINITE A1 /\
                                               FINITE {~~ l | l IN B1}) /\
                                              (!p.
                                                   p IN
                                                   A1 UNION
                                                   {~~ l | l IN B1}
                                                   ==> qfree p) [147]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,140,144,146;
                                              FINITE
                                              (A1 UNION
                                               {~~ l | l IN B1}) /\
                                              (!p.
                                                   p IN
                                                   A1 UNION
                                                   {~~ l | l IN B1}
                                                   ==> qfree p) /\
                                              (?i.
                                                   Unifies i
                                                   (A1 UNION
                                                    {~~ l | l IN B1})) [148]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_UNION]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,147;
                                              ismgu
                                              (A1 UNION
                                               {~~ l | l IN B1})
                                              (mgu
                                              (A1 UNION
                                               {~~ l | l IN B1})) [149]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ISMGU_MGU),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,148;
                                              resolve p A' B' instance_of
                                              IMAGE
                                              (formsubst
                                              (mgu
                                              (A1 UNION
                                               {~~ l | l IN B1})))
                                              (A DIFF A1 UNION
                                               C DIFF B1)
                                              ==> (?lis''.
                                                       lresproof hyps
                                                       lis'' /\
                                                       ALL2
                                                       (instance_of)
                                                       (CONS
                                                        (resolve p A'
                                                        B')
                                                       (CONS A' lis'))
                                                       lis'') [150]
                                              proof
                                                assume resolve p A' B' instance_of
                                                       IMAGE
                                                       (formsubst
                                                       (mgu
                                                       (A1 UNION
                                                        {~~ l | 
                                                        l IN B1})))
                                                       (A DIFF A1 UNION
                                                        C DIFF B1) [151];
                                                IMAGE
                                                (formsubst
                                                (mgu
                                                (A1 UNION
                                                 {~~ l | l IN B1})))
                                                (A DIFF A1 UNION
                                                 C DIFF B1) =
                                                IMAGE
                                                (formsubst
                                                (mgu
                                                (A1 UNION
                                                 {~~ p | p IN B1})))
                                                (A DIFF A1 UNION
                                                 C DIFF B1) [152]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,151;
                                                let i =
                                                    mgu
                                                    (A1 UNION
                                                     {~~ p | p IN B1}) in
                                                IMAGE
                                                (formsubst
                                                (mgu
                                                (A1 UNION
                                                 {~~ l | l IN B1})))
                                                (A DIFF A1 UNION
                                                 C DIFF B1) =
                                                IMAGE (formsubst i)
                                                (A DIFF A1 UNION
                                                 C DIFF B1) [153]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,151,152;
                                                A1 SUBSET A /\
                                                B1 SUBSET C /\
                                                ~(A1 = {}) /\
                                                ~(B1 = {}) /\
                                                (?i.
                                                     Unifies i
                                                     (A1 UNION
                                                      {~~ p | p IN B1})) /\
                                                (let i =
                                                     mgu
                                                     (A1 UNION
                                                      {~~ p | p IN B1}) in
                                                 IMAGE
                                                 (formsubst
                                                 (mgu
                                                 (A1 UNION
                                                  {~~ l | l IN B1})))
                                                 (A DIFF A1 UNION
                                                  C DIFF B1) =
                                                 IMAGE (formsubst i)
                                                 (A DIFF A1 UNION
                                                  C DIFF B1)) [154]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,151,153;
                                                ?ps1 ps2.
                                                    ps1 SUBSET A /\
                                                    ps2 SUBSET C /\
                                                    ~(ps1 = {}) /\
                                                    ~(ps2 = {}) /\
                                                    (?i.
                                                         Unifies i
                                                         (ps1 UNION
                                                          {~~ p | 
                                                          p IN
                                                          ps2})) /\
                                                    (let i =
                                                         mgu
                                                         (ps1 UNION
                                                          {~~ p | 
                                                          p IN
                                                          ps2}) in
                                                     IMAGE
                                                     (formsubst
                                                     (mgu
                                                     (A1 UNION
                                                      {~~ l | l IN B1})))
                                                     (A DIFF A1 UNION
                                                      C DIFF B1) =
                                                     IMAGE
                                                     (formsubst i)
                                                     (A DIFF ps1 UNION
                                                      C DIFF ps2)) [155]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "A1:form->bool"; parse_term "B1:form->bool"]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,151,154;
                                                let cl2' = C in
                                                ?ps1 ps2.
                                                    ps1 SUBSET A /\
                                                    ps2 SUBSET cl2' /\
                                                    ~(ps1 = {}) /\
                                                    ~(ps2 = {}) /\
                                                    (?i.
                                                         Unifies i
                                                         (ps1 UNION
                                                          {~~ p | 
                                                          p IN
                                                          ps2})) /\
                                                    (let i =
                                                         mgu
                                                         (ps1 UNION
                                                          {~~ p | 
                                                          p IN
                                                          ps2}) in
                                                     IMAGE
                                                     (formsubst
                                                     (mgu
                                                     (A1 UNION
                                                      {~~ l | l IN B1})))
                                                     (A DIFF A1 UNION
                                                      C DIFF B1) =
                                                     IMAGE
                                                     (formsubst i)
                                                     (A DIFF ps1 UNION
                                                      cl2' DIFF ps2)) [156]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,151,155;
                                                let cl2' =
                                                    IMAGE
                                                    (formsubst
                                                    (rename B (FVS A)))
                                                    B in
                                                ?ps1 ps2.
                                                    ps1 SUBSET A /\
                                                    ps2 SUBSET cl2' /\
                                                    ~(ps1 = {}) /\
                                                    ~(ps2 = {}) /\
                                                    (?i.
                                                         Unifies i
                                                         (ps1 UNION
                                                          {~~ p | 
                                                          p IN
                                                          ps2})) /\
                                                    (let i =
                                                         mgu
                                                         (ps1 UNION
                                                          {~~ p | 
                                                          p IN
                                                          ps2}) in
                                                     IMAGE
                                                     (formsubst
                                                     (mgu
                                                     (A1 UNION
                                                      {~~ l | l IN B1})))
                                                     (A DIFF A1 UNION
                                                      C DIFF B1) =
                                                     IMAGE
                                                     (formsubst i)
                                                     (A DIFF ps1 UNION
                                                      cl2' DIFF ps2)) [157]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,151,156;
                                                isaresolvent
                                                (IMAGE
                                                 (formsubst
                                                 (mgu
                                                 (A1 UNION
                                                  {~~ l | l IN B1})))
                                                (A DIFF A1 UNION
                                                 C DIFF B1))
                                                (A,B) [158]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [isaresolvent]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,151,157;
                                                lresproof hyps
                                                (CONS A lis) /\
                                                (B IN hyps \/
                                                 MEM B lis) /\
                                                isaresolvent
                                                (IMAGE
                                                 (formsubst
                                                 (mgu
                                                 (A1 UNION
                                                  {~~ l | l IN B1})))
                                                (A DIFF A1 UNION
                                                 C DIFF B1))
                                                (A,B) [159]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,151,158;
                                                ?c2.
                                                    lresproof hyps
                                                    (CONS A lis) /\
                                                    (c2 IN hyps \/
                                                     MEM c2 lis) /\
                                                    isaresolvent
                                                    (IMAGE
                                                     (formsubst
                                                     (mgu
                                                     (A1 UNION
                                                      {~~ l | l IN B1})))
                                                    (A DIFF A1 UNION
                                                     C DIFF B1))
                                                    (A,c2) [160]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "B:form->bool")),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,151,159;
                                                lresproof hyps
                                                (CONS
                                                 (IMAGE
                                                  (formsubst
                                                  (mgu
                                                  (A1 UNION
                                                   {~~ l | l IN B1})))
                                                 (A DIFF A1 UNION
                                                  C DIFF B1))
                                                (CONS A lis)) [161]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL lresproof_RULES))),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,151,160;
                                                ALL2 (instance_of)
                                                (CONS (resolve p A' B')
                                                (CONS A' lis'))
                                                (CONS
                                                 (IMAGE
                                                  (formsubst
                                                  (mgu
                                                  (A1 UNION
                                                   {~~ l | l IN B1})))
                                                 (A DIFF A1 UNION
                                                  C DIFF B1))
                                                (CONS A lis)) [162]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ALL2]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,151;
                                                lresproof hyps
                                                (CONS
                                                 (IMAGE
                                                  (formsubst
                                                  (mgu
                                                  (A1 UNION
                                                   {~~ l | l IN B1})))
                                                 (A DIFF A1 UNION
                                                  C DIFF B1))
                                                (CONS A lis)) /\
                                                ALL2 (instance_of)
                                                (CONS (resolve p A' B')
                                                (CONS A' lis'))
                                                (CONS
                                                 (IMAGE
                                                  (formsubst
                                                  (mgu
                                                  (A1 UNION
                                                   {~~ l | l IN B1})))
                                                 (A DIFF A1 UNION
                                                  C DIFF B1))
                                                (CONS A lis)) [163]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,151,161,162;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "CONS (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))\n                          (A DIFF A1 UNION C DIFF B1))\n                   (CONS A lis)")),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,151,163;
                                              (ismgu
                                               (A1 UNION
                                                {~~ l | l IN B1})
                                               (mgu
                                               (A1 UNION
                                                {~~ l | l IN B1}))
                                               ==> resolve p A' B' instance_of
                                                   IMAGE
                                                   (formsubst
                                                   (mgu
                                                   (A1 UNION
                                                    {~~ l | l IN B1})))
                                                   (A DIFF A1 UNION
                                                    C DIFF B1))
                                              ==> (?lis''.
                                                       lresproof hyps
                                                       lis'' /\
                                                       ALL2
                                                       (instance_of)
                                                       (CONS
                                                        (resolve p A'
                                                        B')
                                                       (CONS A' lis'))
                                                       lis'') [164]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,149,150;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "mgu (A1 UNION {~~ l | l IN B1})")))),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,139,138,137,136,135,164;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,134;
                                          (?A1 B1.
                                               A1 SUBSET A /\
                                               B1 SUBSET C /\
                                               ~(A1 = {}) /\
                                               ~(B1 = {}) /\
                                               (?i.
                                                    Unifies i
                                                    (A1 UNION
                                                     {~~ l | l IN B1})) /\
                                               (!j.
                                                    ismgu
                                                    (A1 UNION
                                                     {~~ l | l IN B1})
                                                    j
                                                    ==> resolve p A' B' instance_of
                                                        IMAGE
                                                        (formsubst j)
                                                        (A DIFF A1 UNION
                                                         C DIFF B1)))
                                          ==> (?lis''.
                                                   lresproof hyps lis'' /\
                                                   ALL2 (instance_of)
                                                   (CONS
                                                    (resolve p A' B')
                                                   (CONS A' lis'))
                                                   lis'') [165]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "A1:form->bool")
     (X_CHOOSE_THEN (parse_term "B1:form->bool") MP_TAC))),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,133;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,111,132,165;
                                        (?j.
                                             (!x.
                                                  termsubst j
                                                  (termsubst
                                                   (rename B (FVS A))
                                                  x) =
                                                  x) /\
                                             (!x.
                                                  termsubst
                                                  (rename B (FVS A))
                                                  (termsubst j x) =
                                                  x))
                                        ==> (clause C /\
                                             FVS A INTER FVS C = {} /\
                                             B' instance_of C
                                             ==> (?A1 B1.
                                                      A1 SUBSET A /\
                                                      B1 SUBSET C /\
                                                      ~(A1 = {}) /\
                                                      ~(B1 = {}) /\
                                                      (?i.
                                                           Unifies i
                                                           (A1 UNION
                                                            {~~ l | 
                                                            l IN
                                                            B1})) /\
                                                      (!j.
                                                           ismgu
                                                           (A1 UNION
                                                            {~~ l | 
                                                            l IN
                                                            B1})
                                                           j
                                                           ==> 
                                                           resolve p A'
                                                           B' instance_of
                                                           IMAGE
                                                           (formsubst
                                                           j)
                                                           (A DIFF A1 UNION
                                                            C DIFF B1))))
                                        ==> (?lis''.
                                                 lresproof hyps lis'' /\
                                                 ALL2 (instance_of)
                                                 (CONS
                                                  (resolve p A' B')
                                                 (CONS A' lis'))
                                                 lis'') [166]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "j:num->term") ((o) ASSUME_TAC CONJUNCT1))),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,110;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
  [FUN_EQ_THM; o_THM; I_DEF; BETA_THM]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,109,166;
                                      (?j.
                                           termsubst j o
                                           termsubst (rename B (FVS A)) =
                                           I /\
                                           termsubst (rename B (FVS A)) o
                                           termsubst j =
                                           I) /\
                                      FVS C INTER FVS A = {}
                                      ==> (clause C /\
                                           FVS A INTER FVS C = {} /\
                                           B' instance_of C
                                           ==> (?A1 B1.
                                                    A1 SUBSET A /\
                                                    B1 SUBSET C /\
                                                    ~(A1 = {}) /\
                                                    ~(B1 = {}) /\
                                                    (?i.
                                                         Unifies i
                                                         (A1 UNION
                                                          {~~ l | 
                                                          l IN
                                                          B1})) /\
                                                    (!j.
                                                         ismgu
                                                         (A1 UNION
                                                          {~~ l | 
                                                          l IN
                                                          B1})
                                                         j
                                                         ==> resolve p
                                                             A'
                                                             B' instance_of
                                                             IMAGE
                                                             (formsubst
                                                             j)
                                                             (A DIFF A1 UNION
                                                              C DIFF B1))))
                                      ==> (?lis''.
                                               lresproof hyps lis'' /\
                                               ALL2 (instance_of)
                                               (CONS (resolve p A' B')
                                               (CONS A' lis'))
                                               lis'') [167]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,108;
                                      renaming (rename B (FVS A)) /\
                                      FVS
                                      (IMAGE
                                       (formsubst (rename B (FVS A)))
                                      B) INTER
                                      FVS A =
                                      {}
                                      ==> (clause A /\
                                           clause C /\
                                           FVS A INTER FVS C = {} /\
                                           A' instance_of A /\
                                           B' instance_of C /\
                                           p IN A' /\
                                           ~~ p IN B' /\
                                           resolve p A' B' =
                                           resolve p A' B'
                                           ==> (?A1 B1.
                                                    A1 SUBSET A /\
                                                    B1 SUBSET C /\
                                                    ~(A1 = {}) /\
                                                    ~(B1 = {}) /\
                                                    (?i.
                                                         Unifies i
                                                         (A1 UNION
                                                          {~~ l | 
                                                          l IN
                                                          B1})) /\
                                                    (!j.
                                                         ismgu
                                                         (A1 UNION
                                                          {~~ l | 
                                                          l IN
                                                          B1})
                                                         j
                                                         ==> resolve p
                                                             A'
                                                             B' instance_of
                                                             IMAGE
                                                             (formsubst
                                                             j)
                                                             (A DIFF A1 UNION
                                                              C DIFF B1))))
                                      ==> (?lis''.
                                               lresproof hyps lis'' /\
                                               ALL2 (instance_of)
                                               (CONS (resolve p A' B')
                                               (CONS A' lis'))
                                               lis'') [168]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [renaming]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,167;
                                      (FINITE (FVS A) /\ clause B
                                       ==> renaming (rename B (FVS A)) /\
                                           FVS
                                           (IMAGE
                                            (formsubst
                                            (rename B (FVS A)))
                                           B) INTER
                                           FVS A =
                                           {})
                                      ==> (clause A /\
                                           clause C /\
                                           FVS A INTER FVS C = {} /\
                                           A' instance_of A /\
                                           B' instance_of C /\
                                           p IN A' /\
                                           ~~ p IN B' /\
                                           resolve p A' B' =
                                           resolve p A' B'
                                           ==> (?A1 B1.
                                                    A1 SUBSET A /\
                                                    B1 SUBSET C /\
                                                    ~(A1 = {}) /\
                                                    ~(B1 = {}) /\
                                                    (?i.
                                                         Unifies i
                                                         (A1 UNION
                                                          {~~ l | 
                                                          l IN
                                                          B1})) /\
                                                    (!j.
                                                         ismgu
                                                         (A1 UNION
                                                          {~~ l | 
                                                          l IN
                                                          B1})
                                                         j
                                                         ==> resolve p
                                                             A'
                                                             B' instance_of
                                                             IMAGE
                                                             (formsubst
                                                             j)
                                                             (A DIFF A1 UNION
                                                              C DIFF B1))))
                                      ==> (?lis''.
                                               lresproof hyps lis'' /\
                                               ALL2 (instance_of)
                                               (CONS (resolve p A' B')
                                               (CONS A' lis'))
                                               lis'') [169]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,107,168;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "B:form->bool"; parse_term "FVS(A)"] rename)),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,106,169;
                                    (clause A /\
                                     clause
                                     (IMAGE
                                      (formsubst (rename B (FVS A)))
                                     B) /\
                                     FVS A INTER
                                     FVS
                                     (IMAGE
                                      (formsubst (rename B (FVS A)))
                                     B) =
                                     {} /\
                                     A' instance_of A /\
                                     B' instance_of
                                     IMAGE
                                     (formsubst (rename B (FVS A)))
                                     B /\
                                     p IN A' /\
                                     ~~ p IN B' /\
                                     resolve p A' B' = resolve p A' B'
                                     ==> (?A1 B1.
                                              A1 SUBSET A /\
                                              B1 SUBSET
                                              IMAGE
                                              (formsubst
                                              (rename B (FVS A)))
                                              B /\
                                              ~(A1 = {}) /\
                                              ~(B1 = {}) /\
                                              (?i.
                                                   Unifies i
                                                   (A1 UNION
                                                    {~~ l | l IN B1})) /\
                                              (!j.
                                                   ismgu
                                                   (A1 UNION
                                                    {~~ l | l IN B1})
                                                   j
                                                   ==> resolve p A' B' instance_of
                                                       IMAGE
                                                       (formsubst j)
                                                       (A DIFF A1 UNION
                                                        IMAGE
                                                        (formsubst
                                                        (rename B
                                                        (FVS A)))
                                                        B DIFF
                                                        B1))))
                                    ==> (?lis''.
                                             lresproof hyps lis'' /\
                                             ALL2 (instance_of)
                                             (CONS (resolve p A' B')
                                             (CONS A' lis'))
                                             lis'') [170]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "C = IMAGE (formsubst (rename B (FVS A))) B")),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,105;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "A:form->bool";
     parse_term "IMAGE (formsubst (rename B (FVS A))) B";
     parse_term "A':form->bool";
     parse_term "B':form->bool";
     parse_term "resolve p A' B'";
     parse_term "p:form"] LIFTING_LEMMA)),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,104,170;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "clause B") ASSUME_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,101,100,102,103;
                                (?B.
                                     B' instance_of B /\
                                     (B IN hyps \/ MEM B lis))
                                ==> (?lis''.
                                         lresproof hyps lis'' /\
                                         ALL2 (instance_of)
                                         (CONS (resolve p A' B')
                                         (CONS A' lis'))
                                         lis'') [171]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "B:form->bool") (CONJUNCTS_THEN ASSUME_TAC))),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,99;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?B. B' instance_of B /\\ (B IN hyps \\/ MEM B lis)") MP_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,88,87,98,171;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "clause A /\\ !c. MEM c lis ==> clause c")
  STRIP_ASSUME_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,83,85,86;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,81,80,82;
                          A' instance_of A /\
                          ALL2 (instance_of) lis' lis
                          ==> lresproof hyps (CONS A lis)
                          ==> (?lis''.
                                   lresproof hyps lis'' /\
                                   ALL2 (instance_of)
                                   (CONS (resolve p A' B')
                                   (CONS A' lis'))
                                   lis'') [172]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,79;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,172;
                        !a0 a1.
                            (ALL2 (instance_of) (CONS A' lis') a1
                             ==> lresproof hyps a1
                             ==> (?lis''.
                                      lresproof hyps lis'' /\
                                      ALL2 (instance_of)
                                      (CONS (resolve p A' B')
                                      (CONS A' lis'))
                                      lis''))
                            ==> A' instance_of a0 /\
                                ALL2 (instance_of) lis' a1
                            ==> lresproof hyps (CONS a0 a1)
                            ==> (?lis''.
                                     lresproof hyps lis'' /\
                                     ALL2 (instance_of)
                                     (CONS (resolve p A' B')
                                     (CONS A' lis'))
                                     lis'') [173]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "A:form->bool"; parse_term "lis:(form->bool)list"]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,78;
                        (ALL2 (instance_of) (CONS A' lis') []
                         ==> lresproof hyps []
                         ==> (?lis''.
                                  lresproof hyps lis'' /\
                                  ALL2 (instance_of)
                                  (CONS (resolve p A' B')
                                  (CONS A' lis'))
                                  lis'')) /\
                        (!a0 a1.
                             (ALL2 (instance_of) (CONS A' lis') a1
                              ==> lresproof hyps a1
                              ==> (?lis''.
                                       lresproof hyps lis'' /\
                                       ALL2 (instance_of)
                                       (CONS (resolve p A' B')
                                       (CONS A' lis'))
                                       lis''))
                             ==> ALL2 (instance_of) (CONS A' lis')
                                 (CONS a0 a1)
                             ==> lresproof hyps (CONS a0 a1)
                             ==> (?lis''.
                                      lresproof hyps lis'' /\
                                      ALL2 (instance_of)
                                      (CONS (resolve p A' B')
                                      (CONS A' lis'))
                                      lis'')) [174]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL2]),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,173;
                        !alist.
                            ALL2 (instance_of) (CONS A' lis') alist
                            ==> lresproof hyps alist
                            ==> (?lis''.
                                     lresproof hyps lis'' /\
                                     ALL2 (instance_of)
                                     (CONS (resolve p A' B')
                                     (CONS A' lis'))
                                     lis'') [175]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC list_INDUCT),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,174;
                        ALL2 (instance_of) (CONS A' lis') alist
                        ==> lresproof hyps alist
                        ==> (?lis''.
                                 lresproof hyps lis'' /\
                                 ALL2 (instance_of)
                                 (CONS (resolve p A' B')
                                 (CONS A' lis'))
                                 lis'') [176]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "alist:(form->bool)list"),
    (parse_term "alist:(form->bool)list"))),4,3,8,23,22,26,25,29,32,31,61,58,57,56,64,75,175;
                        lresproof hyps alist
                        ==> (?lis''.
                                 lresproof hyps lis'' /\
                                 ALL2 (instance_of)
                                 (CONS (resolve p A' B')
                                 (CONS A' lis'))
                                 lis'') [177]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ALL2 (instance_of) (CONS A' lis') alist")),4,3,8,23,22,26,25,29,32,31,61,59,58,57,56,64,75,176;
                        ?lis''.
                            lresproof hyps lis'' /\
                            ALL2 (instance_of)
                            (CONS (resolve p A' B') (CONS A' lis'))
                            lis'' [178]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "lresproof hyps alist")),4,3,8,23,22,26,25,29,32,31,61,60,59,58,57,56,64,75,177;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,8,23,22,26,25,29,32,31,61,60,59,58,57,56,64,75,76,178;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "clause B'") ASSUME_TAC),4,3,8,23,22,26,25,29,32,31,61,60,59,58,57,56,64,73,74;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "clause A'") ASSUME_TAC),4,3,8,23,22,26,25,29,32,31,61,60,59,58,57,56,62,63;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN (parse_term "alist:(form->bool)list") STRIP_ASSUME_TAC))
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))),4,3,8,23,22,26,25,29,32,31,55;
                !c1 c2 lis p.
                    ((!c. MEM c (CONS c1 lis) ==> clause c) /\
                     (?lis'.
                          lresproof hyps lis' /\
                          ALL2 (instance_of) (CONS c1 lis) lis')) /\
                    (c2 IN asm \/ MEM c2 lis) /\
                    p IN c1 /\
                    ~~ p IN c2
                    ==> (!c.
                             MEM c
                             (CONS (resolve p c1 c2) (CONS c1 lis))
                             ==> clause c) /\
                        (?lis'.
                             lresproof hyps lis' /\
                             ALL2 (instance_of)
                             (CONS (resolve p c1 c2) (CONS c1 lis))
                             lis') [179] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "A':form->bool";
  parse_term "B':form->bool";
  parse_term "lis':(form->bool)list";
  parse_term "p:form"]),4,3,8,23,22,26,25,29,32,31,54;
                (!cl.
                     cl IN asm
                     ==> (!c. MEM c [cl] ==> clause c) /\
                         (?lis.
                              lresproof hyps lis /\
                              ALL2 (instance_of) [cl] lis)) /\
                (!c1 c2 lis p.
                     ((!c. MEM c (CONS c1 lis) ==> clause c) /\
                      (?lis'.
                           lresproof hyps lis' /\
                           ALL2 (instance_of) (CONS c1 lis) lis')) /\
                     (c2 IN asm \/ MEM c2 lis) /\
                     p IN c1 /\
                     ~~ p IN c2
                     ==> (!c.
                              MEM c
                              (CONS (resolve p c1 c2) (CONS c1 lis))
                              ==> clause c) /\
                         (?lis'.
                              lresproof hyps lis' /\
                              ALL2 (instance_of)
                              (CONS (resolve p c1 c2) (CONS c1 lis))
                              lis')) [180]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,8,23,22,26,25,29,32,31,33,179;
                !plis.
                    lpresproof asm plis
                    ==> (!c. MEM c plis ==> clause c) /\
                        (?lis.
                             lresproof hyps lis /\
                             ALL2 (instance_of) plis lis) [181]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC lpresproof_INDUCT),4,3,8,23,22,26,25,29,32,31,180;
                !plis.
                    lpresproof asm plis
                    ==> (?lis.
                             lresproof hyps lis /\
                             ALL2 (instance_of) plis lis) [182] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!plis. lpresproof asm plis\n           ==> (!c. MEM c plis ==> clause c) /\\\n               ?lis. lresproof hyps lis /\\ ALL2 (instance_of) plis lis")
  (fun th -> MESON_TAC [th])),4,3,8,23,22,26,25,29,32,31,181;
                !emp lis.
                    (lresproof hyps lis /\
                     ALL2 (instance_of) (CONS {} qlist) lis
                     ==> (?lis.
                              lresproof hyps (CONS {} lis) /\
                              (!p.
                                   p IN LAST (CONS {} lis)
                                   ==> negative p)))
                    ==> lresproof hyps (CONS emp lis) /\
                        {} instance_of emp /\
                        ALL2 (instance_of) qlist lis
                    ==> (?lis.
                             lresproof hyps (CONS {} lis) /\
                             (!p.
                                  p IN LAST (CONS {} lis)
                                  ==> negative p)) [183]
                proof
                  let emp be form->bool;
                  let lis be (form->bool)list;
                  ALL2 (instance_of) qlist lis
                  ==> {} instance_of emp
                  ==> lresproof hyps (CONS emp lis)
                  ==> (?lis.
                           lresproof hyps (CONS {} lis) /\
                           (!p. p IN LAST (CONS {} lis) ==> negative p)) [184]
                  proof
                    assume ALL2 (instance_of) qlist lis [185];
                    assume {} instance_of emp [186];
                    assume lresproof hyps (CONS emp lis) [187];
                    (?i. !x. ~(?x'. x = formsubst i x' /\ x' IN emp))
                    ==> (!x. ~(x IN emp)) [188]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),4,3,8,23,22,26,25,29,32,31,187,185;
                    {} instance_of emp ==> emp = {} [189]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [instance_of; EXTENSION; IN_IMAGE; NOT_IN_EMPTY]),4,3,8,23,22,26,25,29,32,31,187,185,188;
                    emp = {} [190]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "{} instance_of emp")),4,3,8,23,22,26,25,29,32,31,187,186,185,189;
                    ALL2 (instance_of) qlist lis
                    ==> {} instance_of {}
                    ==> lresproof hyps (CONS {} lis)
                    ==> (?lis.
                             lresproof hyps (CONS {} lis) /\
                             (!p.
                                  p IN LAST (CONS {} lis)
                                  ==> negative p)) [191]
                    proof
                      assume ALL2 (instance_of) qlist lis [192];
                      assume {} instance_of {} [193];
                      assume lresproof hyps (CONS {} lis) [194];
                      !p. p IN LAST (CONS {} lis) ==> negative p [195]
                      proof
                        let p be form;
                        ~(CONS {} qlist = []) /\
                        ALL2 (instance_of) (CONS {} qlist)
                        (CONS {} lis) [196]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ALL2; NOT_CONS_NIL]),4,3,8,23,22,26,25,29,32,31,194,193,192;
                        LAST (CONS {} qlist) instance_of
                        LAST (CONS {} lis) [197]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL2_BUTLAST),4,3,8,23,22,26,25,29,32,31,194,193,192,196;
                        sos instance_of LAST (CONS {} lis) [198]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "sos"),4,3,8,23,22,26,25,29,32,31,194,193,192,197;
                        !jj.
                            ALL2 (instance_of) qlist lis
                            ==> {} instance_of {}
                            ==> lresproof hyps (CONS {} lis)
                            ==> LAST (CONS {} qlist) =
                                IMAGE (formsubst jj)
                                (LAST (CONS {} lis))
                            ==> lpresproof asm (CONS {} qlist)
                            ==> emptyclause = {}
                            ==> (!p.
                                     p IN
                                     IMAGE (formsubst jj)
                                     (LAST (CONS {} lis))
                                     ==> negative p)
                            ==> IMAGE (formsubst jj)
                                (LAST (CONS {} lis)) IN
                                asm
                            ==> p IN LAST (CONS {} lis)
                            ==> negative p [199]
                        proof
                          let jj be num->term;
                          assume ALL2 (instance_of) qlist lis [200];
                          assume {} instance_of {} [201];
                          assume lresproof hyps (CONS {} lis) [202];
                          assume LAST (CONS {} qlist) =
                                 IMAGE (formsubst jj)
                                 (LAST (CONS {} lis)) [203];
                          assume lpresproof asm (CONS {} qlist) [204];
                          assume emptyclause = {} [205];
                          assume !p.
                                     p IN
                                     IMAGE (formsubst jj)
                                     (LAST (CONS {} lis))
                                     ==> negative p [206];
                          assume IMAGE (formsubst jj)
                                 (LAST (CONS {} lis)) IN
                                 asm [207];
                          p IN LAST (CONS {} lis) ==> negative p [208]
                          proof
                            assume p IN LAST (CONS {} lis) [209];
                            ?x.
                                formsubst jj p = formsubst jj x /\
                                x IN LAST (CONS {} lis) [210]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,8,23,22,207,206,205,204,203,202,201,200,209;
                            formsubst jj p IN
                            IMAGE (formsubst jj) (LAST (CONS {} lis)) [211]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),4,3,8,23,22,207,206,205,204,203,202,201,200,209,210;
                            (formsubst jj p IN
                             IMAGE (formsubst jj) (LAST (CONS {} lis))
                             ==> negative p)
                            ==> negative p [212]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,8,23,22,207,206,205,204,203,202,201,200,209,211;
                            (formsubst jj p IN
                             IMAGE (formsubst jj) (LAST (CONS {} lis))
                             ==> negative (formsubst jj p))
                            ==> negative p [213]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NEGATIVE_FORMSUBST]),4,3,8,23,22,207,206,205,204,203,202,201,200,209,212;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "formsubst jj p")))),4,3,8,23,22,207,206,205,204,203,202,201,200,209,213;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,8,23,22,207,206,205,204,203,202,201,200,208;
                        (?i.
                             sos =
                             IMAGE (formsubst i) (LAST (CONS {} lis)))
                        ==> p IN LAST (CONS {} lis)
                        ==> negative p [214]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "jj:num->term") SUBST_ALL_TAC)),4,3,8,23,22,26,25,29,32,31,194,193,192,199;
                        sos instance_of LAST (CONS {} lis)
                        ==> p IN LAST (CONS {} lis)
                        ==> negative p [215]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [instance_of]),4,3,8,23,22,26,25,29,32,31,194,193,192,214;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "sos instance_of (LAST (CONS {} lis))") MP_TAC),4,3,8,23,22,26,25,29,32,31,194,193,192,198,215;
                      lresproof hyps (CONS {} lis) /\
                      (!p. p IN LAST (CONS {} lis) ==> negative p) [216]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,23,22,26,25,29,32,31,194,193,192,195;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "lis:(form->bool)list")),4,3,8,23,22,26,25,29,32,31,194,193,192,216;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "emp:form->bool = {}") SUBST_ALL_TAC),4,3,8,23,22,26,25,29,32,31,187,186,185,190,191;
                  lresproof hyps (CONS emp lis) /\
                  {} instance_of emp /\
                  ALL2 (instance_of) qlist lis
                  ==> (?lis.
                           lresproof hyps (CONS {} lis) /\
                           (!p. p IN LAST (CONS {} lis) ==> negative p)) [217]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,8,23,22,26,25,29,32,31,184;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),4,3,8,23,22,26,25,29,32,31,217;
                !a0 a1.
                    (lresproof hyps a1 /\
                     ALL2 (instance_of) (CONS {} qlist) a1
                     ==> (?lis.
                              lresproof hyps (CONS {} lis) /\
                              (!p.
                                   p IN LAST (CONS {} lis)
                                   ==> negative p)))
                    ==> lresproof hyps (CONS a0 a1) /\
                        {} instance_of a0 /\
                        ALL2 (instance_of) qlist a1
                    ==> (?lis.
                             lresproof hyps (CONS {} lis) /\
                             (!p.
                                  p IN LAST (CONS {} lis)
                                  ==> negative p)) [218]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "emp:form->bool"; parse_term "lis:(form->bool)list"]),4,3,8,23,22,26,25,29,32,31,183;
                (lresproof hyps [] /\
                 ALL2 (instance_of) (CONS {} qlist) []
                 ==> (?lis.
                          lresproof hyps (CONS {} lis) /\
                          (!p. p IN LAST (CONS {} lis) ==> negative p))) /\
                (!a0 a1.
                     (lresproof hyps a1 /\
                      ALL2 (instance_of) (CONS {} qlist) a1
                      ==> (?lis.
                               lresproof hyps (CONS {} lis) /\
                               (!p.
                                    p IN LAST (CONS {} lis)
                                    ==> negative p)))
                     ==> lresproof hyps (CONS a0 a1) /\
                         ALL2 (instance_of) (CONS {} qlist)
                         (CONS a0 a1)
                     ==> (?lis.
                              lresproof hyps (CONS {} lis) /\
                              (!p.
                                   p IN LAST (CONS {} lis)
                                   ==> negative p))) [219]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL2]),4,3,8,23,22,26,25,29,32,31,218;
                !lis.
                    lresproof hyps lis /\
                    ALL2 (instance_of) (CONS {} qlist) lis
                    ==> (?lis.
                             lresproof hyps (CONS {} lis) /\
                             (!p.
                                  p IN LAST (CONS {} lis)
                                  ==> negative p)) [220]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC list_INDUCT),4,3,8,23,22,26,25,29,32,31,219;
                (?lis.
                     lresproof hyps lis /\
                     ALL2 (instance_of) (CONS {} qlist) lis)
                ==> (?lis.
                         lresproof hyps (CONS {} lis) /\
                         (!p. p IN LAST (CONS {} lis) ==> negative p)) [221]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,3,8,23,22,26,25,29,32,31,220;
                (lpresproof asm (CONS {} qlist)
                 ==> (?lis.
                          lresproof hyps lis /\
                          ALL2 (instance_of) (CONS {} qlist) lis))
                ==> (?lis.
                         lresproof hyps (CONS {} lis) /\
                         (!p. p IN LAST (CONS {} lis) ==> negative p)) [222]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,23,22,26,25,29,32,31,221;
                (!plis.
                     lpresproof asm plis
                     ==> (?lis.
                              lresproof hyps lis /\
                              ALL2 (instance_of) plis lis))
                ==> (?lis.
                         lresproof hyps (CONS {} lis) /\
                         (!p. p IN LAST (CONS {} lis) ==> negative p)) [223]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPEC (parse_term "CONS {} (qlist:(form->bool)list)")))),4,3,8,23,22,26,25,29,32,31,222;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!plis. lpresproof asm plis\n           ==> ?lis. lresproof hyps lis /\\ ALL2 (instance_of) plis lis")
  MP_TAC),4,3,8,23,22,26,25,29,32,31,182,223;
              (?lis.
                   lpresproof asm (CONS {} lis) /\
                   LAST (CONS {} lis) = sos)
              ==> (?lis.
                       lresproof hyps (CONS {} lis) /\
                       (!p. p IN LAST (CONS {} lis) ==> negative p)) [224]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "qlist:(form->bool)list") STRIP_ASSUME_TAC)),4,3,8,23,22,26,25,29,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,23,22,26,25,29,224;
            emptyclause = {} /\
            (?lis.
                 lpresproof asm (CONS emptyclause lis) /\
                 LAST (CONS emptyclause lis) = sos)
            ==> (?lis.
                     lresproof hyps (CONS {} lis) /\
                     (!p. p IN LAST (CONS {} lis) ==> negative p)) [225]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,3,8,23,22,26,25,28;
            (?lis.
                 emptyclause = {} /\
                 lpresproof asm (CONS emptyclause lis) /\
                 LAST (CONS emptyclause lis) = sos)
            ==> (?lis.
                     lresproof hyps (CONS {} lis) /\
                     (!p. p IN LAST (CONS {} lis) ==> negative p)) [226]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM]),4,3,8,23,22,26,25,225;
            (?lis.
                 lpresproof asm (CONS emptyclause lis) /\
                 emptyclause = {} /\
                 LAST (CONS emptyclause lis) = sos)
            ==> (?lis.
                     lresproof hyps (CONS {} lis) /\
                     (!p. p IN LAST (CONS {} lis) ==> negative p)) [227]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a /\\ b /\\ c <=> b /\\ a /\\ c")]),4,3,8,23,22,26,25,226;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET_EMPTY]),4,3,8,23,22,26,25,227;
          (?cl' lis.
               lpresproof asm (CONS cl' lis) /\
               cl' SUBSET {} /\
               LAST (CONS cl' lis) = sos)
          ==> (?lis.
                   lresproof hyps (CONS {} lis) /\
                   (!p. p IN LAST (CONS {} lis) ==> negative p)) [228]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "emptyclause:form->bool") MP_TAC)),4,3,8,23,22,26,25,27;
          (sos IN asm
           ==> (?cl' lis.
                    lpresproof asm (CONS cl' lis) /\
                    cl' SUBSET {} /\
                    LAST (CONS cl' lis) = sos))
          ==> (?lis.
                   lresproof hyps (CONS {} lis) /\
                   (!p. p IN LAST (CONS {} lis) ==> negative p)) [229]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,23,22,26,25,228;
          (!c.
               c IN asm
               ==> (?cl' lis.
                        lpresproof asm (CONS cl' lis) /\
                        cl' SUBSET {} /\
                        LAST (CONS cl' lis) = c))
          ==> (?lis.
                   lresproof hyps (CONS {} lis) /\
                   (!p. p IN LAST (CONS {} lis) ==> negative p)) [230]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "sos:form->bool")))),4,3,8,23,22,26,25,229;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP LINEARIZATION))),4,3,8,23,22,26,25,230;
        (?c. c IN asm /\ (!p. p IN c ==> negative p))
        ==> (?lis.
                 lresproof hyps (CONS {} lis) /\
                 (!p. p IN LAST (CONS {} lis) ==> negative p)) [231]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "sos:form->bool") STRIP_ASSUME_TAC)),4,3,8,23,22,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PPRESPROOF_ALLNEGATIVE))),4,3,8,23,22,231;
      (?asm.
           asm SUBSET {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} /\
           ppresproof asm {})
      ==> (?lis.
               lresproof hyps (CONS {} lis) /\
               (!p. p IN LAST (CONS {} lis) ==> negative p)) [232]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "asm:(form->bool)->bool") STRIP_ASSUME_TAC)),4,3,8,21;
      (!c.
           presproof {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} c =
           (?asm.
                asm SUBSET
                {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} /\
                ppresproof asm c))
      ==> presproof {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} {}
      ==> (?lis.
               lresproof hyps (CONS {} lis) /\
               (!p. p IN LAST (CONS {} lis) ==> negative p)) [233]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> ONCE_REWRITE_TAC [th])),4,3,8,232;
      ((!c.
            c IN {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}
            ==> clause c)
       ==> (!c.
                presproof
                {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}
                c =
                (?asm.
                     asm SUBSET
                     {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} /\
                     ppresproof asm c)))
      ==> presproof {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} {}
      ==> (?lis.
               lresproof hyps (CONS {} lis) /\
               (!p. p IN LAST (CONS {} lis) ==> negative p)) [234]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),4,3,8,20,233;
      presproof {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} {}
      ==> (?lis.
               lresproof hyps (CONS {} lis) /\
               (!p. p IN LAST (CONS {} lis) ==> negative p)) [235] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPEC (parse_term "{IMAGE (formsubst v) cl | cl,v | cl IN hyps}")
     PPRESPROOF)),4,3,8,234;
      ((!cl.
            cl IN {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}
            ==> clause cl)
       ==> presproof {IMAGE (formsubst v') cl | cl,v' | cl IN hyps} {})
      ==> (?lis.
               lresproof hyps (CONS {} lis) /\
               (!p. p IN LAST (CONS {} lis) ==> negative p)) [236]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),4,3,8,18,235;
      ~psatisfiable
       {interp cl | cl IN
                    {IMAGE (formsubst v') cl | cl,v' | cl IN hyps}}
      ==> (?lis.
               lresproof hyps (CONS {} lis) /\
               (!p. p IN LAST (CONS {} lis) ==> negative p)) [237]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] PRESPROOF_REFUTATION_COMPLETE)))),4,3,8,236;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~(psatisfiable\n        {interp cl |\n         cl IN {IMAGE(formsubst v) cl | cl,v | cl IN hyps}})")
  MP_TAC),4,3,8,16,237;
    ((!p. p IN IMAGE interp hyps ==> qfree p)
    ==> ~(?d.
     d psatisfies
     {formsubst v' p | (!x.
                            v' x IN
                            herbase (functions (IMAGE interp hyps))) /\
                       p IN IMAGE interp hyps}))
    ==> (?lis.
    lresproof hyps (CONS {} lis) /\
    (!p. p IN LAST (CONS {} lis) ==> negative p)) [238]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),4,3,6,7;
    ((!p. p IN IMAGE interp hyps ==> qfree p)
    ==> (?M.
    interpretation (language (IMAGE interp hyps)) M /\
    ~(Dom M = ({} :term->bool)) /\
    M satisfies IMAGE interp hyps) =
    (?d.
    d psatisfies
    {formsubst v' p | (!x.
                           v' x IN
                           herbase (functions (IMAGE interp hyps))) /\
                      p IN IMAGE interp hyps}))
    ==> (?lis.
    lresproof hyps (CONS {} lis) /\
    (!p. p IN LAST (CONS {} lis) ==> negative p)) [239]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,238;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "IMAGE interp hyps") HERBRAND_THEOREM)),4,3,239;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;
